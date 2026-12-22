"""Audit dense counts independently, collect serial timing, and intervene on cue states."""
from runner import *
from collections import defaultdict
from unittest.mock import patch
import torch.nn.functional as F
def cost(a,s,k):
    d=a['d'];L=a['L'];v=a['v'];m=a['m'];V=a['V']
    return k*(L*(2*d*d+2*d*v+3*d*m)+d*V)+L*d*k*(2*s+k+1)

def audit(model,root,ids,mask):
    a=model.shape
    stat=defaultdict(int)
    def linear(mod,args,out):
        stat['linear_MAC']+=args[0].numel()*out.shape[-1]
        stat['linear_calls']+=1
    old=F.scaled_dot_product_attention
    def measured(q,k,v,*args,**kw):
        b,h,l,d=q.shape
        stat['attention_MAC']+=2*b*h*l*d*k.shape[-2]
        stat['attention_calls']+=1
        return old(q,k,v,*args,**kw)
    c=DynamicCache()
    h,logits=model.call(ids,mask,c)
    hooks=[m.register_forward_hook(linear) for m in model.net.modules() if isinstance(m,torch.nn.Linear)]
    with patch.object(F,'scaled_dot_product_attention',measured):
        for j in range(K):
            h,logits,mask=model.advance(model.action('greedy',h,logits),mask,c)
    for hook in hooks:hook.remove()
    stat['total_MAC']=stat['linear_MAC']+stat['attention_MAC']
    stat['expected_MAC']=cost(a,S,K); stat['cache_bytes']=model.kv(c)
    assert stat['total_MAC']==stat['expected_MAC']
    assert stat['attention_calls']==K*a['L'] and stat['linear_calls']==K*(a['L']*7+1)
    assert stat['cache_bytes']==8*a['L']*a['v']*(S+K)
    # Reference call via the public language-model wrapper. Re-encode
    # the concatenated prompt plus answer cue without caching.
    rawmask=mask[:,:S]
    base=DynamicCache()
    model.call(ids,rawmask,base)
    _,z,_=model.read(rawmask,base)
    u=torch.cat([ids,torch.tensor([model.cue])],1)
    ref=model.net(u,attention_mask=torch.cat([rawmask,torch.ones((1,3),dtype=torch.long)],1),
                  use_cache=False,logits_to_keep=1).logits[0,0,model.answers]
    stat['margin_error']=abs(float(ref[1]-ref[0])-float(z[0]))
    assert stat['margin_error']<0.002
    return dict(stat)

def latency(model,rows):
    # One cached prefix per block. All three orders have the same hardware
    # and visible prefix. No probe, output logging, or readout inside the timer.
    rng=random.Random(993)
    times=[]
    for j,row in enumerate(rows[:13]):
        x,mask=model.inputs([row],'internal')
        c=DynamicCache();h0,l0=model.call(x,mask,c)
        arms=['greedy','dots','latent'];rng.shuffle(arms)
        for arm in arms:
            h,l,m,d=h0,l0,mask,fork(c)
            t=time.perf_counter_ns()
            ts=[]
            for k in range(1,K+1):
                h,l,m=model.advance(model.action(arm,h,l),m,d)
                ts.append((time.perf_counter_ns()-t)/1e6)
            if j==0:continue
            for k,val in enumerate(ts,1):
                times.append(dict(item=j,arm=arm,k=k,ms=val))
    return times

def intervene(model,rows,arrays):
    from follow import inputs
    # Recipient and donors share family. Both candidate donors are drawn
    # from the SAME other question pair. No donor is the recipient.
    families=sorted({r['family'] for r in rows})
    rng=random.Random(981)
    out=[]
    idx=model.shape['L']//2-1
    mode=[None]
    def intervene_last(module,args,output):
        if mode[0] is None:return
        h=output[0].clone()
        h[:,-1,:]=h[mode[0],-1,:]
        return (h,)+output[1:]
    handle=model.net.model.layers[idx].register_forward_hook(intervene_last)
    for fam in families:
        groups=sorted({r['group'] for r in rows if r['family']==fam});rng.shuffle(groups)
        for start in range(0,20,5):
            block=groups[start:start+5]
            keys=[next(i for i,r in enumerate(rows) if r['group']==g and r['y']==y)
                  for g in block for y in (0,1)]
            size=len(keys)
            sel={'self':list(range(size)),
                 'same':[(j+2)%size for j in range(size)],
                 'opposite':[((j+2)%size)^1 for j in range(size)]}
            x,m=inputs(model,[rows[i] for i in keys])
            c=DynamicCache();model.call(x,m,c)
            for k in [0,8]:
                if k:
                    for j in range(K):
                        u=torch.from_numpy(arrays['greedy_tokens'][keys,j:j+1])
                        _,_,m=model.advance(u,m,c)
                vals={}
                for label in ['untouched','self','same','opposite']:
                    mode[0]=sel.get(label)
                    _,vals[label],_=model.read(m,c)
                mode[0]=None
                assert np.array_equal(vals['untouched'],vals['self'])
                for j,i in enumerate(keys):
                    row=dict(item=i,k=k,layer=idx+1,reference=float(arrays['greedy_margin'][i,k]))
                    for label in sel:
                        row[label]=float(vals[label][j])
                        row[label+'_source']=keys[sel[label][j]]
                    out.append(row)
    handle.remove()
    return out

@torch.inference_mode()
def validate(name,root,dest,stage):
    p=Path(dest)
    model=Model(root);rows=main_tasks()
    if stage=='audit':
        stat=audit(model,root,*model.inputs(rows[:1],'internal'))
        print(name,stat,flush=True)
        save(p/(name+'_audit.json'),stat)
        save(p/(name+'_latency.json'),latency(model,rows))
    elif stage=='patch':
        with np.load(p/(name+'_follow.npz')) as d:
            assert (d['length']==8).all()
            subset={'greedy_tokens':d['tokens'],'greedy_margin':d['margin']}
        data=intervene(model,rows,subset)
        save(p/(name+'_patch.json'),data)
        print(name,'max replay error',max(abs(x['reference']-x['self']) for x in data),flush=True)
    else:raise ValueError(stage)
if __name__=='__main__':validate(*sys.argv[1:])
