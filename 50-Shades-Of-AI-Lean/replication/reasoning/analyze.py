"""Offline analysis. Only archived observations needed, no model calls or torch."""
import os
for s in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[s]='1'
from pathlib import Path
from collections import defaultdict
import csv,json,sys,math
import numpy as np
from scipy.spatial.distance import pdist
from sklearn.linear_model import LogisticRegression
from tasks import main_tasks,evidence_tasks

P=Path(sys.argv[1] if len(sys.argv)>1 else 'results')
def load(s):return json.loads((P/(s+'.json')).read_text())
def write(s,rows):
    with open(P/(s+'.csv'),'w',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
def logloss(z,y):return np.logaddexp(0,(1-2*y)*z)
def acc(z,y):return ((z>0)==y).astype(float)
def mac(a,s,k):
    L,d,v,m,V=[a[key] for key in ('L','d','v','m','V')]
    return k*(L*(2*d*d+2*d*v+3*d*m)+d*V)+L*d*k*(2*s+k+1)
def summary(table):
    return [float(x) for x in np.quantile(table,[.25,.5,.75])]
def design(rows):
    fam=np.array([r['family'] for r in rows]);y=np.array([r['y'] for r in rows])
    groups=np.array([r['group'] for r in rows])
    folds=[fam==f for f in sorted(set(fam))]
    rng=np.random.default_rng(817)
    shuffled=y.copy()
    idx=[]
    for f in folds:
        shuffled[f]=rng.permutation(y[f])
        gs=np.unique(groups[f])
        members=np.array([np.flatnonzero(groups==g) for g in gs])
        idx.append(members[rng.integers(len(gs),size=(5000,len(gs)))].reshape(5000,-1))
    sample=np.concatenate(idx,1)
    def delta(vals):
        vals=np.asarray(vals)
        means=vals[sample].mean(1)
        return [float(vals.mean()),*map(float,np.quantile(means,[.025,.975]))]
    return fam,y,folds,shuffled,delta

def probe(h,y,folds,shuffle):
    # identical regularization and fitting recipe; one separate fit at each state
    preds=np.zeros((len(y),2))
    for f in folds:
        hc=h-h[~f].mean(0)
        z=hc/max(1e-10,float(np.sqrt(np.mean((hc[~f]**2).sum(1)))))
        for j,labels in enumerate([y,shuffle]):
            fit=LogisticRegression(C=1.,max_iter=500,tol=1.e-9).fit(z[~f],labels[~f])
            preds[f,j]=fit.decision_function(z[f])
    return preds

def geom(path,y):
    h=path.astype('d'); norms=np.linalg.norm(h,axis=-1,keepdims=True)
    assert norms.min()>0
    p=h/norms
    opposite=pdist(y[:,None])>0
    ds=[pdist(u) for u in p.transpose(1,0,2)]
    cumM=cumD=joint=0.
    out=[]
    for k,d in enumerate(ds):
        t=max(k-1,0)
        m=np.linalg.norm(p[:,k]-p[:,t],axis=1).max()
        c=.5*abs(d-ds[t]).max()
        e=.5*max(0,1-d[opposite].min())
        cumM+=m;cumD+=c;joint+=max(m/2,c)
        end=.5*abs(d-ds[0]).max()
        assert c<=min(1,m)+1e-8 and abs(e-(out[0]['uniform'] if k else e))<=end+1e-8
        assert end<=cumD+1e-8 and cumD<=cumM+1e-8 and joint<=k+1e-8
        n=math.ceil(joint)
        out.append(dict(k=k,step_m=m,step_c=c,total_m=cumM,total_c=cumD,endpoint=end,uniform=e,
                        joint=joint,n=n))
    return out

def policy(z,y,folds,a,price=.01):
    # Cost is nats per billion dense MACs, with all inspected cues included.
    kmax=z.shape[1]-1
    steps=np.arange(kmax+1)
    idx=np.arange(len(y))
    c=np.array([mac(a,64,k) for k in steps],dtype=float)/1e9
    cue=np.array([mac(a,64+k,3)-2*a['d']*a['V'] for k in steps],dtype=float)/1e9
    loss=logloss(z,y[:,None]);ok=acc(z,y[:,None])
    scores={}
    for label,choices,bill in [('direct',[np.zeros(len(y),dtype=int)],c+cue),
           ('fixed',[np.full(len(y),k) for k in steps],c+cue),
           ('threshold',[np.argmax(np.c_[abs(z[:,:-1])>=t,np.ones(len(y))],1)
                    for t in [0,.5,1,2,4,np.inf]],c+np.cumsum(cue))]:
        selected=np.empty(len(y),dtype=int);fold_choice=[]
        for f in folds:
            risk=[(loss[idx,k]+price*bill[k])[~f].mean() for k in choices]
            pick=np.argmin(risk)
            selected[f]=choices[pick][f];fold_choice.append(int(pick))
        raw=loss[idx,selected];charged=raw+price*bill[selected]
        scores[label]=dict(k=float(selected.mean()),loss=float(raw.mean()),acc=float(ok[idx,selected].mean()),
                         gmac=float(bill[selected].mean()),objective=float(charged.mean()),choices=fold_choice)
    return scores

def analyze(name,study,rows):
    assert rows==load(study+'_items')
    model=load(name+'_model');a=model['shape']
    data=np.load(P/(name+'_'+study+'.npz'))
    fam,y,folds,shuffle,delta=design(rows)
    arms=['greedy','dots','latent'] if study=='internal' else ['missing','irrelevant','reveal']
    grid=[];tables=[];probes=[];detail=[]
    res={'arms':{},'family':{}}
    for arm in arms:
        z=data[arm+'_margin'].astype('d')
        K=z.shape[1]-1
        for rep in ['path','cue']:
            g=geom(data[arm+'_'+rep],y)
            for r in g:
                r.update(arm=arm,rep=rep,mac_floor=mac(a,64,r['n']),mac=mac(a,64,r['k']))
            tables+=g
        assert np.array_equal(z[:,0],data[arms[0]+'_margin'][:,0])
        prev=None
        for k in range(K+1):
            h=data[arm+'_cue'][:,k].astype('d')
            pred=probe(h,y,folds,shuffle)
            loss=logloss(z[:,k],y)
            ok=acc(z[:,k],y)
            pl=logloss(pred[:,0],y)
            grid.append(dict(arm=arm,k=k,answer_loss=loss.mean(),answer_acc=ok.mean(),
                probe_loss=pl.mean(),probe_acc=acc(pred[:,0],y).mean(),
                shuffled_loss=logloss(pred[:,1],y).mean(),yes_rate=(z[:,k]>0).mean(),
                pair_mass=data[arm+'_mass'][:,k].astype('d').mean(),
                cue_uniform=g[k]['uniform'],cue_endpoint=g[k]['endpoint']))
            for f in folds:
                detail.append(dict(arm=arm,k=k,family=fam[f][0],answer_loss=loss[f].mean(),
                      answer_acc=ok[f].mean(),probe_loss=pl[f].mean(),probe_acc=acc(pred[f,0],y[f]).mean()))
            for i in range(len(y)):
                probes.append(dict(arm=arm,k=k,item=i,y=y[i],head=z[i,k],probe=pred[i,0],shuffle=pred[i,1]))
            if k==0:base_probe=pl
        res['arms'][arm]=dict(loss=delta(loss-logloss(z[:,0],y)),accuracy=delta(ok-acc(z[:,0],y)),
                              probe=delta(pl-base_probe))
    if study=='internal':
        z=data['greedy_margin'].astype('d');L=logloss(z,y[:,None]);ok=acc(z,y[:,None])
        res['stopping']={str(c):policy(z,y,folds,a,c) for c in [0,.001,.01,.1]}
        assigned=np.array([r['assigned'] for r in rows])
        res['designated']={str(k):[float(L[assigned==k,k].mean()),float(ok[assigned==k,k].mean())] for k in [0,2,4,8]}
        for arm in ['latent','dots']:
            res['greedy_minus_'+arm]=delta(L[:,-1]-logloss(data[arm+'_margin'][:,-1].astype('d'),y))
        tok=data['greedy_tokens']
        res['special_counts']=[int(np.isin(tok[:,:k],model['special']).any(1).sum()) for k in range(K+1)]
        flags=load(name+'_flags')['ids']
        res['label_counts']=[int(np.isin(tok[:,:k],flags).any(1).sum()) for k in range(K+1)]
        res['access_gap_by_step']=[float(np.mean(L[:,k])-grid[k]['probe_loss']) for k in range(K+1)]
        mask=~np.isin(tok,model['special']+flags).any(1)
        if mask.any():res['selection_check']=[int(mask.sum()),float((L[mask,-1]-L[mask,0]).mean())]
        if (P/(name+'_patch.json')).exists():
            compare=np.load(P/(name+'_follow.npz'))['margin']
            patch=load(name+'_patch')
            for k in [0,8]:
                x=sorted([r for r in patch if r['k']==k],key=lambda r:r['item'])
                for i,r in enumerate(x):
                    assert r['item']==i==r['self_source']
                    p=r['same_source'];q=r['opposite_source']
                    assert y[p]==y[i]!=y[q] and fam[p]==fam[i] and rows[p]['group']==rows[q]['group']!=rows[i]['group']
                s,o,b=[np.array([r[key] for r in x]) for key in ('same','opposite','self')]
                # Resample within-family cycles of five question pairs, keeping
                # recipients and all of their two donor rows in the same block.
                cycle=np.array([r['item'] for r in patch if r['k']==k]).reshape(4,4,10)
                for block in cycle.reshape(-1,10):
                    assert all(x[i]['same_source'] in block and x[i]['opposite_source'] in block for i in block)
                boot=np.random.default_rng(1772).integers(4,size=(5000,4,4))
                def cluster(v):
                    av=v[cycle].mean(-1)
                    m=av[np.arange(4)[None,:,None],boot].mean((1,2))
                    return [float(v.mean()),*map(float,np.quantile(m,[.025,.975]))]
                res['follow_patch'+str(k)]=dict(contrast=cluster((2*y-1)*(s-o)),accuracy_delta=cluster(acc(s,y)-acc(o,y)),
                        same_acc=float(acc(s,y).mean()),opposite_acc=float(acc(o,y).mean()),
                        source_acc=float(acc(b,y).mean()),replay_error=float(abs(b-compare[:,k]).max()))
        if (P/(name+'_latency.json')).exists():
            times=load(name+'_latency');res['latency']={arm:{str(k):summary([t['ms'] for t in times if t['arm']==arm and t['k']==k])
                           for k in [1,2,4,8]} for arm in arms}
            res['audit']=load(name+'_audit')
    else:
        z=data['reveal_margin'][:,-1].astype('d');base=data['irrelevant_margin'][:,-1].astype('d')
        oracle=logloss(z,y)
        null=(logloss(z,0)+logloss(z,1))/2
        ind=logloss(base,y)
        res['reveal_minus_irrelevant']=delta(oracle-ind)
        res['accuracy_contrast']=delta(acc(z,y)-acc(base,y))
        res['reveal_minus_null']=delta(oracle-null)
        res['same_string_null']=float(null.mean())
        res['margin_check']=float((z[y==1].mean()-z[y==0].mean())/4)
        assert abs(res['margin_check']-(null-oracle).mean())<1e-9
        for arm in arms:
            m=data[arm+'_margin'].astype('d')
            key=lambda r: (r['question'],r['xval'] if arm=='reveal' else r['distractor'] if arm=='irrelevant' else 0)
            maxdiff=max(float(np.ptp(m[[key(r)==q for r in rows],-1])) for q in set(map(key,rows)))
            res[arm+'_repeat_error']=maxdiff
    times=load(name+'_'+study+'_times')
    for t in times:
        assert t['kv_bytes']==8*t['batch']*a['L']*a['v']*(64+t['k'])
    write(name+'_'+study+'_grid',grid);write(name+'_'+study+'_families',detail)
    write(name+'_'+study+'_geometry',tables);write(name+'_'+study+'_margins',probes)
    (P/(name+'_'+study+'_analysis.json')).write_text(json.dumps(res,indent=2,sort_keys=True)+'\n')
    print(name,study,'computed')
if __name__=='__main__':
    for name in ('qwen','smol'):
        for study,rows in [('internal',main_tasks()),('evidence',evidence_tasks())]:
            if (P/(name+'_'+study+'_times.json')).exists():analyze(name,study,rows)
