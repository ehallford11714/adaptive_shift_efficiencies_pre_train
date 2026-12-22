"""Matched forward passes. The score of a cue is always taken on a cache fork."""
import os
for k,v in {'OMP_NUM_THREADS':'4','MKL_NUM_THREADS':'4','OPENBLAS_NUM_THREADS':'1','TOKENIZERS_PARALLELISM':'false','ONEDNN_PRIMITIVE_CACHE_CAPACITY':'16'}.items():os.environ[k]=v
import sys,time,resource,json,random,hashlib,platform
from pathlib import Path
import numpy as np
import torch
from transformers import AutoModelForCausalLM, DynamicCache
import transformers
from tokenizers import Tokenizer
from tasks import prompt,main_tasks,evidence_tasks
torch.set_num_threads(4)
torch.set_num_interop_threads(1)
S=64
K=8
BATCH=16
def save(path,obj):
    Path(path).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

def fork(c):
    # On this version DynamicCache appends via cat, leaving previous tensors intact.
    return DynamicCache.from_legacy_cache(c.to_legacy_cache())

class Model:
    def __init__(self,root):
        root=Path(root)
        self.tok=Tokenizer.from_file(str(root/'tokenizer.json'))
        self.net=AutoModelForCausalLM.from_pretrained(str(root),torch_dtype=torch.float32,
                 attn_implementation='sdpa',local_files_only=True).eval()
        self.net.requires_grad_(False)
        self.answers=[self.enc(s)[0] for s in [' No',' Yes']]
        assert all(len(self.enc(s))==1 for s in [' No',' Yes','.','?'])
        self.dot=self.enc('.')[0];self.cue=self.enc('\nAnswer:')
        assert len(self.cue)==3
        self.special=[self.enc(s)[0] for s in ['<|im_start|>','<|im_end|>','<|endoftext|>']]
        a=self.net.config
        self.shape=dict(L=a.num_hidden_layers,d=a.hidden_size,v=a.num_key_value_heads*(a.hidden_size//a.num_attention_heads),
                        m=a.intermediate_size,V=a.vocab_size)
        assert self.net.lm_head.weight.data_ptr()==self.net.model.embed_tokens.weight.data_ptr()
        # fixed norm of the period embedding for the continuous intervention
        self.scale=float(self.net.model.embed_tokens.weight[self.dot].norm())
    def enc(self,s):
        return self.tok.encode(s,add_special_tokens=False).ids
    def inputs(self,rows,study):
        ids=[self.enc(prompt(r,study)) for r in rows]
        assert max(map(len,ids))<=S
        inp=torch.tensor([[0]*(S-len(a))+a for a in ids])
        mask=torch.tensor([[0]*(S-len(a))+[1]*len(a) for a in ids])
        return inp,mask
    def call(self,x,mask,c):
        kw={'input_ids':x} if x.ndim==2 else {'inputs_embeds':x}
        out=self.net.model(**kw,past_key_values=c,attention_mask=mask,use_cache=True)
        h=out.last_hidden_state[:,-1,:].contiguous()
        return h,self.net.lm_head(h)
    def advance(self,x,mask,c):
        mask=torch.cat((mask,mask.new_ones(x.shape[:2])),1)
        h,logits=self.call(x,mask,c)
        return h,logits,mask
    def action(self,kind,h,logits):
        if kind=='dots':return torch.full((len(h),1),self.dot,dtype=torch.long)
        if kind=='latent':
            return (torch.nn.functional.normalize(h,dim=1)*self.scale).unsqueeze(1)
        assert kind=='greedy'
        return logits.argmax(1,keepdim=True)
    def read(self,mask,c):
        old=c.get_seq_length()
        cue=torch.tensor([self.cue]*len(mask))
        h,logits,_=self.advance(cue,mask,fork(c))
        assert c.get_seq_length()==old==mask.shape[1]
        b=logits[:,self.answers]
        # LOG ODDS under the constrained two-token distribution and
        # total probability of those two tokens before conditioning.
        return h.numpy(),(b[:,1]-b[:,0]).numpy(),(b.logsumexp(1)-logits.logsumexp(1)).exp().numpy()
    def kv(self,c):
        return sum(t.element_size()*t.numel() for kv in c.to_legacy_cache() for t in kv)
    def score(self,rows,study,order):
        x,mask=self.inputs(rows,study)
        c=DynamicCache()
        start=time.perf_counter_ns()
        h0,l0=self.call(x,mask,c)
        pre=(time.perf_counter_ns()-start)/1e6
        a=self.shape
        per=2*a['L']*a['v']*4
        assert self.kv(c)==per*len(rows)*S
        base=self.read(mask,c)
        out={'prefixlen':mask.sum(1).numpy()}
        timings=[]
        for arm in order:
            state=fork(c); h=h0; logits=l0; m=mask
            vals=[base]; path=[h0.numpy()]; tokens=[]
            if study=='internal':
                action_list=[None]*K
            else:
                symbol='y' if arm=='irrelevant' else 'x'
                ser=[]
                for r in rows:
                    value={'missing':'?', 'irrelevant':str(r['distractor']), 'reveal':str(r['xval'])}[arm]
                    ser.append(self.enc('\n'+symbol+' = ')+self.enc(value))
                assert all(len(t)==5 for t in ser)
                action_list=torch.tensor(ser).split(1,dim=1)
            for k,step in enumerate(action_list,1):
                t=time.perf_counter_ns()
                u=self.action(arm,h,logits) if step is None else step
                h,logits,m=self.advance(u,m,state)
                elapsed=(time.perf_counter_ns()-t)/1e6
                mem=self.kv(state)
                assert mem==per*len(rows)*(S+k)
                path.append(h.numpy())
                if u.ndim==2:tokens.append(u.view(-1).numpy())
                t=time.perf_counter_ns()
                vals.append(self.read(m,state))
                cue_ms=(time.perf_counter_ns()-t)/1e6
                timings.append(dict(arm=arm,k=k,batch=len(rows),step_ms=elapsed,cue_ms=cue_ms,
                                    kv_bytes=mem,prefill_ms=pre))
            for name,seq in zip(['cue','margin','mass'],zip(*vals)):
                out[arm+'_'+name]=np.stack(seq,axis=1)
            out[arm+'_path']=np.stack(path,axis=1)
            if tokens:out[arm+'_tokens']=np.stack(tokens,axis=1)
        assert c.get_seq_length()==S
        return out,timings

@torch.inference_mode()
def run(name,root,dest):
    dest=Path(dest);dest.mkdir(exist_ok=True,parents=True)
    model=Model(root)
    manifest=dict(torch=torch.__version__,transformers=transformers.__version__,cpu=next((l.split(':')[-1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),'unknown'),
                python=platform.python_version(),numpy=np.__version__,batch=BATCH,threads=torch.get_num_threads(),
                shape=model.shape,scale=model.scale,dtype='float32',S=S,K=K,name=name,answers=model.answers,
                cue=model.cue,special=model.special,dot=model.dot)
    print(manifest,flush=True)
    save(dest/(name+'_model.json'),manifest)
    rng=random.Random(31587)
    for study,rows,arms in [('internal',main_tasks(),['greedy','dots','latent']),
                             ('evidence',evidence_tasks(),['missing','irrelevant','reveal'])]:
        save(dest/(study+'_items.json'),rows)
        batches=[]; times=[]
        for i in range(0,len(rows),BATCH):
            rng.shuffle(arms)
            t=time.time()
            data,times_i=model.score(rows[i:i+BATCH],study,arms)
            assert all(np.isfinite(arr).all() for arr in data.values())
            for row in times_i:row['batch_start']=i
            times.extend(times_i);batches.append(data)
            print(study,i,'seconds',round(time.time()-t,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        path=dest/(name+'_'+study)
        arrays={k:np.concatenate([b[k] for b in batches]) for k in batches[0]}
        np.savez_compressed(str(path)+'.npz',**arrays)
        save(str(path)+'_times.json',times)
    manifest['maxrss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    save(dest/(name+'_model.json'),manifest)
if __name__=='__main__':run(*sys.argv[1:])
