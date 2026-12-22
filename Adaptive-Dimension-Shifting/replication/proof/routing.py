"""Physical width switching. Only the packed GPT participates in autograd."""
from train import D,H,T,V,sigma
import torch

def expand(ix,copies):
    return (ix[None,:]+D*torch.arange(copies)[:,None]).flatten()
def layout(key,ix):
    # Return full parameter shape and paired row/col broadcast indices.
    if key in ['tok.weight','pos.weight']:
        return ((V if key=='tok.weight' else T,D),(slice(None),ix))
    for name,u,v in [('qkv',3,1),('out',1,1),('up',4,1),('down',1,4)]:
        if key.endswith(name+'.weight'):
            return ((D*u,D*v),(expand(ix,u)[:,None],expand(ix,v)[None,:]))
    assert key.endswith(('.weight','.bias')) and ('.n.' in key or '.m.' in key or key.startswith('norm.')),key
    return ((D,),(ix,))

class Bank:
    def __init__(self,net,w,seed,method):
        self.w=w;self.method=method
        self.init_rng=torch.Generator().manual_seed(8410+seed)
        self.drop_rng=torch.Generator().manual_seed(18410+seed)
        self.fill_rng=torch.Generator().manual_seed(28410+seed)
        self.idx=torch.cat([torch.arange(w//H)+j*(D//H) for j in range(H)])
        self.ema=torch.zeros(w)
        self.count=0;self.bank={}
        for k,p in net.named_parameters():
            shape,_=layout(k,self.idx)
            if len(shape)==2:
                a=torch.empty(shape).normal_(std=sigma(k),generator=self.init_rng)
            else:
                a=torch.ones(shape) if k.endswith('weight') else torch.zeros(shape)
            self.count+=a.numel()
            self.bank[k]=[a,torch.zeros_like(a),torch.zeros_like(a)]
    @torch.no_grad()
    def observe(self,net):
        # Cheap signal available after backward. Use only the active tied embedding.
        self.ema.mul_(.9).add_(net.tok.weight.grad.square().sum(0),alpha=.1)
    @torch.no_grad()
    def exchange(self,net,opt,step):
        h=self.w//H
        per_head=(h+7)//8
        old=self.idx
        new=old.clone()
        out=[];incoming=[]
        for j in range(H):
            part=slice(j*h,(j+1)*h)
            # Both controls draw from inactive slots without seeing any retired slot.
            if self.method=='adaptive':
                drop=torch.argsort(self.ema[part],stable=True)[:per_head]+j*h
            else:
                drop=torch.randperm(h,generator=self.drop_rng)[:per_head]+j*h
            mask=torch.ones(D//H,dtype=torch.bool)
            mask[old[part]-j*(D//H)]=False
            free=mask.nonzero().flatten()+j*(D//H)
            nxt=free[torch.randperm(len(free),generator=self.fill_rng)[:per_head]]
            new[drop]=nxt
            out.extend(old[drop].tolist());incoming.extend(nxt.tolist())
        for k,p in net.named_parameters():
            _,before=layout(k,old);_,after=layout(k,new)
            state=opt.state[p]
            # Adam uses the current global step for bias correction. Dormant weights
            # and moments do not decay. Only the two active submatrices are touched.
            for live,store in zip([p,state['exp_avg'],state['exp_avg_sq']],self.bank[k]):
                store[before]=live
                live.copy_(store[after])
        self.idx=new
        self.ema.zero_()
        return dict(step=step,retired=out,incoming=incoming,active=new.tolist())

