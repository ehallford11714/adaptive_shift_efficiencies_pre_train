"""Tiny Shakespeare study. From the directory containing input.txt see README.md."""
import argparse, hashlib, json, math, os, sys, time
from pathlib import Path
import numpy as np
import torch
from torch import nn
import torch.nn.functional as F

D,H,L,T,B,V=512,4,2,64,8,65
STEPS=1200
OPTS=(16,32,64,128,256)
SEEDS=(42,43,44)
PAIRS=(1,100,500,1000)
EVAL=sorted({0,1,5,*range(10,101,10),*range(125,STEPS+1,25)})
SHA='86c4e6aa9db7c042ec79f339dcb96d42b0075e16b8fc2e86bf0ca57e2dc565ed'
def flops(w,tri=False):
    return B*T*(72*L*w*w+(6*(T+1) if tri else 12*T)*L*w+6*V*w)
def runs(seed):
    yield seed,D,'dense',0
    for w in OPTS:
        yield seed,w,'fixed',0
        for k in (100,1,10,1000) if w==16 else (100,):
            for method in ('adaptive','random'):
                yield seed,w,method,k
def tag(seed,w,m,k):
    return f'{seed}_{w}_{m}_{k}'
def data():
    text=Path('input.txt').read_bytes()
    assert hashlib.sha256(text).hexdigest()==SHA
    alphabet=sorted(set(text))
    assert len(alphabet)==V and max(alphabet)<128
    x=torch.tensor([alphabet.index(c) for c in text],dtype=torch.long)
    split=int(.90*len(x))
    return x[:split],x[split:],''.join(map(chr,alphabet))
def batches(train,val,seed):
    ids=torch.randint(len(train)-T,(STEPS,B,1),generator=torch.Generator().manual_seed(10_000+seed))
    trainseq=train[ids+torch.arange(T+1)]
    whole=val.unfold(0,T+1,T)
    rows=torch.randperm(len(whole),generator=torch.Generator().manual_seed(123))[:64]
    return trainseq,whole[rows],whole
class Block(nn.Module):
    def __init__(self,d):
        super().__init__()
        self.n=nn.LayerNorm(d)
        self.qkv=nn.Linear(d,3*d,bias=False)
        self.out=nn.Linear(d,d,bias=False)
        self.m=nn.LayerNorm(d)
        self.up=nn.Linear(d,4*d,bias=False)
        self.down=nn.Linear(4*d,d,bias=False)
    def forward(self,x):
        b,t,d=x.shape
        q,k,v=self.qkv(self.n(x)).view(b,t,3,H,d//H).permute(2,0,3,1,4).unbind(0)
        r=F.scaled_dot_product_attention(q,k,v,is_causal=True)
        x=x+self.out(r.transpose(1,2).reshape(b,t,d))
        return x+self.down(F.gelu(self.up(self.m(x))))
class GPT(nn.Module):
    def __init__(self,w):
        super().__init__()
        self.tok=nn.Embedding(V,w)
        self.pos=nn.Embedding(T,w)
        self.blocks=nn.Sequential(*(Block(w) for _ in range(L)))
        self.norm=nn.LayerNorm(w)
        for n,p in self.named_parameters():
            if p.dim()==2:nn.init.normal_(p,std=sigma(n))
    def forward(self,x):
        h=self.tok(x)+self.pos.weight[:x.size(1)]
        return F.linear(self.norm(self.blocks(h)),self.tok.weight)
def sigma(name):
    return .02/math.sqrt(2*L) if name.endswith(('out.weight','down.weight')) else .02
def loss(net,batch):
    return F.cross_entropy(net(batch[:,:-1]).reshape(-1,V),batch[:,1:].reshape(-1))
@torch.no_grad()
def evaluate(net,seq):
    net.eval()
    value=sum(float(loss(net,z))*len(z) for z in seq.split(16))/len(seq)
    net.train()
    return value
def save_grad(model,path):
    arrays={}
    for i,b in enumerate(model.blocks):
        for key,g in zip('qkv',b.qkv.weight.grad.chunk(3,0)):
            arrays[f'b{i}_{key}']=g.detach().numpy()
        for key in ['out','up','down']:
            arrays[f'b{i}_{key}']=getattr(b,key).weight.grad.detach().numpy()
    np.savez(path,**arrays)
def lr(w,i):
    peak=6.e-4*math.sqrt(D/w)
    return peak*(i/20 if i<=20 else .55+.45*math.cos(math.pi*(i-20)/(STEPS-20)))
def run(seed,w,method,period,base,grad,corpus,steps=STEPS,save=True):
    assert (seed,w,method,period) in set(runs(seed))
    path=base/tag(seed,w,method,period)
    path.mkdir(parents=True,exist_ok=True)
    if (path/'result.json').is_file():
        print('skip',path,flush=True);return
    started=time.perf_counter()
    torch.manual_seed(seed)
    tr,sel,whole=batches(*corpus[:2],seed)
    net=GPT(w)
    initial=hashlib.sha256(b''.join(p.detach().numpy().tobytes() for p in net.parameters())).hexdigest()
    stream=hashlib.sha256(tr.numpy().tobytes()).hexdigest()
    groups=[dict(params=[p for p in net.parameters() if (p.ndim==2)==yes],weight_decay=.1 if yes else 0.) for yes in (True,False)]
    opt=torch.optim.AdamW(groups,lr=0.0006,betas=(.9,.95),foreach=False)
    bank=None
    if period:
        from routing import Bank
        bank=Bank(net,w,seed,method)
    prep=time.perf_counter()-started
    tc=vc=dc=rc=0.
    curve=[];shifts=[];train_losses=[]
    def measure(i):
        nonlocal vc
        t=time.perf_counter()
        vl=evaluate(net,sel)
        vc+=time.perf_counter()-t
        assert math.isfinite(vl)
        row=dict(step=i,loss=vl,train_seconds=tc,route_seconds=rc,eval_seconds=vc,
                 train_flops=i*flops(w),tri_flops=i*flops(w,True))
        curve.append(row)
        if i==1 or i%200==0 or i==steps:
            print(path.name,i,round(vl,4),round(tc,2),flush=True)
        with (path/'curve.jsonl').open('a') as f:f.write(json.dumps(row)+'\n')
    (path/'curve.jsonl').write_text('')
    measure(0)
    for i in range(1,steps+1):
        t=time.perf_counter()
        for g in opt.param_groups:g['lr']=lr(w,i)
        opt.zero_grad(set_to_none=True)
        ce=loss(net,tr[i-1])
        ce.backward()
        train_losses.append(float(ce.detach()))
        if method=='dense' and grad and (i in PAIRS or i-1 in PAIRS):
            q=time.perf_counter()
            grad.mkdir(parents=True,exist_ok=True)
            save_grad(net,grad/f'{seed}_{i}.npz')
            dt=time.perf_counter()-q
            dc+=dt;t+=dt
        torch.nn.utils.clip_grad_norm_(net.parameters(),1.)
        if bank is not None and method=='adaptive':
            q=time.perf_counter()
            bank.observe(net)
            rc+=time.perf_counter()-q
        opt.step()
        tc+=time.perf_counter()-t
        if i in EVAL or i==steps:measure(i)
        if period and i%period==0 and i<steps:
            t=time.perf_counter()
            shifts.append(bank.exchange(net,opt,i))
            dt=time.perf_counter()-t
            rc+=dt;tc+=dt
    q=time.perf_counter()
    final=evaluate(net,whole)
    vc+=time.perf_counter()-q
    result=dict(seed=seed,width=w,method=method,period=period,steps=steps,train_seconds=tc,eval_seconds=vc,router_seconds=rc,
                init_seconds=prep,audit_io_seconds=dc,full_validation_loss=final,full_validation_tokens=T*len(whole),
                params=sum(p.numel() for p in net.parameters()),bank_params=bank.count if bank else 0,
                initial=initial,stream=stream,flops_step=flops(w),tri_step=flops(w,True),curve=curve,shifts=shifts,
                torch=torch.__version__,threads=torch.get_num_threads(),train_losses=train_losses)
    if save:
        torch.save(dict(state=net.state_dict(),width=w,alphabet=corpus[2]),path/'final.pt')
    (path/'result.json').write_text(json.dumps(result))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--root',type=Path,default=Path('results'))
    p.add_argument('--grad',type=Path)
    p.add_argument('--terms',nargs='*',help='job names, e.g. 42_512_dense_0')
    p.add_argument('--threads',type=int,default=1)
    p.add_argument('--steps',type=int,default=STEPS)
    p.add_argument('--no-save',action='store_true')
    a=p.parse_args()
    torch.set_num_threads(a.threads)
    corpus=data()
    for seed in SEEDS:
        for args in runs(seed):
            if a.terms is None or tag(*args) in a.terms:
                run(*args,a.root,a.grad,corpus,a.steps,not a.no_save)
if __name__=='__main__':main()
