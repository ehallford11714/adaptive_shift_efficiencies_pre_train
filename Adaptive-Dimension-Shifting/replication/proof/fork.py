"""Paired intervention on the exact pre-switch networks in the Shakespeare study."""
import sys, json, csv, tempfile
from pathlib import Path
import torch
import train as t
from routing import Bank, layout

W = 128
TRIALS = 16
PERIOD = 100

@torch.no_grad()
def logits(net, panel):
    return torch.cat([net(z[:, :-1]) for z in panel.split(16)]).flatten(0,1).double()

def write_csv(path,rows):
    with open(path,'w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

def run(seed,method):
    torch.set_num_threads(1)
    corpus=t.data()
    batches,panel,_=t.batches(*corpus[:2],seed)
    y=panel[:,1:].flatten()
    name=f'{seed}_{method}'
    old=json.loads(Path('reference',name+'.json').read_text())
    check={r['step']:r['loss'] for r in old['curve']}
    original=Bank.exchange
    rows=[]

    @torch.no_grad()
    def fork(self,net,opt,step):
        before=self.idx.clone()
        ema=self.ema.clone().double()
        z=logits(net,panel)
        loss0=torch.nn.functional.cross_entropy(z,y).item()
        assert abs(loss0-check[step])<1.e-6
        # Audit on the unswitched model. The next batch never enters the policy.
        with torch.enable_grad():
            loss=t.loss(net,batches[step])
            gm=torch.autograd.grad(loss,net.tok.weight)[0]
        energy=gm.double().square().sum(0)
        shift=original(self,net,opt,step)
        assert shift==old['shifts'][step//PERIOD-1]
        after=self.idx.clone()
        h=W//t.H
        q=(h+7)//8
        incoming=torch.tensor(shift['incoming'])
        obs=(after!=before).nonzero().flatten()
        assert len(obs)==t.H*q
        assert ema.sum()>0 if method=='adaptive' else ema.sum()==0
        # The bank now contains the complete live model immediately before
        # the intervention plus the previously inactive slots. Fork only weights.
        def restore(chosen):
            for k,p in net.named_parameters():
                _,ind=layout(k,chosen)
                p.copy_(self.bank[k][0][ind])
        def measure(branch,trial,idx):
            drop=(idx!=before).nonzero().flatten()
            v=logits(net,panel)
            newloss=torch.nn.functional.cross_entropy(v,y).item()
            lp=z.log_softmax(1)
            prob=lp.exp()
            diff=v-z
            lin=((prob*diff).sum(1)-diff.gather(1,y[:,None]).flatten()).mean().item()
            kl=(prob*(lp-v.log_softmax(1))).sum(1).mean().item()
            assert abs(newloss-loss0-lin-kl)<1.e-10 and kl>=-1.e-10
            rows.append(dict(seed=seed,path=method,step=step,branch=branch,trial=trial,
                pre=loss0,post=newloss,jump=newloss-loss0,linear=lin,kl=kl,
                retained_score=1-(ema[drop].sum()/ema.sum()).item() if ema.sum()>0 else '',
                next_energy=1-(energy[drop].sum()/energy.sum()).item(),
                removed=' '.join(str(x) for x in before[drop].tolist()),
                added=' '.join(str(x) for x in incoming.tolist())))
        measure(method,0,after)
        if method=='adaptive':
            parts=ema.reshape(t.H,h)
            assert torch.equal(obs,torch.sort((parts.argsort(dim=1,stable=True)[:,:q]+torch.arange(t.H)[:,None]*h).flatten()).values)
            gen=torch.Generator().manual_seed(7031000+10000*seed+step)
            for j in range(TRIALS+1):
                idx=before.clone()
                if j==0:
                    drop=(parts.argsort(1,descending=True)[:,:q]+torch.arange(t.H)[:,None]*h).flatten()
                    branch='highest'
                else:
                    drop=torch.cat([torch.randperm(h,generator=gen)[:q]+a*h for a in range(t.H)])
                    branch='uniform'
                idx[drop]=incoming
                restore(idx)
                measure(branch,j,idx)
            restore(after)
            assert abs(torch.nn.functional.cross_entropy(logits(net,panel),y).item()-rows[-TRIALS-2]['post'])<1.e-12
        return shift
    Bank.exchange=fork
    try:
        with tempfile.TemporaryDirectory() as temp:
            base=Path(temp)
            t.run(seed,W,method,PERIOD,base,None,corpus)
            new=json.loads((base/t.tag(seed,W,method,PERIOD)/'result.json').read_text())
            assert old['train_losses']==new['train_losses'] and old['shifts']==new['shifts']
            assert all(check[p['step']]==p['loss'] for p in new['curve'])
            assert len(old['curve'])==len(new['curve'])
            assert old['full_validation_loss']==new['full_validation_loss']
    finally:
        Bank.exchange=original
    print(f'Exact trajectory match {name} with {len(rows)} branch scores.',flush=True)
    write_csv(Path('data',name+'.csv'),rows)

if __name__=='__main__':
    Path('data').mkdir(exist_ok=True)
    for seed in ([int(sys.argv[1])] if len(sys.argv)>1 else t.SEEDS):
        for m in ([sys.argv[2]] if len(sys.argv)>2 else ('adaptive','random')):
            run(seed,m)
