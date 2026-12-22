"""Secondary audit. Evaluate *every* affordable step under a 1,000-fold budget.
Reruns have the original optimizer schedule, data and seeds. They are for scoring
only and are never used to train the model. Their timings are excluded.
"""
from pathlib import Path
import sys,json,math,argparse
import torch
import train as tr

def cap(w,tri):
    return tr.STEPS*tr.flops(tr.D,tri)//(1000*tr.flops(w,tri))
def same_prefix(w,k,n):
    return k==0 or k>=n
def name(args):
    s,w,m,k=args
    n=max(cap(w,0),cap(w,1))
    return tr.tag(s,w,'fixed',0) if same_prefix(w,k,n) else tr.tag(*args)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--cache',type=Path,default=Path('prefix'))
    ap.add_argument('--split',type=int,default=1)
    ap.add_argument('--part',type=int,default=0)
    a=ap.parse_args()
    torch.set_num_threads(1)
    data=tr.data()
    jobs=[x for s in tr.SEEDS for x in tr.runs(s) if x[1]!=tr.D and tr.tag(*x)==name(x)]
    for j,args in enumerate(jobs):
        if j%a.split!=a.part:continue
        w=args[1]
        n=max(cap(w,False),cap(w,True))
        tr.EVAL=range(n+1)
        f=a.cache/(name(args)+'.json')
        if f.is_file():continue
        tr.run(*args,a.cache/'traces',None,data,steps=n,save=False)
        r=json.loads((a.cache/'traces'/name(args)/'result.json').read_text())
        assert [x['step'] for x in r['curve']]==list(range(n+1))
        f.write_text(json.dumps(dict(name=name(args),initial=r['initial'],stream=r['stream'],
                                     val=[x['loss'] for x in r['curve']],train=r['train_losses'])))
if __name__=='__main__':main()
