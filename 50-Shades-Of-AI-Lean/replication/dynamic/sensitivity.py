"""Post-hoc checks on alternative splits, scale conventions and geometry.

Run after digits.py. Paired runs with matched initialization and batch order.
The four additional splits overlap the original evaluation set. Treat them
as sensitivity checks, not independent populations.
"""
import digits as d
import numpy as np
from scipy.spatial.distance import pdist, squareform
from sklearn.datasets import load_digits
from sklearn.model_selection import train_test_split
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent

def check(s):
    raw,Y=load_digits(return_X_y=True)
    ids=np.arange(len(Y))
    d.tr,rem=train_test_split(ids,train_size=900,stratify=Y,random_state=1729+2*s)
    d.pr,d.te=train_test_split(rem,train_size=448,stratify=Y[rem],random_state=1730+2*s)
    d.X=(raw-raw[d.tr].mean(axis=0))/16
    d.cross=pdist(d.parity[d.te,None].astype(float))>0
    y=d.parity[d.te]
    rows=[]
    for seed in d.SEEDS:
        for cond in ['true','permuted']:
            for epoch,h,tracc in d.snapshots(seed,cond=='permuted'):
                if epoch not in (0,30): continue
                H=h-h[d.pr].mean(axis=0)
                scale=np.sqrt((H[d.pr]**2).sum(axis=1).mean())
                if epoch==0: reference=scale
                z=H/scale
                loss,acc=d.logistic(z)
                dist=pdist(z[d.te])
                assert dist.min()>1.e-10
                D=squareform(dist)
                D[y[:,None]==y]=np.inf
                nearest=D.min(axis=1)
                mind=float(nearest.min())
                assert mind==dist[d.cross].min()
                # For a binary task, samples' nearest oppositely labeled neighbors
                # help distinguish a single extreme pair from a typical example.
                rows.append(dict(split=s,seed=seed,condition=cond,epoch=epoch,
                         parity_loss=loss,parity_accuracy=acc,
                         uniform_error=max(0,1.-mind)/2,nearest_median=np.median(nearest),
                         nearest_min=mind,scale=scale,
                         fixed_error=max(0,1.-mind*scale/reference)/2,
                         train_accuracy=tracc))
    return rows

def summarize(rows):
    keys=['parity_loss','parity_accuracy','uniform_error','nearest_median','nearest_min','scale','fixed_error']
    for s in range(5):
        for cond in ['true','permuted']:
            by={(r['seed'],r['epoch']):r for r in rows if r['split']==s and r['condition']==cond}
            out=dict(split=s,condition=cond)
            for name in keys:
                start=np.array([by[(k,0)][name] for k in d.SEEDS])
                end=np.array([by[(k,30)][name] for k in d.SEEDS])
                change=end-start
                out[name+'_initial']=float(start.mean())
                out[name+'_final']=float(end.mean())
                out[name+'_change']=float(change.mean())
                out[name+'_decreased']=int(sum(change<0))
            yield out

def main():
    with d.threadpool_limits(1):
        rows=[r for s in range(5) for r in check(s)]
    d.write('sensitivity.csv',rows)
    stats=list(summarize(rows))
    d.write('sensitivity_summary.csv',stats)
    for r in stats:
        if r['condition']=='true':
            print(r['split'],*[round(r[k],5) for k in ('parity_loss_change','uniform_error_change','fixed_error_change','nearest_median_change','nearest_min_change','scale_change')])
    import csv
    with (ROOT/'checkpoints.csv').open() as f:
        base={(int(r['seed']),r['condition'],int(r['epoch'])):r for r in csv.DictReader(f)}
    for r in rows:
        if r['split']==0:
            prev=base[r['seed'],r['condition'],r['epoch']]
            for k in ('parity_loss','parity_accuracy','uniform_error'):
                assert np.isclose(r[k],float(prev[k]),rtol=0,atol=1e-10)
if __name__=='__main__':main()
