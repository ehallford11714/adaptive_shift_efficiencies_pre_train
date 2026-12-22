"""Small paired representation-learning experiment. Requires only the bundled
sklearn digit dataset, not network access. All outputs are written here.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
import csv, json, hashlib, platform
from pathlib import Path
import numpy as np
import scipy, sklearn
from scipy.spatial.distance import pdist
from scipy.special import softmax, expit
from scipy.optimize import minimize
from sklearn.datasets import load_digits
from sklearn.model_selection import train_test_split
from threadpoolctl import threadpool_limits

ROOT = Path(__file__).resolve().parent
SEEDS = range(10)
CHECKS = (0,1,3,10,30)
X,Y = load_digits(return_X_y=True)
ids = np.arange(len(X))
tr,remaining = train_test_split(ids,train_size=900,stratify=Y,random_state=1729)
pr,te = train_test_split(remaining,train_size=448,stratify=Y[remaining],random_state=1730)
assert len(set(tr)|set(pr)|set(te))==len(X)==1797
X=(X-X[tr].mean(axis=0))/16.
parity=Y%2
cross=pdist(parity[te,None].astype(float))>0

def snapshots(seed,permuted):
    rng=np.random.default_rng(seed)
    labels=Y[tr].copy()
    if permuted: labels=np.random.default_rng(10000+seed).permutation(labels)
    target=np.eye(10)[labels]
    pars=[rng.normal(0,np.sqrt(2/96),(64,32)),np.zeros(32),
          rng.normal(0,np.sqrt(2/42),(32,10)),np.zeros(10)]
    a,b,c,d=pars
    first=[np.zeros_like(p) for p in pars]
    second=[np.zeros_like(p) for p in pars]
    k=0
    for epoch in range(31):
        if epoch in CHECKS:
            yield epoch,np.tanh(X@a+b),float(np.mean(np.argmax(np.tanh(X[tr]@a+b)@c+d,axis=1)==labels))
        if epoch==30: break
        order=rng.permutation(len(tr))
        for pos in range(0,len(tr),64):
            idx=order[pos:pos+64]
            x=X[tr[idx]]
            h=np.tanh(x@a+b)
            de=(softmax(h@c+d,axis=1)-target[idx])/len(idx)
            dh=(de@c.T)*(1-h*h)
            k+=1
            for p,g,m,v in zip(pars,[x.T@dh,dh.sum(axis=0),h.T@de,de.sum(axis=0)],first,second):
                m[:]=0.9*m+0.1*g
                v[:]=0.999*v+0.001*g*g
                p-=0.01*(m/(1-0.9**k))/(np.sqrt(v/(1-0.999**k))+1e-8)

def logistic(H):
    # Sum of logistic losses plus half the squared slope norm, free intercept.
    z=np.column_stack([H,np.ones(len(H))])
    x=z[pr]
    y=parity[pr]
    def obj(v):
        s=x@v
        loss=(np.logaddexp(0.,s)-y*s).sum()+0.5*v[:-1]@v[:-1]
        grad=x.T@(expit(s)-y)
        grad[:-1]+=v[:-1]
        return loss,grad
    fit=minimize(obj,np.zeros(z.shape[1]),jac=True,method='L-BFGS-B',
                 options={'ftol':1.e-14,'gtol':1.e-9,'maxiter':1000})
    assert fit.success and abs(fit.jac).max()<2.e-4, fit.message
    logit=z[te]@fit.x
    return float(np.mean(np.logaddexp(0.,logit)-parity[te]*logit)),float(np.mean((logit>=0)==parity[te]))

def trajectory(seed,condition):
    prev=None
    length=gains=travel=0.
    for epoch,H,training in snapshots(seed,condition=='permuted'):
        H=H-H[pr].mean(axis=0)
        H/=np.sqrt((H[pr]**2).sum(axis=1).mean())
        logloss,acc=logistic(H)
        h=H[te]
        D=pdist(h)
        assert D.min()>1e-10
        e=max(0.,1.-D[cross].min())/2
        if prev is None:
            start=D.copy()
            e0=e
            prev=D
            eprev=e
            hp=h
        delta=D-prev
        step=np.max(np.abs(delta))/2
        rise=max(0.,delta.max())/2
        move=np.linalg.norm(h-hp,axis=1).max()
        length+=step
        travel+=move
        gains+=rise
        endpoint=max(0.,(D-start).max())/2
        assert abs(e-eprev)<=step+1e-10 and step<=move+1e-10
        assert e0-e<=endpoint+1e-10 and endpoint<=gains+1e-10
        yield dict(seed=seed,condition=condition,epoch=epoch,training_accuracy=training,
                   parity_loss=logloss,parity_accuracy=acc,min_cross_distance=D[cross].min(),
                   uniform_error=e,step_cost=step,path_length=length,total_motion=travel,
                   endpoint_cost=np.abs(D-start).max()/2,endpoint_gain_bound=endpoint,
                   sum_gain_bounds=gains,observed_uniform_gain=e0-e)
        prev=D
        hp=h
        eprev=e

def write(name,rows):
    with (ROOT/name).open('w',newline='',encoding='utf8') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

def main():
    with threadpool_limits(1):
        rows=[r for seed in SEEDS for cond in ('true','permuted') for r in trajectory(seed,cond)]
    write('checkpoints.csv',rows)
    write('partition.csv',[dict(role=role,row=int(i)) for role,s in [('representation',tr),('probe',pr),('evaluation',te)] for i in s])
    groups=[]
    for cond in ('true','permuted'):
        for epoch in CHECKS:
            records=[r for r in rows if r['condition']==cond and r['epoch']==epoch]
            rec=dict(condition=cond,epoch=epoch)
            for name in list(records[0])[3:]:
                a=np.array([r[name] for r in records])
                rec[name]=float(np.mean(a))
                rec[name+'_sd']=float(np.std(a,ddof=1))
            groups.append(rec)
            print(cond,epoch,*[round(rec[k],5) for k in
                       ('training_accuracy','parity_loss','parity_accuracy','uniform_error','path_length','endpoint_cost','total_motion')])
    write('aggregate.csv',groups)
    changes={}
    for v in ['parity_loss','uniform_error']:
        data={(r['seed'],r['condition'],r['epoch']):r[v] for r in rows}
        def report(ds):
            return dict(mean=float(np.mean(ds)),sd=float(np.std(ds,ddof=1)),
                        decreased=int(sum(x<0 for x in ds)))
        for c in ['true','permuted']:
            changes[c+'_'+v]=report([data[s,c,30]-data[s,c,0] for s in SEEDS])
        changes['true_minus_permuted_'+v]=report([data[s,'true',30]-data[s,'permuted',30] for s in SEEDS])
        assert all(data[s,'true',0]==data[s,'permuted',0] for s in SEEDS)
    summary=dict(seeds=list(SEEDS),checkpoints=list(CHECKS),population_size=len(X),
                 eval_rows=len(te),eval_pairs=len(cross),opposite_pairs=int(cross.sum()),
                 source='sklearn.datasets.load_digits',python=platform.python_version(),numpy=np.__version__,
                 scipy=scipy.__version__,sklearn=sklearn.__version__,differences=changes)
    (ROOT/'digits.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(changes)
if __name__=='__main__': main()
