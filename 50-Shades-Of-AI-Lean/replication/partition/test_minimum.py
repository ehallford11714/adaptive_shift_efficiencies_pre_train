"""Small independent exhaustive check using the cone formula for each task."""
from fractions import Fraction as F
from itertools import product
from minimum import minimum,threshold
import json, csv
from pathlib import Path
base=Path(__file__).resolve().parent
def twice(D,q):
    return max(abs(u-v)-D[i][j] for i,u in enumerate(q) for j,v in enumerate(q))
def brute_k(P,t):
    # Independent enumeration of all maps to k symbols (including label permutations).
    n=len(P)
    for k in range(1,n+1):
        for c in product(range(k),repeat=n):
            if all(c[i]!=c[j] or P[i][j]<=t for i in range(n) for j in range(i)):
                return k
def check():
    total=grids=thresholds=0
    for x in ([0],[0,0,1],[0,1,2],[0,1,2,6],[0,1,2,3,4]):
        D=[[F(abs(i-j),2) for j in x] for i in x]
        for m in [1,2,3]:
            delta=F(3,m)
            q=[tuple(delta*v for v in b) for b in product(range(m+1),repeat=len(x))]
            base_err=[twice(D,b) for b in q]
            P=[[max(abs(b[i]-b[j])-e for b,e in zip(q,base_err))
               for j in range(len(x))] for i in range(len(x))]
            for eta in [F(0),F(1,4),F(1,2),F(3,4),F(1),F(5,4),F(3,2)]:
                r=minimum(D,delta,m,eta)
                assert P==r['envelope'] and r['k']==brute_k(P,2*eta)
                assert max(abs(e-twice(r['lifted'],b)) for b,e in zip(q,base_err))==2*r['profile_gap']
                total+=len(q);grids+=1
            for eps in [0,delta/4]:
                t=threshold(D,delta,m,eps)
                assert all((e<=2*eps)==(twice(t['lifted'],b)<=2*eps) for b,e in zip(q,base_err))
                total+=len(q);thresholds+=1
    print(grids,'profile optima,',thresholds,'pass sets,',total,'direct task comparisons passed')
    params=json.loads((base/'example.json').read_text())
    D=[[F(v) for v in r] for r in params['D']]
    rows=[]
    for m in [1,2,3,6]:
        delta=F(3,m)
        for eta in [F(0),F(1,4),F(1,2),F(3,4),F(1),F(5,4),F(3,2)]:
            r=minimum(D,delta,m,eta)
            rows.append(dict(m=m,delta=delta,eta=eta,zero_only=threshold(D,delta,m)['k'],
                      k=r['k'],gap=r['profile_gap'],blocks=json.dumps(r['blocks'])))
        print('levels',m+1,'k0',rows[-1]['zero_only'],'k*',*[r['k'] for r in rows[-7:]])
    with (base/'examples.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__':check()
