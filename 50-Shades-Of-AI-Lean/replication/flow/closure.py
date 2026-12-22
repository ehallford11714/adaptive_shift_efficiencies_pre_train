"""Exact tabular transport test on the archived yes/no model trajectories."""
import csv,json,math
from pathlib import Path
from fractions import Fraction as F
import numpy as np
base=Path(__file__).resolve().parent
root=base.parent/'reasoning'/'results'
def binary_entropy(q):return -math.fsum(p*math.log(p) for p in (q,1-q) if p>0)
def info(y,s):
    return math.log(2)-sum(np.mean(s==v)*binary_entropy(y[s==v].mean()) for v in np.unique(s))
def stat(m,k,y,old,new):
    n=len(y);gap=F(0); cmi=0.;o={'model':m,'step':k}
    for i in (0,1):
        counts=[];nxt=[]
        for label in (0,1):
            mask=(old==i)&(y==label)
            counts.append(int(mask.sum()))
            nxt.append(int(new[mask].sum()))
            o['n'+str(i)+str(label)]=counts[-1]
            o['yes'+str(i)+str(label)]=nxt[-1]
        if min(counts)>0:
            p,q=(F(a,b) for a,b in zip(nxt,counts))
            gap+=F(min(counts),n)*abs(p-q)
            cmi+=sum(counts)/n*binary_entropy(sum(nxt)/sum(counts))-sum(b/n*binary_entropy(a/b) for a,b in zip(nxt,counts))
    o.update(fraction=str(gap),tv=float(gap),I_before=info(y,old),I_after=info(y,new),gain=cmi)
    o['discard']=cmi+o['I_before']-o['I_after']
    assert o['discard']>=-1e-12 and (gap==0)==(abs(cmi)<1e-12)
    return o
rows=[]
for name in ['qwen','smol']:
    data=np.load(root/(name+'_follow.npz'))
    assert np.all(data['length']==8)
    y=np.array([r['y'] for r in json.loads((root/'internal_items.json').read_text())])
    assert len(y)==160 and sum(y)==80
    heads=data['margin']>0
    for k in range(8):
        row=stat(name,k,y,heads[:,k],heads[:,k+1])
        rows.append(row)
        print(name,k,row['fraction'],*[round(row[x],6) for x in ['tv','I_before','I_after','gain','discard']])
with (base/'closure.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
