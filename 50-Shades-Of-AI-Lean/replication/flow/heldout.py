"""Test closure of the observed bit with family-blocked next-bit prediction.
The truth bit is an oracle control, unavailable in deployment.
All four readers predict the next model answer, not task correctness.
"""
import json,csv
from pathlib import Path
import numpy as np
base=Path(__file__).resolve().parent
root=base.parent/'reasoning'/'results'
items=json.loads((root/'internal_items.json').read_text())
family=np.array([r['family'] for r in items])
truth=np.array([r['y'] for r in items],int)
assert len(items)==160 and len(set(family))==4
for g in {r['group'] for r in items}:
    pair=[r for r in items if r['group']==g]
    assert sorted(r['y'] for r in pair)==[0,1] and len({r['family'] for r in pair})==1
rows=[]
for name in ['qwen','smol']:
    m=np.load(root/(name+'_follow.npz'))['margin']
    assert m.shape==(160,9)
    for fam in sorted(set(family)):
        te=family==fam
        tr=~te
        assert sum(te)==40
        for k in range(8):
            bit=(m[:,k]>0).astype(int)
            nxt=(m[:,k+1]>0).astype(int)
            cutoff=float(np.median(np.abs(m[tr,k])))
            mag=(np.abs(m[:,k])>cutoff).astype(int)
            r=dict(model=name,held_out=fam,step=k,cutoff=cutoff)
            for key,x in [('bit',bit),('margin',bit*2+mag),('oracle',bit*2+truth),
                          ('both',bit*4+2*mag+truth)]:
                n=np.bincount(x[tr],minlength=8)
                y=np.bincount(x[tr],weights=nxt[tr],minlength=8)
                p=((y+.5)/(n+1))[x[te]]
                r[key]=float(-np.log(np.where(nxt[te],p,1-p)).mean())
            rows.append(r)
    sub=[r for r in rows if r['model']==name]
    for fam in ['overall']+sorted(set(family)):
        out=np.array([[r[key] for key in ('bit','margin','oracle','both')] for r in sub if fam=='overall' or r['held_out']==fam]).mean(axis=0)
        print(name,fam,*['%.6f'%v for v in out])
with (base/'heldout.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
