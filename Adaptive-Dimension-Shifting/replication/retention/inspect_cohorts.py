"""Analyze residence time and the two post-hoc controls. No third-party libraries."""
import csv,json,statistics
from pathlib import Path
here=Path(__file__).resolve().parent
study=here.parent/'study'/'results'
def output(name,rows):
    with (here/(name+'.csv')).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
def get(root,s,w,m,k):
    return json.loads((root/f'{s}_{w}_{m}_{k}'/'result.json').read_text())
def cross(r):
    return next((v['step'] for v in r['curve'] if v['loss']<=2.3),None)
res=[]; rows=[]; times=[]
for s in [42,43,44]:
    base=get(study,s,512,'dense',0)
    for w in [16,32,64,128,256]:
        for m in ['adaptive','random']:
            a=get(study,s,w,m,100)
            sh=a['shifts']; n=0;b=0
            survivor={128*h+j for h in range(4) for j in range(w//4)}
            for i,ev in enumerate(sh):
                survivor-=set(ev['retired'])
                if i:
                    incoming=set(sh[i-1]['incoming'])
                    both=len(incoming&set(ev['retired']))
                    n+=both;b+=len(incoming)
                    times.append(dict(seed=s,width=w,policy=m,retirement_update=ev['step'],
                                      incoming=len(incoming),retired_at_next=both))
            res.append(dict(seed=s,width=w,policy=m,eligible=b,retired=n,continuous=len(survivor)))
    for method,k in [('fixed',0),('adaptive',100),('random',100)]:
        main=get(study,s,128,method,k)
        for cohort in ([False,True] if k else [False]):
            r=get(here/'records',s,128,method,100) if cohort else main
            if cohort:
                assert r['train_losses'][:200]==main['train_losses'][:200]
                assert r['shifts'][0]==main['shifts'][0]
                assert all(set(a['incoming'])==set(b['retired']) for a,b in zip(r['shifts'],r['shifts'][1:]))
            step=cross(r)
            rows.append(dict(seed=s,first=method,after='newest' if cohort else method,
                step=step,saving=cross(base)*base['flops_step']/(step*r['flops_step']) if step else '',
                full=r['full_validation_loss'],change_vs_continued=r['full_validation_loss']-main['full_validation_loss'],
                same_initial_path=main['train_losses']==r['train_losses']))
output('turnover',res);output('next_switch',times);output('controls',rows)
for w in [16,32,64,128,256]:
    for m in ['adaptive','random']:
        part=[z for z in res if z['width']==w and z['policy']==m]
        print(w,m,sum(r['retired'] for r in part),sum(r['eligible'] for r in part),[r['continuous'] for r in part])
for i in range(5):
    part=rows[i::5]
    print(part[0]['first'],part[0]['after'],'median full',statistics.median(r['full'] for r in part),
        'median ratio',statistics.median(r['saving'] for r in part) if all(r['saving'] for r in part) else 'censored')
