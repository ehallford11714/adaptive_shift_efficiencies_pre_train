"""Produce the cost and mechanism certificates from frozen records. Standard library only."""
import csv,json,math
from statistics import mean,median
from pathlib import Path
seeds=(42,43,44)
policies=('adaptive','uniform','highest')
def read(path):
    with open(path,newline='') as f:return list(csv.DictReader(f))
def write(name,rows):
    with open('data/'+name+'.csv','w',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]))
        w.writeheader()
        w.writerows(rows)
def curves(seed,w,method):
    return sorted([r for r in cv if int(r['seed'])==seed and int(r['width'])==w and r['method']==method and int(r['period']) in (0,100)],key=lambda r:int(r['step']))
def first(c,tau):return next(r for r in c if float(r['loss'])<=tau)
def cost(w):return 512*(144*w*w+1926*w)
cv=read('reference/curves.csv')
pairs=[]
for s in seeds:
    dense=first(curves(s,512,'dense'),2.30)
    for mode,tau in [('main',2.30),('strict',float(dense['loss']))]:
        for w,m in [(128,'adaptive'),(128,'fixed'),(128,'random'),(64,'fixed')]:
            rows=curves(s,w,m)
            assert all(int(r['train_flops'])==cost(w)*int(r['step']) for r in rows)
            if min(float(r['loss']) for r in rows)>tau:
                assert mode=='strict' and (w,m)==(64,'fixed')
                continue
            pt=first(rows,tau)
            post=[float(r['loss']) for r in rows if int(r['step'])>=int(pt['step'])]
            ratio=cost(512)*int(dense['step'])/(cost(w)*int(pt['step']))
            if m=='adaptive':
                assert ratio>4 and (mode!='strict' or max(post)<=tau)
            pairs.append(dict(seed=s,mode=mode,method=m,width=w,target=tau,dense_step=int(dense['step']),
               dense_loss=float(dense['loss']),step=int(pt['step']),loss=float(pt['loss']),ratio=ratio,
               max_subsequent=max(post),elapsed_ratio=float(dense['train_seconds'])/float(pt['train_seconds'])))
write('cost',pairs)
print('Stricter paired comparisons')
for p in pairs:
    if p['mode']=='strict' and p['method']=='adaptive':print(p)

records=[]
paths=[]
for seed in seeds:
    rows=read(f'data/{seed}_adaptive.csv')
    rand=read(f'data/{seed}_random.csv')
    for x in rows+rand:
        assert int(x['seed'])==seed and len(set(x['removed'].split()))==16 and len(set(x['added'].split()))==16
        for k in ['jump','pre','post','linear','kl','next_energy','retained_score']:
            if x[k]!='':x[k]=float(x[k])
        assert abs(x['jump']-x['linear']-x['kl'])<1e-10 and x['kl']>=-1e-10
    for step in range(100,1200,100):
        chunk=[r for r in rows if int(r['step'])==step]
        assert len(chunk)==18 and len({r['added'] for r in chunk})==len({r['pre'] for r in chunk})==1
        rec=dict(seed=seed,step=step,pre=chunk[0]['pre'])
        for branch in policies:
            b=[r for r in chunk if r['branch']==branch]
            assert len(b)==(16 if branch=='uniform' else 1)
            for key in ['jump','linear','kl','next_energy','retained_score']:
                rec[branch+'_'+key]=mean(x[key] for x in b)
        assert rec['adaptive_retained_score']>=.875
        rec['uniform_minus_adaptive']=rec['uniform_jump']-rec['adaptive_jump']
        rec['pair_wins']=sum(r['jump']>rec['adaptive_jump'] for r in chunk if r['branch']=='uniform')
        records.append(rec)
    for method,rr in [('adaptive',rows),('random',rand)]:
        hist=curves(seed,128,method)
        initial=float(hist[0]['loss'])
        final=float(hist[-1]['loss'])
        swaps=[x for x in rr if x['branch']==method]
        assert len(swaps)==11
        ordered=sorted(swaps,key=lambda p:int(p['step']))
        gains=sum(x-y for x,y in zip([initial]+[p['post'] for p in ordered],[p['pre'] for p in ordered]+[final]))
        shock=sum(x['jump'] for x in swaps)
        assert abs(initial+shock-gains-final)<1e-10
        paths.append(dict(seed=seed,method=method,initial=initial,final=final,shock=shock,between_gain=gains))
write('decisions',records)
write('paths',paths)
def summary(rows):
    result={}
    for k in rows[0]:
        if k not in ('seed','step'):result[k]=mean(r[k] for r in rows)
    for k,pred in {
        'better_than_average':lambda r:r['uniform_minus_adaptive']>0,
        'less_than_highest':lambda r:r['highest_jump']>r['adaptive_jump'],
        'beneficial_vs_no_swap':lambda r:r['adaptive_jump']<0,
        'future_above_chance':lambda r:r['adaptive_next_energy']>.875
    }.items():result[k]=sum(int(pred(r)) for r in rows)
    result['n']=len(rows)
    result['total_pair_wins']=sum(x['pair_wins'] for x in rows)
    return result
full=[dict(seed=s,**summary([r for r in records if s=='all' or r['seed']==s])) for s in (*seeds,'all')]
write('summary',full)
for x in full:print({k:round(v,6) if isinstance(v,float) else v for k,v in x.items() if k in ['seed','adaptive_jump','uniform_jump','highest_jump','future_above_chance','better_than_average','beneficial_vs_no_swap','total_pair_wins'] or x['seed']=='all'})
for row in paths:print(row)
