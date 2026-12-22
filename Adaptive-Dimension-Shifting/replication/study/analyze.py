"""Rebuild numerical summaries. Uses only NumPy plus the stored traces.
May be run on machines without PyTorch; no model training is performed.
"""
from pathlib import Path
import csv,json,math,hashlib,itertools,statistics as st
import numpy as np
D,H,L,T,B,V=512,4,2,64,8,65
SEEDS=[42,43,44]
WIDTHS=[16,32,64,128,256]
STEPS=1200
PAIRS=[1,100,500,1000]
TARGETS=['3.00','2.50','2.30','2.00','dense-final']
def count(w,tri=False):
    # Forward, input adjoint and parameter adjoint. QK and AV have two input adjoints.
    attn=2*(T*(T+1)//2 if tri else T*T)*w
    return 6*B*(L*(T*(3+1+4+4)*w*w+attn)+T*V*w)
def put(name,rows):
    f=Path('tables')/(name+'.csv')
    with f.open('w',newline='') as h:
        w=csv.DictWriter(h,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def med(x):return st.median(list(x))
def first(r,t):
    return next((x for x in r['curve'] if x['loss']<=t),None)
def name(s,w,m,k):return f'{s}_{w}_{m}_{k}'
def read_runs():
    runs={}
    for path in Path('results').glob('*/result.json'):
        r=json.loads(path.read_text())
        s,w,m,k=[r[f] for f in ['seed','width','method','period']]
        assert path.parent.name==name(s,w,m,k)
        assert (s,w,m,k) not in runs
        assert r['steps']==STEPS and r['threads']==1 and r['full_validation_tokens']==111488
        assert len(r['train_losses'])==STEPS and np.isfinite(r['train_losses']).all()
        assert 0<r['full_validation_loss']<8 and r['train_seconds']>0
        assert r['flops_step']==count(w) and r['tri_step']==count(w,True)
        assert r['params']==12*L*w*w+(T+V+4*L+2)*w
        assert r['bank_params']==(12*L*D*D+(T+V+4*L+2)*D if k else 0)
        assert [a['step'] for a in r['curve']]==sorted({0,1,5,*range(10,101,10),*range(125,STEPS+1,25)})
        assert all(a['train_flops']==count(w)*a['step'] and a['tri_flops']==count(w,True)*a['step'] for a in r['curve'])
        assert [a['step'] for a in r['shifts']]==(list(range(k,STEPS,k)) if k else [])
        ix=[j*D//H+i for j in range(H) for i in range(w//H)]
        seen=set(ix)
        for shift in r['shifts']:
            before=set(ix)
            after=shift['active']
            assert set(shift['retired'])==before-set(after)
            assert set(shift['incoming'])==set(after)-before
            assert len(set(after))==w and len(shift['incoming'])==H*math.ceil(w/H/8)
            assert all(x//(D//H)==j//(w//H) for j,x in enumerate(after))
            seen.update(after);ix=after
        r['seen']=len(seen)
        runs[s,w,m,k]=r
    assert len(runs)==66
    for (s,w,m,k),r in runs.items():
        assert r['stream']==runs[s,D,'dense',0]['stream']
        if k:
            base=runs[s,w,'fixed',0]
            assert r['initial']==base['initial']
            assert r['train_losses'][:k]==base['train_losses'][:k]
            assert [a['loss'] for a in r['curve'] if a['step']<=k]==[a['loss'] for a in base['curve'] if a['step']<=k]
    return runs
def audit_gradients():
    agg=[];mat=[];per=[]
    for s,step in itertools.product(SEEDS,PAIRS):
        with np.load(f'spectra/{s}_{step}.npz') as z:
            keys=z['matrices'];a=z['oracle'];b=z['lagged'];x=z['prior'];shape=z['shapes']
            assert len(keys)==12 and a.shape==b.shape==x.shape==(12,D)
            assert (b<=a*(1+1e-8)+1e-18).all()
            assert (np.diff(a,axis=1)>=0).all() and (np.diff(b,axis=1)>=-1e-14).all()
            assert (np.diff(np.diff(a,axis=1),axis=1)<=1e-9).all()
            den=a[:,-1].sum()
            q=a.sum(axis=0)/den
            for w in WIDTHS:
                row=dict(seed=s,step=step+1,rank=w)
                agg.append(dict(**row,oracle=q[w-1],transfer=b[:,w-1].sum()/den,
                          first_oracle=x[:,w-1].sum()/x[:,-1].sum(),
                          random_expected=(a[:,-1]*w*w/(shape[:,0]*shape[:,1])).sum()/den,
                          min_rank_97_65625=int(np.searchsorted(q,1000/1024)+1),
                          total_gradient_sq=den))
                for j,k in enumerate(keys):
                    mat.append(dict(**row,matrix=k,rows=shape[j,0],cols=shape[j,1],
                                  norm_sq=a[j,-1],best_sq=a[j,w-1],transfer_sq=b[j,w-1]))
    for t in [2,101,501,1001,'all']:
        for w in WIDTHS:
            a=[z for z in agg if z['rank']==w and (t=='all' or t==z['step'])]
            q=np.array([x['oracle'] for x in a]);b=np.array([x['transfer'] for x in a])
            per.append(dict(step=t,rank=w,snapshots=len(a),oracle_mean=q.mean(),transfer_mean=b.mean(),
                oracle_min=q.min(),oracle_max=q.max(),transfer_min=b.min(),transfer_max=b.max(),
                oracle_at_least_1000_of_1024=int((q>=1000/1024).sum()),
                min_rank_median=med(x['min_rank_97_65625'] for x in a),
                random_expected=np.mean([x['random_expected'] for x in a])))
    put('gradient_audit',agg);put('gradient_per_matrix',mat);put('gradient_summary',per)
    for r in per:
        if r['rank']==16:print(r['step'],round(r['oracle_mean'],5),round(r['transfer_mean'],5))
def analyze():
    Path('tables').mkdir(exist_ok=True)
    runs=read_runs()
    details=[];comp=[];prefix=[];curves=[];summary=[];smooth=[]
    maxerr=0.;overlaps=0
    for key,r in sorted(runs.items()):
        s,w,m,k=key
        lab=dict(seed=s,width=w,method=m,period=k)
        d=runs[s,D,'dense',0]
        c=r['curve']
        budget=max(STEPS*count(D,t)//(1000*count(w,t)) for t in (False,True))
        if w<D:
            pref=name(s,w,'fixed',0) if not k or k>=budget else name(s,w,m,k)
            rr=json.loads(Path(f'prefix/{pref}.json').read_text())
            assert rr['stream']==r['stream'] and rr['initial']==r['initial'] and rr['name']==pref
            val=rr['val'];assert len(val)==budget+1 and rr['train']==r['train_losses'][:budget]
            for a in c:
                if a['step']<=budget:
                    maxerr=max(maxerr,abs(val[a['step']]-a['loss']));overlaps+=1
            assert maxerr<1e-6
        for x in c:curves.append(dict(**lab,**x))
        details.append(dict(**lab,params=r['params'],bank_params=r['bank_params'],distinct_coordinates=r['seen'],
                initial=c[0]['loss'],last=c[-1]['loss'],best=min(x['loss'] for x in c),
                full_val=r['full_validation_loss'],step_flops=count(w),train_flops=count(w)*STEPS,
                validation_flops=(len(c)*4096+111488)*(count(w)//(B*T))//3,
                init_seconds=r['init_seconds'],train_seconds=r['train_seconds'],eval_seconds=r['eval_seconds'],
                router_seconds=r['router_seconds'],step_ratio=count(D)/count(w)))
        for target in TARGETS:
            tau=float(target) if target!='dense-final' else d['curve'][-1]['loss']
            ref=first(d,tau) if target!='dense-final' else d['curve'][-1]
            hit=first(r,tau)
            if target=='dense-final' and w==D:hit=ref
            def ratio(f):return ref[f]/hit[f] if ref and hit else ''
            comp.append(dict(**lab,target=target,tau=tau,dense_step=ref['step'] if ref else '',
               dense_flops=ref['train_flops'] if ref else '',first_step=hit['step'] if hit else '',
               prev_check=c[c.index(hit)-1]['step'] if hit and c.index(hit)>0 else '',
               loss_at_crossing=hit['loss'] if hit else '',train_flops_to_target=hit['train_flops'] if hit else '',
               training_elapsed=hit['train_seconds'] if hit else '',matmul_speedup=ratio('train_flops'),
               triangular_speedup=ratio('tri_flops'),elapsed_speedup=ratio('train_seconds')))
            if ref and w<D:
                for tri in [False,True]:
                    allowed=ref['step']*count(D,tri)//(1000*count(w,tri))
                    p=val[:allowed+1]
                    assert len(p)==allowed+1
                    prefix.append(dict(**lab,target=target,tau=tau,
                       accounting='triangular' if tri else 'square',ref_steps=ref['step'],allowance_steps=allowed,
                       best_val=min(p),best_step=p.index(min(p)),gap=min(p)-tau,success=int(min(p)<=tau)))
    for w,m,k in sorted(set(key[1:] for key in runs)):
        sel=[x for x in details if (x['width'],x['method'],x['period'])==(w,m,k)]
        assert len(sel)==3
        row=dict(width=w,method=m,period=k,step_ratio=count(D)/count(w),train_flops=STEPS*count(w))
        for metric in ['last','full_val','train_seconds','router_seconds','best','distinct_coordinates']:
            row[metric]=med(x[metric] for x in sel)
        for metric in ['full_val','last']:
            row[metric+'_min']=min(x[metric] for x in sel);row[metric+'_max']=max(x[metric] for x in sel)
        for target in TARGETS:
            ok=[x for x in comp if (x['width'],x['method'],x['period'])==(w,m,k) and x['target']==target and x['matmul_speedup']!='']
            row[target+'_hits']=len(ok)
            for metric in ['first_step','matmul_speedup','triangular_speedup','elapsed_speedup']:
                row[target+'_'+metric]=med(x[metric] for x in ok) if len(ok)==3 else ''
        summary.append(row)
        for i,x in enumerate(runs[42,w,m,k]['curve']):
            vals=[runs[s,w,m,k]['curve'][i]['loss'] for s in SEEDS]
            smooth.append(dict(width=w,method=m,period=k,step=x['step'],flops=x['train_flops'],median=med(vals),minimum=min(vals),maximum=max(vals)))
        print(w,m,k,round(row['full_val'],4),row['2.30_hits'],row['2.30_matmul_speedup'])
    # Secondary full refresh grid. A switch after the last affordable
    # update cannot alter that checkpoint, so use the identical fixed prefix.
    primarykeys=set(runs)
    primaryrows=len(prefix)
    for s,w,m,k in itertools.product(SEEDS,WIDTHS,['adaptive','random'],[1,10,100,1000]):
        if (s,w,m,k) in primarykeys:continue
        lab=dict(seed=s,width=w,method=m,period=k)
        d=runs[s,D,'dense',0];base=runs[s,w,'fixed',0]
        budget=max(STEPS*count(D,t)//(1000*count(w,t)) for t in (False,True))
        pref=name(s,w,'fixed',0) if k>=budget else name(s,w,m,k)
        rr=json.loads(Path(f'prefix/{pref}.json').read_text())
        assert rr['stream']==base['stream'] and rr['initial']==base['initial'] and rr['name']==pref
        val=rr['val'];assert len(val)==budget+1
        assert rr['train'][:k]==base['train_losses'][:min(k,budget)]
        assert val[0]==base['curve'][0]['loss']
        for target in TARGETS:
            tau=float(target) if target!='dense-final' else d['curve'][-1]['loss']
            ref=first(d,tau) if target!='dense-final' else d['curve'][-1]
            if not ref:continue
            for tri in [False,True]:
                allowed=ref['step']*count(D,tri)//(1000*count(w,tri))
                p=val[:allowed+1]
                assert len(p)==allowed+1
                prefix.append(dict(**lab,target=target,tau=tau,
                       accounting='triangular' if tri else 'square',ref_steps=ref['step'],allowance_steps=allowed,
                       best_val=min(p),best_step=p.index(min(p)),gap=min(p)-tau,success=int(min(p)<=tau)))
    for j,x in enumerate(prefix):
        x['phase']='full' if j<primaryrows else 'extra'
        w=x['width'];k=x['period']
        cap=max(STEPS*count(D,t)//(1000*count(w,t)) for t in (False,True))
        x['trace']=name(x['seed'],w,'fixed',0) if k>=cap else name(x['seed'],w,x['method'],k)
        x['switches_before_best']=max(0,(x['best_step']-1)//k) if k else 0
    assert len([x for x in prefix if x['target']=='2.30' and x['accounting']=='square'])==135
    put('runs',details);put('crossings',comp);put('budget',prefix);put('curves',curves)
    put('summary',summary);put('median_curves',smooth)
    s=count(D)/count(16)
    print('Replayed validation points overlapping original grid',overlaps,'max difference',maxerr)
    for tri in ['square','triangular']:
        for t in TARGETS:
            rows=[q for q in prefix if q['accounting']==tri and q['target']==t]
            if rows:print(tri,t,'hits',sum(x['success'] for x in rows),'of',len(rows),'smallest gap',min(x['gap'] for x in rows))
    audit_gradients()
if __name__=='__main__':analyze()
