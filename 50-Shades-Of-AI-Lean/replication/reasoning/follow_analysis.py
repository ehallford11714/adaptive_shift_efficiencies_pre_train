from analyze import *
def follow_summary(name):
    raw=np.load(P/(name+'_follow.npz'))
    rows=main_tasks()
    fam,y,folds,shuffle,delta=design(rows)
    model=load(name+'_model')
    d=raw['margin'].astype('d')
    L=logloss(d,y[:,None]);ok=acc(d,y[:,None])
    flags=load(name+'_flags')['ids']
    original=np.load(P/(name+'_internal.npz'))
    tokens=original['greedy_tokens']
    lengths=np.c_[np.isin(tokens,model['special']),np.ones(len(tokens),bool)].argmax(1)
    i=np.arange(len(y)); clipped=original['greedy_margin'][i,lengths].astype('d')
    geom_rows=geom(raw['path'],y)
    cue_rows=geom(raw['cue'],y)
    assigned=np.array([r['assigned'] for r in rows])
    res=dict(loss=delta(L[:,-1]-L[:,0]),accuracy=delta(ok[:,-1]-ok[:,0]),
             budget_counts=np.bincount(raw['length'],minlength=9).tolist(),
             first_lengths=np.bincount(lengths,minlength=9).tolist(),
             first_clipped=dict(loss=float(logloss(clipped,y).mean()),acc=float(acc(clipped,y).mean())),
             designated={str(k):[float(L[assigned==k,k].mean()),float(ok[assigned==k,k].mean())] for k in [0,2,4,8]},
             first_explicit=[int(np.isin(tokens[:,:k],flags).any(1).sum()) for k in range(9)],
             explicit=[int(np.isin(raw['tokens'][:,:k],flags).any(1).sum()) for k in range(9)])
    if min(raw['length'])==8:
        res['stopping']={str(c):policy(d,y,folds,model['shape'],c) for c in [0,.001,.01,.1]}
    # Secondary content task. Five grouped folds leave both pair members together.
    held=np.array([int(r['group'][len(r['family']):])%5 for r in rows])
    task=np.array([r['family'] in ('sum','order') for r in rows],int)
    grouped=[held==n for n in range(5)]
    sh=np.random.default_rng(709).permutation(task)
    grid=[];margins=[];family=[]
    for k in range(9):
        h=raw['cue'][:,k].astype('d')
        heads=probe(h,y,folds,shuffle)
        secondary=probe(h,task,grouped,sh)
        paired=probe(h,y,grouped,shuffle)
        P_loss=logloss(heads[:,0],y)
        if k==0:base=P_loss
        grid.append(dict(k=k,loss=L[:,k].mean(),accuracy=ok[:,k].mean(),
                         probe_loss=P_loss.mean(),probe_acc=acc(heads[:,0],y).mean(),
                         shuffled_loss=logloss(heads[:,1],y).mean(),pair_mass=raw['mass'][:,k].astype('d').mean(),
                         secondary_loss=logloss(secondary[:,0],task).mean(),
                         secondary_acc=acc(secondary[:,0],task).mean(),
                         within_loss=logloss(paired[:,0],y).mean(),within_acc=acc(paired[:,0],y).mean(),
                         yes_rate=(d[:,k]>0).mean(),cue_uniform=cue_rows[k]['uniform']))
        for j in i:
            margins.append(dict(item=j,k=k,head=d[j,k],probe=heads[j,0],null=heads[j,1],within=paired[j,0],secondary=secondary[j,0]))
        for f in folds:
            family.append(dict(k=k,family=fam[f][0],loss=L[f,k].mean(),acc=ok[f,k].mean(),probe_loss=P_loss[f].mean(),probe_acc=acc(heads[f,0],y[f]).mean()))
    res['probe']=delta(P_loss-base)
    write(name+'_follow_grid',grid);write(name+'_follow_margins',margins);write(name+'_follow_families',family)
    write(name+'_follow_geometry',geom_rows);write(name+'_follow_cue_geometry',cue_rows)
    (P/(name+'_follow_analysis.json')).write_text(json.dumps(res,indent=2,sort_keys=True)+'\n')
    print(name, res['loss'],res['budget_counts'])
if __name__=='__main__':
    for name in ('qwen','smol'):
        if (P/(name+'_flags.json')).exists():follow_summary(name)
