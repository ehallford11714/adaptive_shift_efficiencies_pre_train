"""Follow-up prompted reasoning. Stop an item's trajectory before consuming a chat boundary."""
from runner import *
def lead(r):
    return ("<|im_start|>user\nExplain your reasoning step by step. Then give a Yes or No answer. "
            +r['question']+"<|im_end|>\n<|im_start|>assistant\nLet's reason step by step.\nFirst,")
def inputs(model,rows):
    ids=[model.enc(lead(r)) for r in rows]
    assert max(map(len,ids))<=S
    return (torch.tensor([[0]*(S-len(a))+a for a in ids]),
            torch.tensor([[0]*(S-len(a))+[1]*len(a) for a in ids]))
@torch.inference_mode()
def follow(name,root,dest):
    p=Path(dest);model=Model(root);rows=main_tasks()
    N=len(rows);d=model.shape['d']
    data={k:np.empty((N,K+1,d),dtype=np.float32) for k in ['path','cue']}
    data.update({k:np.empty((N,K+1),dtype=np.float32) for k in ['margin','mass']})
    data['tokens']=np.full((N,K),-1,dtype=np.int64)
    data['length']=np.full(N,K,dtype=np.int64)
    for i in range(0,N,BATCH):
        tm=time.time()
        x,m=inputs(model,rows[i:i+BATCH])
        idx=np.arange(i,i+len(m))
        c=DynamicCache()
        h,L=model.call(x,m,c)
        for k in range(K+1):
            data['path'][idx,k]=h.numpy()
            data['cue'][idx,k],data['margin'][idx,k],data['mass'][idx,k]=model.read(m,c)
            if k==K:break
            t=model.action('greedy',h,L)
            keep=~np.isin(t[:,0].numpy(),model.special)
            if not keep.all():
                done=idx[~keep]
                data['length'][done]=k
                for key in ['path','cue','margin','mass']:
                    data[key][done,k+1:]=data[key][done,k:k+1]
                if not keep.any():break
                idx=idx[keep];which=torch.tensor(np.flatnonzero(keep))
                c.batch_select_indices(which);t=t[which];m=m[which]
            data['tokens'][idx,k]=t[:,0].numpy()
            h,L,m=model.advance(t,m,c)
        print('follow',name,i,round(time.time()-tm,2),flush=True)
    assert all(np.isfinite(x).all() for x in data.values())
    assert not np.isin(data['tokens'],model.special).any()
    assert ((data['tokens']>=0).sum(1)==data['length']).all()
    np.savez_compressed(p/(name+'_follow.npz'),**data)
    # Surface form flags use all eight common one-token cases of Yes/No.
    words=['yes','no','Yes','No',' yes',' no',' Yes',' No']
    labels=[model.enc(w)[0] for w in words]
    assert all(len(model.enc(w))==1 for w in words)
    save(p/(name+'_flags.json'),dict(words=words,ids=labels))
if __name__=='__main__':follow(*sys.argv[1:])
