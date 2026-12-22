"""Offline oracle and one-batch transfer on raw dense training gradients.
Run while or after dense training. The per-pair NPZ files store cumulative
energies for *every* common rank, grouped in the listed matrix order."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
import hashlib,json,argparse,time
from pathlib import Path
import numpy as np
from scipy.linalg import svd,svdvals
def analyze(before,after,output):
    with np.load(before) as a,np.load(after) as b:
        keys=a.files
        assert keys==b.files and len(keys)==12
        oracle=[];lagged=[];prior=[];shape=[]
        for key in keys:
            x=a[key].astype('float64');g=b[key].astype('float64')
            u,s,v=svd(x,full_matrices=False)
            e=svdvals(g)**2
            # lagged[r-1] is the sum of squared entries of the r x r top-left block.
            coords=(u.T@g)@v.T
            c=np.diag(np.cumsum(np.cumsum(coords**2,axis=0),axis=1))
            assert np.allclose(np.sum(e),np.sum(g*g),rtol=1e-10,atol=1e-20)
            assert np.allclose(np.sum(s*s),np.sum(x*x),rtol=1e-10,atol=1e-20)
            assert np.all(c<=e.cumsum()*(1+1e-8)+1e-19)
            oracle.append(e.cumsum());lagged.append(c.copy());prior.append((s*s).cumsum());shape.append(g.shape)
        digests=[hashlib.sha256(f.read_bytes()).hexdigest() for f in (before,after)]
        np.savez_compressed(output,matrices=keys,oracle=oracle,prior=prior,lagged=lagged,shapes=shape,digests=digests)
        q=np.sum(oracle,axis=0)
        print(output.name,'oracle r16',round(q[15]/q[-1],5),'lag r16',round(np.sum(lagged,axis=0)[15]/q[-1],5),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--grad',type=Path,default=Path('grad'))
    p.add_argument('--results',type=Path,default=Path('spectra'))
    p.add_argument('--wait',action='store_true')
    a=p.parse_args();a.results.mkdir(exist_ok=True)
    for step in (1,100,500,1000):
        for seed in (42,43,44):
            p=a.grad/f'{seed}_{step}.npz';q=a.grad/f'{seed}_{step+1}.npz'
            dest=a.results/f'{seed}_{step}.npz'
            if dest.is_file():continue
            if a.wait:
                start=time.monotonic()
                while not q.exists() or q.stat().st_size!=p.stat().st_size:
                    assert time.monotonic()-start<2400,'Timed out waiting for '+str(q)
                    time.sleep(5)
            analyze(p,q,dest)
