"""Small numerical tests of the article's mathematics, separate from the proofs."""
import numpy as np
def log_softmax(a):
    z=a-a.max(axis=1,keepdims=True)
    return z-np.log(np.exp(z).sum(axis=1,keepdims=True))
def check_spectrum():
    rng=np.random.default_rng(128)
    nonzero=0
    for _ in range(400):
        n,v=rng.integers(6,36,2)
        k=int(rng.integers(1,min(n,v)-2))
        pi=rng.dirichlet(np.ones(n))
        logp=log_softmax(rng.normal(size=(n,v)))
        z=rng.normal(size=(n,k))@rng.normal(size=(k,v))
        z+=rng.normal(size=(1,v))
        logq=log_softmax(z*rng.choice([0.1,1.,10.,100.]))
        p=np.exp(logp)
        b=logp-logp.mean(axis=1,keepdims=True)
        radius=np.linalg.norm(b,axis=1).max()
        weight=np.sqrt(pi*p.min(axis=1))
        sv=np.linalg.svd(weight[:,None]*b,compute_uv=False)
        bound=(np.expm1(-radius)+radius)*np.sum(sv[k+1:]**2)/radius**2
        observed=np.sum(pi[:,None]*p*(logp-logq))
        assert bound>=0 and observed+1e-12>=bound
        nonzero+=int(bound>1e-15)
    assert nonzero==400
def check_groups():
    for m in [2,3,6,10,20]:
        for g in [1,2,5]:
            v=m*g
            z=np.repeat(np.eye(m),g,axis=0)
            q=.2/v
            p=(1-(v-g)*q)/g
            ratio=np.log(p/q)
            target=np.where(z@z.T>0,p,q)
            c=np.eye(v)-np.ones((v,v))/v
            assert np.linalg.matrix_rank(c@np.log(target)@c,tol=1e-9)==m-1
            for w in [m,m+7,2*m]:
                u=np.pad(z-1/m,((0,0),(0,w-m)))
                eps=1e-5
                gain=ratio*np.sqrt((1-1/m)/w+eps)
                normalized=(u-u.mean(axis=1,keepdims=True))*gain/np.sqrt(u.var(axis=1,keepdims=True)+eps)
                probs=np.exp(log_softmax(normalized@u.T))
                assert np.max(np.abs(probs-target))<1e-12
if __name__=='__main__':
    check_spectrum()
    check_groups()
    print("Passed 400 spectral checks and 45 tied-decoder constructions.")
