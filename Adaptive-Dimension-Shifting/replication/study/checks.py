"""Small deterministic checks, separate from the benchmark."""
import unittest, math, torch
import numpy as np
from train import GPT,data,batches,flops,loss,SEEDS,D,H,L,T,V,B,OPTS
from routing import Bank
import analyze

class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        torch.set_num_threads(1)
        cls.tr,cls.va,cls.alph=data()
    def setUp(self):
        torch.manual_seed(1023)
    def test_split(self):
        self.assertEqual((len(self.tr),len(self.va),len(self.alph)),(1003854,111540,65))
        self.assertEqual(self.tr.unique().numel(),65)
        tr,a,f=batches(self.tr,self.va,42)
        _,b,g=batches(self.tr,self.va,43)
        self.assertTrue(torch.equal(a,b) and torch.equal(f,g))
        self.assertTrue(torch.equal(g[:,1:].reshape(-1),self.va[1:111489]))
        self.assertEqual(a.shape,(64,T+1))
    def test_future_tokens(self):
        m=GPT(32)
        x=torch.randint(V,(2,64));y=x.clone();y[:,25:]=(y[:,25:]+1)%V
        self.assertTrue(torch.allclose(m(x)[:,:25],m(y)[:,:25],atol=1e-6))
    def test_count(self):
        for w in list(OPTS)+[D]:
            self.assertEqual(flops(w),analyze.count(w))
            self.assertEqual(flops(w,True),analyze.count(w,True))
            self.assertEqual(sum(p.numel() for p in GPT(w).parameters()),(12*L*w+T+V+4*L+2)*w)
    def test_analytic_spectrum(self):
        rng=np.random.default_rng(971)
        for m,n,r in [(13,13,5),(12,31,4),(16,8,3)]:
            a=rng.normal(size=(m,n));u,s,v=np.linalg.svd(a,full_matrices=False)
            z=(s[:r]**2).sum()
            self.assertAlmostEqual(z,np.sum((u[:,:r].T@a@v[:r].T)**2))
            for _ in range(20):
                q=np.linalg.qr(rng.normal(size=(m,r)))[0];p=np.linalg.qr(rng.normal(size=(n,r)))[0]
                proj=q@(q.T@a@p)@p.T
                self.assertLessEqual((proj**2).sum(),z+1e-12)
                self.assertAlmostEqual((a*proj).sum(),(proj**2).sum())
    def test_bank_roundtrip(self):
        w=32;m=GPT(w);opt=torch.optim.AdamW(m.parameters())
        b=Bank(m,w,42,'adaptive')
        loss(m,torch.randint(V,(2,T+1))).backward()
        b.observe(m);opt.step()
        init=b.idx.clone();start={};previous={}
        def params(p):return [p,opt.state[p]['exp_avg'],opt.state[p]['exp_avg_sq']]
        for k,p in m.named_parameters():
            start[k]=[x.detach().clone() for x in params(p)]
        b.ema.copy_(torch.arange(w))
        row=b.exchange(m,opt,1)
        self.assertEqual(row['retired'],[0,128,256,384])
        kept=torch.where(init==b.idx)[0]
        for key,p in m.named_parameters():
            for live,x in zip(params(p),start[key]):
                if x.ndim==1:
                    self.assertTrue(torch.equal(live[kept],x[kept]))
                elif key in ['tok.weight','pos.weight']:
                    self.assertTrue(torch.equal(live[:,kept],x[:,kept]))
                else:
                    for i in range(x.shape[0]//w):
                        for j in range(x.shape[1]//w):
                            coords=(i*w+kept[:,None],j*w+kept[None,:])
                            self.assertTrue(torch.equal(live[coords],x[coords]))
        self.assertEqual(b.bank['blocks.1.up.weight'][0].shape,(4*D,D))
        self.assertEqual(b.bank['blocks.0.qkv.weight'][0].shape,(3*D,D))
        # Independently reconstruct each packed group from the original indices.
        for key,p in m.named_parameters():
            for x,full in zip(start[key],b.bank[key]):
                if x.ndim==1:y=full[init]
                elif key in ['tok.weight','pos.weight']:y=full[:,init]
                else:
                    y=torch.cat([torch.cat([full[i*D+init[:,None],j*D+init[None,:]]
                          for j in range(x.shape[1]//w)],1) for i in range(x.shape[0]//w)],0)
                self.assertTrue(torch.equal(x,y))
    def test_opening(self):
        w=16
        m=GPT(w);n=GPT(w);n.load_state_dict(m.state_dict())
        before=m.tok.weight.clone()
        policy=Bank(m,w,42,'random')
        self.assertTrue(torch.equal(before,m.tok.weight))
        self.assertEqual(policy.count,sum(p.numel() for p in GPT(512).parameters()))
        x=torch.randint(V,(B,T))
        self.assertTrue(torch.equal(m(x),n(x)))

if __name__=='__main__':unittest.main(verbosity=2)
