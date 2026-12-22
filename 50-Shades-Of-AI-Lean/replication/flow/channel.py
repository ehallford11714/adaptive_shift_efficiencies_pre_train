"""One-mode advection and diffusion in a periodic, free-slip channel.
The ordinate uses cell averages approximated by midpoint samples.
No input data. All summaries are generated from the same state trajectory.
"""
from pathlib import Path
import csv
import numpy as np
from scipy.fft import dct,idct
from scipy.special import jn_zeros,j0
from scipy.integrate import quad
from math import pi,sin,cos,log
root=Path(__file__).resolve().parent
A0=.95; K=2*pi; W=1/8; S=2*jn_zeros(0,1)[0]/pi
H=sin(K*W)/(K*W)
def shift(t):return (1-cos(pi*t))/8
def integrated(t):return pi*pi/64*(t/2-sin(2*pi*t)/(4*pi))
def mutual(r2):
    s=np.sqrt(np.maximum(0.,1-r2))
    return 1-s+np.log((1+s)/2)
def simulate(n,m,u,sh,diff):
    # n vertical cells, m steps per time unit.
    y=(np.arange(n)+.5)/n
    eigen=K*K+4*n*n*np.sin(pi*np.arange(n)/(2*n))**2
    f=np.exp(-diff*eigen/(2*m))
    def heat(a):
        if diff==0:return a
        return idct(f*dct(a,type=2,norm='ortho'),type=2,norm='ortho')
    profile=u+sh*np.cos(pi*y)
    a=np.full(n,A0,dtype=complex)
    out=[]
    for step in range(2*m+1):
        t=step/m
        if step:
            dist=shift(t)-shift((step-1)/m)
            a=heat(heat(a)*np.exp(-1j*K*dist*profile))
        r2=(a.real**2+a.imag**2)
        z=a.mean()
        q=r2.mean()/2
        coarse=abs(z)**2/2
        value=W/2*(abs(z)**2-H*(z*z).real)
        fine=W/2*(2*q-H*(a*a).mean().real)
        cost=integrated(t)*(u*u+sh*sh/2)
        rough=K*K*q+n*np.sum(abs(np.diff(a))**2)/2
        info=mutual(r2).mean()
        row=dict(t=t,info=info,Q=q,coarse=coarse,hidden=q-coarse,access=value,wideband=fine,
            action=cost,structure=rough,net=value-W/2*A0*A0*(1-H)-.1*cost,
            mean_re=z.real,mean_im=z.imag)
        assert -1e-11<=value<=fine+1e-11 and fine<=q+1e-11
        assert -1e-11<=coarse<=q+1e-11 and max(r2)<1
        if step:
            assert q<=out[-1]['Q']+1e-11 and info<=out[-1]['info']+1e-11
        if diff==0:
            assert abs(q-A0**2/2)<2e-12
            assert abs(z-A0*np.exp(-1j*K*u*shift(t))*j0(K*sh*shift(t)))<1e-10
        if sh==0:
            assert abs(z-A0*np.exp(-1j*K*u*shift(t)-diff*K*K*t))<1e-11
        out.append(row)
    return out
def export(name,rows):
    with (root/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
cases={'still':(0,0,.005),'plug':(1,0,.005),'echo':(0,S,0),'shear':(0,S,.005),
        'both':(1,S,.005),'translation':(1,0,0)}
if __name__=='__main__':
    traj=[]; summary=[]; checks=[]
    for name,(u,s,d) in cases.items():
        rows=simulate(128,256,u,s,d)
        traj.extend(dict(case=name,**r) for r in rows)
        for key in ['access','net']:
            r=max(rows,key=lambda a:a[key])
            summary.append(dict(case=name,snapshot='best_'+key,**r))
        for k in [0,256,512]:
            summary.append(dict(case=name,snapshot='fixed',**rows[k]))
            print(name,k,*(round(rows[k][c],7) for c in ('info','Q','coarse','access','wideband','action','structure')))
        for n,m in [(32,64),(64,128),(128,256),(256,512)]:
            test=rows if n==128 else simulate(n,m,u,s,d)
            deltas={metric:max(abs(test[m*k//64][metric]-rows[4*k][metric]) for k in range(129))
                   for metric in ['info','Q','coarse','access','wideband','structure']}
            checks.append(dict(case=name,ny=n,steps_per_unit=m,**deltas))
    export('paths.csv',traj);export('summary.csv',summary);export('resolution.csv',checks)
    # Check the binary Shannon integral separately by numerical quadrature.
    for r in np.linspace(0,A0,25):
        observed=quad(lambda x:(1+r*cos(K*x))*log(1+r*cos(K*x)),0,1,epsabs=1e-13)[0]
        assert abs(observed-mutual(r*r))<1e-12
    print('S, critical kappa at T=1',S,log((1+H)/(1-H))/(2*K*K))
    print('gain/cost optima',[(r['case'],r['t'],r['access'],r['net']) for r in summary if r['case']=='plug' and r['snapshot']!='fixed'])
    print('max differences fine', {k:max(r[k] for r in checks if r['ny']==256) for k in deltas})
