"""Small exact arithmetic certificate. Python 3 standard library, no training needed.
Validates the numerical inequalities in the proof, independently of floating-point logs.
"""
from fractions import Fraction as Q
from math import floor,ceil
N = 10**13
L,D,w,V,Tmax = 333,50000,12500,20000,178666
def weights(x):return x*(12*L*x+4*L+2+Tmax+V)
def cost(x,t):return 72*L*x*x+12*L*t*x+6*V*x
def log_unit(x,terms=32):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    s=2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    r=2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return s,s+r
def logpos(x):
    assert type(x)==Q and x>0
    if x<1:
        lo,hi=logpos(1/x)
        return -hi,-lo
    k=0
    while x>=2:
        k+=1
        x/=2
    a,b=log_unit(x)
    c,d=log_unit(Q(2))
    return a+k*c,b+k*d
def enclose(bounds):
    a,b=bounds
    scale=10**12
    def dec(n):return str(n//scale)+'.'+str(n%scale).zfill(12)
    return '['+dec(floor(scale*a))+', '+dec(ceil(scale*b))+']'
def case(g,off):
    n=N//V
    major,rem=divmod(n-(V-g)*off,g)
    assert rem==0 and V*(g*major+(V-g)*off)==N
    p=Q(major,n)
    q=Q(off,n)
    assert p>q>0 and g*p+(V-g)*q==1 and V%g==0 and V//g<=D
    h=tuple(g*p*a+(V-g)*q*b for a,b in zip(logpos(1/p),logpos(1/q)))
    assert h[1]<Q(23,10)
    print('group size',g,'major count per token',major,'other count',off)
    print('entropy',enclose(h))
    if g==1:
        ell=logpos(p/q)
        assert V-w-2==7498
        gap=tuple(Q(V-w-2,V)*q*(z-1+q/p) for z in ell)
        low=tuple(a+b for a,b in zip(h,gap))
        assert low[0]>Q(23,10)
        print('log ratio',enclose(ell))
        print('KL bound',enclose(gap))
        print('bound on narrow loss',enclose(low))
        assert low[0] > Q(23000242,10**7)
    else:
        assert V//g<=w
def main():
    assert weights(D)==N and weights(w)==626875000000
    print('Dense weights',weights(D),'Active weights',weights(w))
    for t in [1,4096,Tmax]:
        R=Q(cost(D,t),cost(w,t))
        print('T',t,'dense per token',cost(D,t),'active per token',cost(w,t),'ratio',enclose((R,R)))
        assert 4<R<16
        if t==4096:
            print('Maximum whole narrow tokens for 1000x at 10T dense tokens',floor(N*R/1000))
            print('Maximum narrow/dense token ratio for 5.13x',enclose((R*100/513,R*100/513)))
    case(2,3300)
    case(1,4601)
    print('Arithmetic assertions passed.')
if __name__=='__main__':main()
