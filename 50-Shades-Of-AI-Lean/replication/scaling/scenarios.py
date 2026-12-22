"""Reproduce conditional numerical scenarios in the manuscript. No model data are fitted."""
from decimal import Decimal as D, localcontext
from pathlib import Path
from math import isqrt
import csv,json

root=Path(__file__).resolve().parent
a,b,A,B,E=map(D,('.34','.28','406.4','410.7','1.69'))
n0,s0,g,target=map(D,('1e11','110','20','200'))
ten=D(10)
def save(name,rows):
    with (root/name).open('w',newline='') as fh:
        w=csv.DictWriter(fh,fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)

def numeric():
    k=g/ten.ln()
    ceiling=s0+g/(1-ten**(-a))
    def crossing(t,dec=g,u=D(0)):
        return n0*ten**((t-s0-u)/dec)
    def parameter(n):return A*n**(-a)
    def residual(n):return parameter(n)+B*(20*n)**(-b)
    def score(n):return s0+k*(n/n0).ln()
    def bounded(n):return ceiling-(ceiling-s0)*(n/n0)**(-a)
    def score20(n):return s0-(k/a)*(residual(n)/residual(n0)).ln()
    def close(x,y):assert abs(x-y)<=D('1e-39')*max(abs(x),abs(y),D(1)),(x,y)
    nt=crossing(target)
    low=nt;high=D('1e19')
    assert score20(low)<target<score20(high)
    for _ in range(175):
        mid=(low+high)/2
        if score20(mid)<target:low=mid
        else:high=mid
    close(score20(high),target)
    intmin=isqrt(10**31)+1
    assert (intmin-1)**2<10**31<intmin**2
    close(nt*nt,D(10)**31)
    assert score(D(intmin-1))<target<score(D(intmin))
    close(bounded(n0),score(n0)); close(bounded(10*n0),score(10*n0))
    assert ceiling<150
    rows=[]
    for power in [9,10,11,12,13,14,15,D('15.5')]:
        n=ten**power
        dopt=(b*B/(a*A))**(1/b)*n**(a/b)
        r=parameter(n); d=B*(20*n)**(-b)
        lo=E+r; l20=lo+d; lopt=E+(1+a/b)*r
        close(lopt,E+r+B*dopt**(-b))
        rec_n=((a*A/(b*B))*(n*dopt)**b)**(1/(a+b))
        close(rec_n,n)
        close(crossing(score(n)),n)
        close(n0*((ceiling-s0)/(ceiling-bounded(n)))**(1/a),n)
        rows.append(dict(log10_N=power,N=n,r_N=r,L_param=lo,PPL_param=lo.exp(),
          D20=n*20,r_data20=d,L20=l20,PPL20=l20.exp(),C20=120*n*n,
          Dopt=dopt,Lopt=lopt,PPLopt=lopt.exp(),Copt=6*n*dopt,
          Slog=score(n),Sbounded=bounded(n),S20_same_beta=score20(n)))
    save('table.csv',rows)
    sens=[]
    for dec in map(D,[10,15,20,25,30]):
        n=crossing(target,dec)
        sens.append(dict(decade=dec,continuous_boundary=n,tokens20=20*n,flops20=120*n*n))
    save('sensitivity.csv',sens)
    shifts=[]
    for u in map(D,[0,20,40,60,70,80,90,100,110]):
        n=crossing(target,g,u)
        close(score(n)+u,target)
        shifts.append(dict(hypothetical_points=u,continuous_boundary=n,ratio=nt/n))
    save('shifts.csv',shifts)
    curves=[]
    for i in range(81):
        u=D(9)+D(i)/10;n=ten**u
        curves.append(dict(log10_N=u,Slog=score(n),Sbounded=bounded(n),S20=score20(n)))
    save('curves.csv',curves)
    close(-D('.6').ln(),-(D('.4').ln()+D('.9').ln())/2)
    def irt(s,d,alpha):return 1/(1+(-D(str(alpha))*(s-d)).exp())
    calibration=[dict(difficulty=D('145.4'),slope=x,score=target,
        mean=irt(target,D('145.4'),x),sufficient_loss=(1-irt(target,D('145.4'),x))*D(2).ln()) for x in ('.08','.21')]
    save('irt.csv',calibration)
    print('IRT examples',[(float(x['mean']),float(x['sufficient_loss'])) for x in calibration])
    out=dict(scenario_min_integer=intmin,linear_ceiling=ceiling,boundary=nt,
        parameter_only_excess_at_200=parameter(nt),excess20_at_200=residual(nt),
        optimal_curve_excess_at_200=(1+a/b)*parameter(nt),C20=120*nt*nt,Copt=rows[-1]['Copt'],
        parameter_change_130_170=parameter(ten**12)-parameter(ten**14),
        total_change20_130_170=residual(ten**12)-residual(ten**14),
        score20_at_original_boundary=score20(nt),crossing20_sensitivity=high)
    (root/'checks.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
    for key,value in out.items():print(key,value if type(value)==int else f'{value:.9g}')

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=60
        numeric()
