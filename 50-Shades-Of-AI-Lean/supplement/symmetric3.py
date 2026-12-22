"""An exact restricted maximum for three-channel calibration.

Requires SymPy. All assertions are exact. The last displayed decimal is only
for convenience. The unrestricted C_3 is at least the family maximum.
No assertion makes this the sharp constant for all curves.

Take -1,-h,0,h,1 with 0<h<1. Interpolate 0,A,V,B,0 linearly.
All three inner vectors have norm one. Put g=1/(2*(1+h)).
Choose A.V=B.V=g and A.B=2*g-1/2. This is possible in R^3 because
U=(A+B)/2, W=(B-A)/2 have squared norms m=1/4+g and w=3/4-g,
U.V=g, W orthogonal to U,V, and m-g*g>0. The ten knot defects
are at most one, attained on chords through both outer endpoints.

By reflection symmetry it suffices to fit L(t)=a+tb with a in span(U,V)
and b in span(W). One can average any line with its reflected copy.
For symmetric weights ((1-b-c)/2,b/2,c,b/2,(1-b-c)/2), reusing b for
a scalar mass, the least mean square residual is R below. The fitted
intercept is bU+cV and the slope is kW with k=bh/delta. This value R
is a lower bound on the square of the best uniform error. At an interior
weight maximum the errors at endpoints, inner pair and center have equal
squared norm (the b and c derivatives are the differences), so R equals
the squared best uniform error. To cover h where the maximizing design
uses zero weights, use the standard finite minimax identity: the minimum
of the largest squared error equals the maximum, over probability weights,
of the least mean square residual. This also follows by the contact-weight
criterion. Symmetrizing weights only increases the minimum by concavity.

The face b=0 gives R<=1/4. On b+c=1, R=b*c*||U-V||^2 <=1/4.
On c=0, delta<=1 and m+w*h^2=(3-2h+3h^2)/4>=2/3 give R<=3/8.
At h=0, omitting the nonpositive regression-slope term gives R<=3/8,
including the limiting case delta=0. At h=1 use delta<=1 and
R<=b+c-b^2-b*c/2-c^2<=2/5. Thus a trial above 2/5 implies
an interior maximum. The code checks these identities, eliminates the
critical equations, and proves uniqueness of the interior solution.
"""
from itertools import combinations
import sympy as S
b,c,h,k,z = S.symbols("b c h k z")
q = S.Rational
g = 1/(2*(1+h))
m,w = q(1,4)+g, q(3,4)-g
delta = 1-c-(1-h*h)*b
R = b+c-m*b*b-2*g*b*c-c*c-w*h*h*b*b/delta
def zero(expr):
    assert S.cancel(expr) == 0
def numer(expr):
    return S.factor(S.cancel(expr).as_numer_denom()[0])
def coeff_nonnegative(expr):
    return all(co >= 0 for co in S.Poly(S.cancel(expr),z).all_coeffs())

# Check each squared knot defect as a function of h.
t=[-1,-h,0,h,1]
G=S.Matrix([[1,g,2*g-q(1,2)],[g,1,g],[2*g-q(1,2),g,1]])
for i,j,l in combinations(range(5),3):
    alpha = (t[j]-t[i])/(t[l]-t[i])
    v = [0]*5
    v[i],v[j],v[l]=alpha-1,1,-alpha
    x=S.Matrix(v[1:4])
    diff=S.cancel(1-(x.T*G*x)[0])
    # Substitute h=z/(1+z). Both polynomials nonnegative when z>0.
    num,den=S.cancel(diff.subs(h,z/(1+z))).as_numer_denom()
    assert coeff_nonnegative(num) and coeff_nonnegative(den)
    if i==0 and l==4:
        zero(diff)

zero(R.subs(b,0)-(q(1,4)-(c-q(1,2))**2))
zero(R.subs(c,1-b)-b*(1-b)*(m+1-2*g))
zero(m+w*h*h-(q(2,3)+q(3,4)*(h-q(1,3))**2))
no_slope = b+c-m*b*b-2*g*b*c-c*c
zero(q(3,8)-no_slope.subs(h,0) -
     ((c-q(1,4)+(b-q(1,2))/2)**2+(b-q(1,2))**2/2))
zero(q(2,5)-(no_slope-w*h*h*b*b).subs(h,1) -
     (q(5,8)*(b+c-q(4,5))**2+q(3,8)*(b-c)**2))
assert R.subs({b:q(49,100),c:q(27,100),h:q(26,100)}) > q(2,5)
# Stationary conditions with the auxiliary slope k.
fb = 1-2*m*b-2*g*c-2*w*h*k-w*(1-h*h)*k*k
fc = 1-2*g*b-2*c-w*k*k
fh = -g.diff(h)*(b+2*c-h*k)-2*w*k+2*w*h*k*k
fk = k*delta-b*h
for expr,v in [(fb,b),(fc,c),(b*fh,h)]:
    zero(R.diff(v)-expr.subs(k,b*h/delta))
assert S.factor(S.Matrix([fb,fc]).jacobian([b,c]).det()) == (h*h+4*h+2)/(h+1)**2
sol = {x:S.factor(y) for x,y in S.solve([fb,fc],[b,c]).items()}
A,B=numer(fh.subs(sol)), numer(fk.subs(sol))
res=S.resultant(A,B,k)
P=S.cancel(res/(256*(h+1)**3*(3*h+1)*(h*h+4*h+2)**2))
assert S.Poly(P,h).degree()==12
print('P(h) =',P)
# Descartes' rule and a rational bracket certify exactly one admissible h.
co=S.Poly(S.cancel((1+z)**12*P.subs(h,z/(1+z))),z).all_coeffs()
assert sum(1 for x,y in zip(co,co[1:]) if x*y<0)==1
assert P.subs(h,q('0.259008407960024'))>0>P.subs(h,q('0.259008407960026'))
lin=S.subresultants(B,A,k)[-2]
L=S.Poly(lin,k)
assert L.degree()==1 and all(x>0 for x in S.Poly(L.LC(),h).all_coeffs())
K=-L.TC()/L.LC()
# An independent exact bracket for the attained squared ratio uses
# polynomial remainders modulo P, and rational interval arithmetic.
def reduced(expr):
    N,D=S.cancel(expr).as_numer_denom()
    return S.rem(N,P,h),S.rem(D,P,h)
def value(expr):
    N,D=reduced(expr)
    return S.rem(N*S.invert(D,P,h),P,h)
k0=value(K)
b0=value(sol[b].subs(k,k0))
c0=value(sol[c].subs(k,k0))
r0=value((no_slope-w*h*b*k).subs({b:b0,c:c0,k:k0}))
print('R(h) on the selected root =',r0)
u,v=q('0.259008407960024'),q('0.259008407960026')
for _ in range(170):
    mid=(u+v)/2
    if P.subs(h,mid)>0: u=mid
    else: v=mid
lo=hi=0
for (i,),coef in S.Poly(r0,h).terms():
    lo+=coef*(u if coef>0 else v)**i
    hi+=coef*(v if coef>0 else u)**i
assert q('0.63703783220210411956')**2<lo<=hi<q('0.63703783220210411957')**2
print('Certified restricted optimum between 0.63703783220210411956 and 0.63703783220210411957')
print('h ≈',S.N(u,22))
