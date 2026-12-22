# A quantile bound for Euclidean affine stability

This is a written mathematical argument. It is separate from the Lean proofs.
The constants below are upper bounds. There is no claim of sharpness or priority.

For a continuous map into Euclidean d-space on the unit interval, write E for the least uniform error of an affine fit and D for the largest norm of a chord discrepancy at any intermediate point of any subinterval. The following estimates hold for every integer d ≥ 1.

$$
 C_d^2\le \lambda - \frac1{4d},\qquad
 \lambda=\frac{1+c^2}{4}=0.6098072099\ldots,
 \qquad c>1,\quad c=\operatorname{arctanh}(1/c).
$$

A second estimate in this note gives $C_3<0.695$. In particular the upper
bounds stay strictly below one as the output dimension grows.

## 1. An identity for finite contacts

Take a nonaffine curve. Let $t_i$ be distinct contacts for a best affine fit L and $p_i$ positive weights summing to one such that

$$
  \sum_i p_i r_i=\sum_i p_i t_i r_i=0,
  \qquad r_i=f(t_i)-L(t_i), \quad \|r_i\|=E.
$$

One can take $3\le n\le2d+1$ contacts. For completeness, the minimum exists since bounding both endpoint errors bounds the line parameters. The origin lies in the convex hull of $(r_i,t_i r_i)$ over the compact set of contacts. Otherwise a separating affine perturbation would reduce the squared errors strictly near that set, and compactness leaves a uniform gap away from it. Apply Carathéodory's theorem in dimension $2d$. Two distinct contacts cannot meet both moment constraints when E is positive.

Sort the contacts and rescale their abscissas to $x_i$ of weighted mean zero and variance one. This leaves chord errors unchanged. For each output coordinate $j$ form the matrix with rows $\sqrt{p_i}(1,x_i,r_{ij})$. The Gram matrix is diagonal by the two moment equations. Cauchy–Binet gives, after summing over j,

$$
 E^2=\sum_{i<j<k}p_i p_j p_k (x_k-x_i)^2\|e_{ijk}\|^2,
$$

where $e_{ijk}$ is the discrepancy of the middle value from the chord between
the outer values. Each minor, up to sign, is the square root of the weight
product times the abscissa span times the corresponding discrepancy component.
Consequently $E^2/D^2\le T$, with

$$
 T=\sum_{i<j<k}p_i p_j p_k (x_k-x_i)^2.
$$

## 2. A scalar quadratic form

Put $q(u)=x_i$ on successive bins of lengths $p_i$ on the unit interval,
$Q(u)=\int_0^u q$ and $a(u)=u^2-u+1/2$. Then $Q(0)=Q(1)=0$ and
$\|q\|_2=1$. Define

$$
 J(q)=\int_0^1 (a q^2 + 2Q^2).
$$

Expanding $\int_{u<v}(v-u)(q(v)-q(u))^2\,du\,dv$ and integrating by parts
gives J. In fact the two square terms give $\int a q^2$ and the cross
term gives $-2\int q(v)\int_0^v Q(u)\,du\,dv=2\int Q^2$. On bins i and k
the average of $v-u$ is the intervening mass plus $(p_i+p_k)/2$. Thus

$$
 T=J(q)-\frac12\sum_i p_i^2(1+x_i^2).
$$

Here we used $\sum_k p_k(x_i-x_k)^2=1+x_i^2$. The subtracted sum before
the factor $1/2$ is at least $\sum p_i^2+\min p_i\ge1/(n-1)$.
Indeed with $m=\min p_i$ the last expression is at least
$m^2+(1-m)^2/(n-1)+m\ge1/(n-1)$ for $n\ge3$.

Let $z=(2u-1)/c$, $g(u)=1-z\operatorname{arctanh}z$.
The equation for c has a unique root since the right side decreases from
infinity to zero. The function g is positive inside, vanishes linearly at
the endpoints, and direct differentiation gives

$$
 ((\lambda-a)g')'+2g=0.
$$

Integration by parts, or expanding the square, gives

$$
 \lambda\|q\|_2^2-J(q)=
 \int_0^1(\lambda-a)g^2\left( (Q/g)'\right)^2\,du\ge0.
$$

The boundary term $(\lambda-a)Q^2g'/g$ vanishes since Q is Lipschitz
and is zero at both endpoints. This proves the first stated bound.

## 3. A stronger bound in three dimensions

Set $q_0=-g'/\|g'\|_2$, $p=\langle q,q_0\rangle\in[0,1]$. Both functions are
nondecreasing with mean zero, so their inner product is nonnegative by
integrating $(q(v)-q(u))(q_0(v)-q_0(u))$ over the square. We claim that

$$
 J(q)\le \frac12+(\lambda-1/2)p^2.
$$

The differential equation gives the bilinear identity
$J(q_0,h)=\lambda\langle q_0,h\rangle$ for any mean-zero h, where the
left side denotes the polarization of J. On the subspace of mean-zero
functions whose primitives vanish at $1/2$, the same square identity on
each half with $g_1(u)=2u-1$ and $\lambda_1=1/2$ yields
$J(h)\le\|h\|^2/2$. The boundary term at $1/2$ is zero for the piecewise
smooth functions used here. If $r=q-pq_0$ violated that last inequality,
every nonzero element of the span of $r,q_0$ would violate it by
orthogonality. The span contains a nonzero function whose primitive
vanishes at $1/2$, a contradiction. This proves the claim.

Write $w(u)=2u-1$ and $B=\langle w,q_0\rangle$.
For $\phi(z)=\operatorname{arctanh} z+z/(1-z^2)$, elementary integration gives

$$
 \int_0^1 w\phi(w/c)\,du=c^3/2,\qquad
 \int_0^1\phi(w/c)^2\,du=c^4/(2(c^2-1)).
$$

For example, an antiderivative of $\phi^2$ is
$z\operatorname{arctanh}^2 z+z/(2(1-z^2))-\operatorname{arctanh}(z)/2$.
Hence $B=c\sqrt{(c^2-1)/2}$. By projecting w and q onto the complement
of the line spanned by $q_0$,

$$
 \int_0^1\sqrt{1+q^2}\,du
 \ \ge\ \int_0^1(\sqrt{1-w^2}+wq)\,du
 \ \ge\ \frac\pi4 + Bp - \sqrt{1/3-B^2}\sqrt{1-p^2}.
$$

The left side is also at least one. By Cauchy–Schwarz the sum
$\sum p_i^2(1+x_i^2)$ is at least the square of this integral divided by n.
In dimension three $n\le7$.

For numerical details, the series of arctanh through power 127, with a tail
bounded by $x^{129}/(129(1-x^2))$, certifies
$1.1996786<c<1.1996787$. Therefore $B>0.56220$,
$\sqrt{1/3-B^2}<0.1314$, $\lambda-1/2<0.10981$ and $\pi/4>0.78539$.
For $p\le0.7$ this gives $T\le0.5+0.10981(0.7)^2-1/14<0.695^2$.
Otherwise let $y=\sqrt{(1-p)/(1+p)}<0.421$. Then
$14(1+y^2)^2(0.695^2-T)$ is bounded below by

$$
 0.0410088081 - 0.708293304 y +3.2699810642 y^2
 -0.117308664 y^3 -1.7251762239 y^4.
$$

For $0\le y\le0.25$ the last three terms sum to at least $3.13y^2$.
The resulting lower quadratic has negative discriminant and positive leading
coefficient. For $0.25\le y\le0.421$ those terms sum to at least
$2.90y^2$, and the lower quadratic is positive and increasing on this interval.
Compactness of these two intervals gives a uniform strict gap. Therefore
$C_3<0.695$.

## 4. Lower bounds from symmetric groups of knots

Here is an independent construction for higher dimensions. It gives

$$
 C_{4k}^2\ge\frac7{12}-\frac{25}{108k}\quad (k\ge1),
 \qquad
 0.77003<\lim_{d\to\infty}C_d\le\sqrt\lambda<0.78091.
$$

The limit exists since adding a zero coordinate and projecting any fit back
shows monotonicity. The finite sample result proved in Lean as
`Sharp.good_fit` allows us to use any finite set of distinct knots.
Alternatively one can linearly interpolate and rescale the knot interval.
The greatest chord discrepancy of a polygonal curve occurs at knots. First
move the middle point to a knot by convexity, then move each outer point to
a knot since the chord value is a linear fractional function along each
outer segment, traversing a segment of possible values.

### A feasible Gram matrix

Use distinct knots in opposite pairs $\pm s_i$, with $0<s_i<1$. For $x\le z$
define the symmetric kernel

$$
 K(x,z)=\max\left\{\frac{1+x}{1+z},\frac{1-z}{1-x}\right\}.
$$

Choose unit vectors $v_x$ with Gram matrix $(I+K)/2$. To check existence,
for positive $s,t$ the entries have the form

$$
 K(\pm s,\pm t)=A(s,t)+B(s,t),\qquad
 K(\pm s,\mp t)=A(s,t)-B(s,t),
$$

where $A(s,t)=1/(1+\max(s,t))$ and $B(s,t)=\min(s,t)A(s,t)$.
Both are positive semidefinite kernels. Indeed A is the minimum of
$1/(1+s)$ and $1/(1+t)$, and the minimum kernel is the inner product
of indicators of intervals starting at zero. Products of Gram kernels
are Gram kernels by taking tensor products. Thus K is positive semidefinite
by summing an even and an odd Gram kernel. With N knots the vectors exist
in dimension N.

For $x<y<z$, set $a=(y-x)/(z-x)$ and $b=1-a$. By reflection suppose
$|z|\ge |x|$. Then
$K(y,z)=a+bK(x,z)$, since both maxima involving z take the first fraction.
Also $K(x,y)\ge(1-y)/(1-x)\ge b$. Therefore

$$
 \|v_y-bv_x-av_z\|^2
 =1+b^2+a^2-bK(x,y)-aK(y,z)+abK(x,z)\le1.
$$

This proves the defect bound simultaneously for every ordered triple.

### Weighted errors

Fix $m$ target positions $0<t_1<\cdots<t_m\le1$, positive masses $b_i$
with $\sum b_i=1$, and positive integers $k_i$. Place $k_i$ distinct
positive knots near $t_i$ and mirror them. Give every knot in the ith
pair of groups mass $b_i/(2k_i)$. Write $N=2\sum k_i$ and
$\delta=\sum b_i t_i^2>0$. For the actual knot masses $p_x$ the best
weighted mean squared affine error is

$$
 1-\left\|\sum p_x v_x\right\|^2
 -\frac{\left\|\sum p_x x v_x\right\|^2}{\sum p_x x^2}.
$$

This follows by completing squares using $\sum p_x x=0$. The expression
is at most the square of the best uniform error, hence at most $C_N^2$.
Let each group tend to its target, retaining distinct interior knots
at every finite step. The even and odd Gram formulas have continuous
limits at all positive targets including 1. The identity matrix part
of the Gram matrix stays indexed by the distinct knots. Thus

$$
 C_N^2\ge L-\sum_{i=1}^m\frac{b_i^2}{4k_i}
              \left(1+\frac{t_i^2}{\delta}\right),
 \qquad
 L=1-\frac12\sum_{i,j=1}^m b_i b_j
 \frac{1+t_i t_j\min(t_i,t_j)/\delta}{1+\max(t_i,t_j)} .
$$

Taking $k_i=k$, $t=(1/4,1)$ and $b=(2/3,1/3)$ gives $\delta=3/8$,
$L=7/12$ and the correction $25/(108k)$. For a stronger limit use

$$
 100t=(4,11,17,24,31,39,48,60,76,100),\qquad
 100b=(10,10,11,10,10,9,7,6,4,23).
$$

Again taking $k_i=k$ gives $\delta=8111/25000$ and, by rational summation,

$$
 C_{20k}^2\ge
 \frac{1723704854979782713}{2906974343181480000}
 -\frac{24868957}{324440000k}.
$$

The leading fraction exceeds $0.77003^2$, proving the lower limit stated above.
