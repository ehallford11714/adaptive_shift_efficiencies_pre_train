"""Exact arithmetic checks for QuantileBound.md. Run with Python 3.

Only the standard library is needed. Every finite decimal is parsed as a
rational number. These checks cover the numerical parts of the argument.
The analytic inequalities are proved in the accompanying mathematical note.
"""

from fractions import Fraction as Q


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def atanh_bounds(x):
    """Use the positive series through x^127 and a geometric tail."""
    check(0 < x < 1, "atanh argument")
    partial = sum(x**j / j for j in range(1, 128, 2))
    return partial, partial + x**129 / (129 * (1 - x*x))


def atan_lower(x):
    """Ten terms of the alternating arctangent series end with a minus."""
    check(0 < x < 1, "atan argument")
    return sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(10))


def check_upper():
    # atan(1/2) + atan(1/3) = pi/4 by the tangent addition formula.
    A = Q(".78539")
    check(atan_lower(Q(1, 2)) + atan_lower(Q(1, 3)) > A, "pi/4")

    lo, hi = Q("1.19967864025"), Q("1.19967864026")
    check(atanh_bounds(1/lo)[0] > lo, "c lower")
    check(atanh_bounds(1/hi)[1] < hi, "c upper")
    check(Q("1.1996786") < lo < hi < Q("1.1996787"), "rounded bracket")
    lam_lo, lam_hi = (1 + lo**2)/4, (1 + hi**2)/4
    check(Q(".6098072099") < lam_lo < lam_hi < Q(".6098072100"), "lambda")
    check(lam_hi < Q(".78091")**2, "limiting upper bound")
    print("0.6098072099 < lambda < 0.6098072100 and sqrt(lambda) < 0.78091")

    B, D, H = Q(".56220"), Q(".1314"), Q(".10981")
    B_sq_lo = lo**2 * (lo**2 - 1)/2
    check(B_sq_lo > B**2, "projection lower bound")
    check(Q(1, 3) - B_sq_lo < D**2, "orthogonal component upper bound")
    half = Q(1, 2)
    check(lam_hi - half < H, "spectral gap upper bound")

    target, p0, end = Q(".695"), Q(".7"), Q(".421")
    check(half + H*p0**2 - Q(1, 14) < target**2, "small p")
    check((1 - p0)/(1 + p0) < end**2, "range of y")
    check(A + B*p0 - D > 0, "lower bound may be squared")

    # y^2 = (1-p)/(1+p). Multiply target^2 - T by 14*(1+y^2)^2.
    # The three terms are U*(1+y^2)^2, -V*(1-y^2)^2 and (a+b*y+c*y^2)^2.
    U, V = 14*(target**2 - half), 14*H
    a, b, c = A + B, -2*D, A - B
    poly = (U-V+a*a, 2*a*b, 2*U+2*V+b*b+2*a*c, 2*b*c, U-V+c*c)
    check(poly == tuple(map(Q, (".0410088081", "-.708293304", "3.2699810642",
                                "-.117308664", "-1.7251762239"))), "quartic")
    u, v, w, r, s = poly
    mid, first, second = Q(".25"), Q("3.13"), Q("2.90")
    check(r < 0 and s < 0, "decreasing quadratic coefficient")
    check(w + r*mid + s*mid**2 >= first, "first interval coefficient")
    check(v*v < 4*first*u, "first interval discriminant")
    check(w + r*end + s*end**2 >= second, "second interval coefficient")
    check(u + v*mid + second*mid**2 > 0, "second interval minimum")
    check(v + 2*second*mid > 0, "second interval derivative")
    print("Both intervals give a uniform positive gap for C_3 < 0.695")


def groups(positions, masses):
    """Return delta, L, and the coefficient of 1/k for equal group sizes."""
    check(len(positions) == len(masses), "group lengths")
    check(all(0 < s <= 1 for s in positions), "positions")
    check(all(s < t for s, t in zip(positions, positions[1:])), "ordering")
    check(all(b > 0 for b in masses) and sum(masses) == 1, "masses")
    pairs = list(zip(positions, masses))
    delta = sum(b*s*s for s, b in pairs)
    loss = sum(b*c*(1 + s*t*min(s, t)/delta)/(1 + max(s, t))
               for s, b in pairs for t, c in pairs) / 2
    correction = sum(b*b*(1 + s*s/delta) for s, b in pairs) / 4
    return delta, 1-loss, correction


def check_lower():
    small = groups([Q(1, 4), Q(1)], [Q(2, 3), Q(1, 3)])
    check(small == (Q(3, 8), Q(7, 12), Q(25, 108)), "two groups")
    positions = [Q(t, 100) for t in (4, 11, 17, 24, 31, 39, 48, 60, 76, 100)]
    masses = [Q(b, 100) for b in (10, 10, 11, 10, 10, 9, 7, 6, 4, 23)]
    large = groups(positions, masses)
    check(large == (Q(8111, 25000), Q(1723704854979782713, 2906974343181480000),
                    Q(24868957, 324440000)), "ten groups")
    check(large[1] > Q(".77003")**2, "limiting lower bound")
    for dimension, (_, leading, correction) in [(4, small), (20, large)]:
        print(f"C_({dimension}k)^2 >= {leading} - ({correction})/k")
    print("The lower bound in the limit is strictly greater than 0.77003")


if __name__ == "__main__":
    check_upper()
    check_lower()
