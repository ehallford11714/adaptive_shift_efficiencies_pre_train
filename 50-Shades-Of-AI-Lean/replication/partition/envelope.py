"""Exact task envelopes and fixed-threshold quotients on a finite pseudometric.

D includes any decoder slope. Labels 0,...,m represent values 0,...,m*delta.
Pass integers, fractions.Fraction or rational strings, never binary floats.
Every matrix is indexed by the original states, including any duplicates.
Internally we clear denominators once, then perform integer arithmetic.

Correctness of envelope
-----------------------
Write a=2*epsilon, B=m*delta, and d=min(D,B) entrywise. Clipping preserves
the triangle inequality and does not change the error of any grid task.
For fixed a, feasible label differences obey the edge capacities
floor((d+a)/delta). The maximum difference between i,j is Q[i,j], the
shortest-path distance capped at m. The j-th column attains that value.
Consequently E[i,j] = max_{a>=0} (delta*Q[i,j]-a), by using a task's
own doubled error in one direction and an attaining column in the other.

On [0,delta], Q changes only when an edge capacity jumps. Take 0 and the
left endpoints of all constant intervals, including a possible endpoint
jump at delta. Each edge supplies at most one interior point. This uses
O(n^2) thresholds and O(n^5) integer operations, independent of the number
of labels, with bit costs depending on the rational inputs and m.

For m>=1, a>=delta, the direct edge and the cap give delta*Q[i,j]-a <=
u=min(d[i,j], B-delta). For i!=j choose k=ceil(u/delta)+1 <= m and
a=k*delta-u >= delta. Every path of r>=1 edges has

    delta * sum_e floor((d_e+a)/delta)
          > sum_e d_e + r*(a-delta) >= u+a-delta = (k-1)*delta.

Thus Q[i,j]>=k and this upper bound is attained. The diagonal is zero
at a=0. For binary tasks, Q=1 iff every path contains an edge of length
at least delta-a. The envelope is therefore the capped minimax distance.
"""

from fractions import Fraction
from math import lcm
from numbers import Rational
from operator import index


def _rational(x):
    if isinstance(x, bool) or not isinstance(x, (Rational, str)):
        raise TypeError("use int, Fraction or a rational string")
    return Fraction(x)


def _prepare(D, delta, m, epsilon=0):
    if isinstance(m, bool):
        raise TypeError("m must be an integer")
    m = index(m)
    step, eps = _rational(delta), _rational(epsilon)
    if m < 0 or step <= 0 or eps < 0:
        raise ValueError("require m >= 0, delta > 0 and epsilon >= 0")
    rows = [[_rational(x) for x in row] for row in D]
    n = len(rows)
    if not n or any(len(row) != n for row in rows):
        raise ValueError("D must be nonempty and square")
    scale = lcm(step.denominator, eps.denominator,
                *(x.denominator for row in rows for x in row))
    d = [[int(x * scale) for x in row] for row in rows]
    for i, row in enumerate(d):
        if row[i] or any(x < 0 or x != d[j][i] for j, x in enumerate(row)):
            raise ValueError("D must be symmetric, nonnegative and zero on its diagonal")
        for k, offset in enumerate(row):
            if any(x > offset + y for x, y in zip(row, d[k])):
                raise ValueError("D violates the triangle inequality")
    step = int(step * scale)
    cap = m * step
    return ([[min(cap, x) for x in row] for row in d],
            step, m, int(2 * eps * scale), scale)


def _fractions(matrix, scale):
    return [[Fraction(x, scale) for x in row] for row in matrix]


def _quantized(d, step, m, a):
    # Saturating an edge at m before closure is valid for nonnegative weights.
    q = [[min(m, (x + a) // step) for x in row] for row in d]
    for i, row in enumerate(q):
        row[i] = 0  # A path may be empty even when a >= step.
    for k, via in enumerate(q):
        for row in q:
            offset = row[k]
            if offset == m:
                continue
            for j, tail in enumerate(via):
                if offset + tail < row[j]:
                    row[j] = offset + tail
    return q


def quantized_matrix(D, delta, m, epsilon=0):
    """Return integer Q at any nonnegative tolerance epsilon."""
    d, step, m, a, _ = _prepare(D, delta, m, epsilon)
    return _quantized(d, step, m, a)


def quotient(D, delta, m, epsilon=0):
    """Return delta*Q for 2*epsilon < delta. Equal rows share a symbol."""
    d, step, m, a, scale = _prepare(D, delta, m, epsilon)
    if a >= step:
        raise ValueError("the quotient guarantee requires 2*epsilon < delta")
    q = _quantized(d, step, m, a)
    return [[Fraction(step * x, scale) for x in row] for row in q]


def _minimax(d):
    # In-place Floyd-Warshall over min and max on the clipped distances.
    for k, via in enumerate(d):
        for row in d:
            offset = row[k]
            for j, tail in enumerate(via):
                if max(offset, tail) < row[j]:
                    row[j] = max(offset, tail)
    return d


def binary_envelope(D, delta):
    """Return the full error envelope for tasks with values 0 and delta."""
    d, _, _, _, scale = _prepare(D, delta, 1)
    return _fractions(_minimax(d), scale)


def envelope(D, delta, m):
    """Return E[i,j] = max_b (delta*abs(b[i]-b[j]) - 2*error_D(b)).

    In the uniform-grid setting E is a pseudometric. For m>=2, a triangle
    E[i,k] > E[i,j]+E[j,k] requires some adjacent edge, say i,j, strictly
    reduced from clipped D. Thus E[i,j] >= B-delta. At an attaining a for
    i,k we need Q[i,k]=m and E[j,k]<delta-a, giving Q[j,k]=0. The triangle
    inequality for Q then gives Q[i,j]=m, contradicting E[i,j]<E[i,k].
    """
    d, step, m, _, scale = _prepare(D, delta, m)
    if m == 0:
        return _fractions(d, scale)
    if m == 1:
        return _fractions(_minimax(d), scale)
    out = [[min(x, (m - 1) * step) for x in row] for row in d]
    thresholds = {0, step}
    thresholds.update((-x) % step for row in d for x in row)
    for a in sorted(thresholds):
        q = _quantized(d, step, m, a)
        for row, bounds in zip(out, q):
            for j, qij in enumerate(bounds):
                row[j] = max(row[j], step * qij - a)
    return _fractions(out, scale)
