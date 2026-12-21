"""Exact finite tests for atom-dimensions.md. Python 3.10+, no packages.

We fix the shape and count parallel shortest lifts, checking uniqueness.
The test does not count all coincidences of numerical ratios. Those can
depend on the shape. The atom statement in the paper averages over shapes.

Run python -B -O paper/directional/pairs/check_atom_dimensions.py.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, log
from random import Random
from statistics import median


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def cube(d):
    return tuple(tuple(int(i == j) for i in range(d)) for j in range(d))


def geometry(G):
    """Return the form Q and bounds m |v|^2 <= Q(v) <= B |v|^2."""
    off = [sum(abs(a) for a in row) - row[i] for i, row in enumerate(G)]
    m = min(row[i] - off[i] for i, row in enumerate(G))
    B = max(row[i] + off[i] for i, row in enumerate(G))
    check(m > 0 and tuple(zip(*G)) == G, G)
    return lambda v: sum(a*b*t for row, a in zip(G, v)
                         for b, t in zip(row, v)), m, B


def direct(G, p):
    """Independently minimize in every class. Count parallel pairs by
    oriented squared ratio, using integer Cauchy equality in coordinates.
    """
    d = len(G)
    Q, m, B = geometry(G)
    # The centered lift has each coordinate bounded by p//2.
    radius = isqrt(B*d*(p//2)**2//m)
    lifts = {}
    for v in product(range(-radius, radius+1), repeat=d):
        q = tuple(t % p for t in v)
        h = Q(v)
        if q not in lifts or h < lifts[q][0]:
            lifts[q] = h, v
        elif h == lifts[q][0]:
            lifts[q] = h, None
    del lifts[(0,)*d]
    check(len(lifts) == p**d-1 and all(v for _, v in lifts.values()), G, p)
    out = {}
    for a in range(1, p):
        counts = Counter()
        for q, (h, v) in lifts.items():
            j, w = lifts[tuple(a*x % p for x in q)]
            if (sum(x*y for x, y in zip(v, w))**2 ==
                    sum(x*x for x in v)*sum(y*y for y in w)):
                g = gcd(h, j)
                counts[j//g, h//g] += 1
        out[a] = counts
    return out


def primitive_counts(G, p):
    """Count primitive w with H*w inside p times the Voronoi cell.

    The covering radius squared is at most d*B/4 by rounding. Hence a
    possible w has Q(w) <= d*B*p^2/4. At each height with 4H^2*Q(w)
    <= d*B*p^2 the tests 2H |<z,w>| <= p Q(z) are automatic for
    Q(z) > d*B by Cauchy. All finite tests below use integer arithmetic.
    """
    d = len(G)
    Q, m, B = geometry(G)
    R = isqrt(d*B//m)
    tests = []
    for z in product(range(-R, R+1), repeat=d):
        if 0 < Q(z) <= d*B:
            normal = tuple(sum(a*t for a, t in zip(row, z)) for row in G)
            tests.append((normal, p*Q(z)))
    maxima = Counter()
    R = isqrt(d*B*p*p//(4*m))
    for w in product(range(-R, R+1), repeat=d):
        if gcd(*w) != 1:
            continue
        top = min(p//2, isqrt(d*B*p*p//(4*Q(w))))
        for z, bound in tests:
            b = 2*abs(sum(x*y for x, y in zip(w, z)))
            if b:
                top = min(top, bound//b)
            if not top:
                break
        maxima[top] += 1
    return {h: sum(c for u, c in maxima.items() if u >= h)
            for h in range(1, p//2+1)}


def verify(G, p):
    """Check the formula at every multiplier and sum over height shells."""
    d = len(G)
    observed = direct(G, p)
    F = primitive_counts(G, p)
    for a, counts in observed.items():
        expected = Counter()
        for b in range(1, p//2+1):
            c = abs((a*b+p//2) % p - p//2)
            g = gcd(b, c)
            expected[(c//g)**2, (b//g)**2] += F[max(b, c)]
        check(counts == expected, G, p, a, counts, expected)
    total = sum(c.total() for c in observed.values())
    check(total == sum((4*h-2)*f for h, f in F.items()), G, p)
    if G == cube(d):
        blocks = cube_blocks(p, d)
        check(total == sum(2*t*t*c for t, c in blocks), d, p)
        for a, counts in observed.items():
            check(counts.total() == cube_hits(blocks, p, a), d, p, a)
    return total


def intervals(n, i):
    """Group successive positive indices with the same floor quotient."""
    while i <= n:
        q = n//i
        j = n//q
        yield i, j, q
        i = j+1


@cache
def primitive_box(d, n):
    """Count nonzero visible points in [-n,n]^d by removing gcd >= 2."""
    if not n:
        return 0
    return ((2*n+1)**d - 1
            - sum((j-i+1)*primitive_box(d, q) for i, j, q in intervals(n, 2)))


def cube_blocks(p, d):
    """For a primitive direction of sup norm j, both coefficients
    must have absolute value <= t=floor(p/(2j)).
    """
    return [(t, primitive_box(d, j)-primitive_box(d, i-1))
            for i, j, t in intervals(p//2, 1)]


def floors(n, m, a, b):
    """Euclidean summation of floor((a*i+b)/m) for 0 <= i < n."""
    s = 0
    while True:
        u, a = divmod(a, m)
        v, b = divmod(b, m)
        s += u*n*(n-1)//2 + v*n
        n, b = divmod(a*n+b, m)
        if not n:
            return s
        m, a = a, m


def cube_hits(blocks, p, a):
    # Each difference counts 1 <= b <= t with |a*b|_p <= t.
    return sum(c*(floors(t, p, a, a+t)-floors(t, p, a, a-t-1))
               for t, c in blocks)


def samples(p):
    """Exact all-multiplier means and fixed-seed sample medians."""
    check(all(p % i for i in range(2, isqrt(p)+1)), p)
    selected = Random(p).sample(range(1, p), min(101, p-1))
    b2, b3 = (cube_blocks(p, d) for d in (2, 3))
    # Independently computed from the count of visible cube-shell
    # points at height j, respectively 8*phi(j) and 24*J_2(j)+2*[j=1],
    # each weighted by 2*floor(p/(2*j))^2. J_2 is Jordan's totient.
    expected = {
        101: (107600, 3566944),
        1009: (16424448, 3571600896),
        10007: (2171751872, 3480012749092),
        100003: (272896096784, 3474048827973300),
        1000003: (32887516157072, 3473760398603648820),
    }
    totals = tuple(sum(2*t*t*c for t, c in blocks) for blocks in (b2, b3))
    check(totals == expected[p], p, totals)
    means = [c/((p-1)*(p**d-1)) for d, c in enumerate(totals, 2)]
    med2 = median(cube_hits(b2, p, a) for a in selected)/(p*p-1)
    med3 = median(cube_hits(b3, p, a) for a in selected)/(p**3-1)
    print(f"{p:9d} {p*means[0]/log(p):10.6f} {p*med2/log(p):10.6f}"
          f" {p*means[1]:10.6f} {p**1.5*med3:10.6f}")


def main():
    G2 = ((11, 3), (3, 13))
    G3 = ((101, 30, 34), (30, 113, 19), (34, 19, 127))
    cases = [(G, p) for G in (cube(2), G2)
             for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)]
    cases += [(G, p) for G in (cube(3), G3) for p in (3, 5, 7, 11, 13)]
    cases += [(cube(4), p) for p in (3, 5, 7)]
    checks = sum(p-1 for _, p in cases)
    total = sum(verify(G, p) for G, p in cases)
    print("fixed shapes: shape-prime cases, multipliers, parallel hits")
    check((len(cases), checks, total) == (37, 528, 128152), checks, total)
    print(len(cases), checks, total)
    print("cube: scaled means over all multipliers and fixed-seed sample medians")
    print("        p   p*A2/log  p*med2/log  p*A3       p^1.5*med3")
    for p in (101, 1009, 10007, 100003, 1000003):
        samples(p)


if __name__ == "__main__":
    main()
