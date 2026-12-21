"""Finite checks of marked-atoms.md for a Haar-distributed marked plane.

Run with Python 3.10+ and no arguments, or use --cdf N a b for a rational
threshold b. Example: --cdf 20 9 49/9. Only the elementary area functions
and the summation of their values use floating point. This is a numerical
cross-check, not a proof of equidistribution or an interval certificate.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import asin, atan, atan2, fsum, gcd, pi, sqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def bound(u, v, a=1, b=1):
    """Return A,B,C for a Q(u) <= b Q(v) as A(x^2+y^2)+Bx+C <= 0."""
    i, j = u
    m, n = v
    return a*j*j-b*n*n, 2*(b*m*n-a*i*j), a*i*i-b*m*m


@cache
def lifts(N, q):
    """At most four candidates and their minimizing conditions, Section 5."""
    def coords(t):
        return (t, t-N) if t else (0,)
    vectors = list(product(*(coords(t) for t in q)))
    return [(u, tuple(bound(u, v) for v in vectors if v != u)) for u in vectors]


def arc_integral(line, left, right):
    """Integral of 1/sqrt(bx+c-x^2). Use the half-angle identity.

    Subtraction of two nearly equal arcsines is ill-conditioned in the cusp.
    The ratio (right-left)/(height(left)+height(right)) is tan(delta/2),
    where delta is the angle swept by the arc.
    """
    b, c = line
    def height(x):
        return sqrt(b*x+c-x*x)
    return 2*atan(float(right-left)/(height(left)+height(right)))


def area(bounds):
    """Intersect comparisons with the standard modular region.

    Use w=x^2+y^2. The lower bound w >= 1 keeps y^2 >= 3/4, so it
    suffices to split [-1/2,1/2] at intersections of rational lines.
    """
    left, right = F(-1, 2), F(1, 2)
    lower, upper = [(0, 1)], []
    for A, B, C in bounds:
        if A:
            (upper if A > 0 else lower).append((F(-B, A), F(-C, A)))
        elif B > 0:
            right = min(right, F(-C, B))
        elif B < 0:
            left = max(left, F(-C, B))
        elif C > 0:
            return 0.
        # An identically zero comparison includes this entire region.
    if left >= right:
        return 0.
    cuts = {left, right}
    for (b, c), (d, e) in combinations(lower+upper, 2):
        if b != d:
            x = F(e-c, b-d)
            if left < x < right:
                cuts.add(x)
    cuts = sorted(cuts)
    terms = []
    for x, z in zip(cuts, cuts[1:]):
        mid = (x+z)/2
        def height(line):
            return line[0]*mid + line[1]
        low = max(lower, key=height)
        if upper:
            high = min(upper, key=height)
            if height(low) >= height(high):
                continue
            terms.append(-arc_integral(high, x, z))
        terms.append(arc_integral(low, x, z))
    return fsum(terms)


def cells(N, a):
    """Normalized area and inequalities for every positive-area pair of lifts."""
    check(N >= 3 and gcd(a, N) == 1, "invalid mark parameters", N, a)
    marks = [(x, y) for x, y in product(range(N), repeat=2)
             if gcd(x, y, N) == 1 and (x, y) < (-x % N, -y % N)]
    V = len(marks)*pi/3
    for q in marks:
        aq = tuple(a*t % N for t in q)
        for (u, bu), (v, bv) in product(lifts(N, q), lifts(N, aq)):
            tests = bu+bv
            mass = area(tests)/V
            if mass > 0:
                yield u, v, tests, mass, V


def cdf(data, b):
    """Probability of R <= b, retaining exact hits including the atoms."""
    if b < 1:
        return 0.
    return fsum(area(tests+(bound(u, v, 1, b), bound(v, u, 1, b)))/V
                for u, v, tests, _, V in data)


@cache
def farey(r):
    """Independent evaluation of A(r) by the ordered Farey-denominator sum."""
    T = 1/(2*r)
    return fsum(pi + 2*asin(sqrt((T-b)*(T-d)/(b*d)))
                for b in range(1, int(T)+1) for d in range(1, int(T)+1)
                if b < T and d < T and b+d >= T and gcd(b, d) == 1)


def atom_check(N, a, data):
    # First use level-one cells with parallel lifts. No Farey information enters.
    actual = defaultdict(float)
    for (x, y), (u, v), _, mass, _ in data:
        if x*v == y*u:
            i, j = sorted((x*x+y*y, u*u+v*v))
            actual[F(j, i)] += mass
    # Now use the single-region formula (3) for all unit content classes.
    theory = defaultdict(float)
    V = data[0][-1]
    for k in range(1, (N+1)//2):
        if gcd(k, N) == 1:
            l = min(a*k % N, -a*k % N)
            i, j = sorted((k, l))
            theory[F(j, i)**2] += farey(F(j, N))/V
    check(actual.keys() == theory.keys(), "support", N, a, actual, theory)
    err = max(abs(actual[t]-theory[t]) for t in theory)
    return max(err, abs(fsum(row[3] for row in data)-1))


def below_25(data, eps):
    """Clip independent cells only, avoiding subtraction of mass at 25.

    Here N=12,a=5. The parallel cells all have R=25. In independent
    cells R=25 and R=25-eps each have measure zero. The two possible
    directions are disjoint for 0 < eps < 24.
    """
    check(0 < eps < 24, "width", eps)
    return fsum(area(tests+(bound(i, j, 25-eps, 1),))/V
                for (x, y), (u, v), tests, _, V in data if x*v != y*u
                for i, j in (((x, y), (u, v)), ((u, v), (x, y))))


def strip_25(eps):
    """Integrate the inverted chart in edge25.md, apart from cell clipping."""
    check(0 < eps <= F(1, 8), "strip width", eps)
    a, b, switch = F(6, 5), F(18, 5), F(144)/(120-2*eps)

    def arc(t, slope, intercept):
        # Antiderivative for (F(t)/eps - t^2)^(-1/2).
        h2 = eps*(slope*t-intercept-eps*t*t)
        return atan2(2*sqrt(h2), slope-2*eps*t)

    return fsum((asin(switch-1), -asin(a-1),
                 arc(b, 120, 144), -arc(switch, 120, 144),
                 arc(6, 240, 576), -arc(b, 240, 576)))/(4*pi)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cdf", nargs=3, metavar=("N", "a", "b"))
    args = parser.parse_args()
    if args.cdf:
        N, a, b = args.cdf
        print(cdf(cells(int(N), int(a)), F(b)))
        return

    errors = [atom_check(N, a, list(cells(N, a)))
              for N in range(3, 23) for a in range(1, (N+1)//2) if gcd(a, N) == 1]
    print("N=3..22, unit multipliers up to sign, cases:", len(errors))
    print("max absolute error (atoms and total area):", max(errors))
    check(len(errors) == 74 and max(errors) < 1.e-11, "areas", max(errors))

    data = list(cells(12, 5))
    rho = asin(sqrt(3/5))/(2*pi)
    check(abs(cdf(data, 25)-1) < 1.e-12 and abs(cdf(data, 1)) < 1.e-12, "endpoints")
    C = (sqrt(2)+sqrt(6))/(40*pi)
    D = sqrt(6)/(2400*pi)
    widths = [F(1, n) for n in range(8, 36)]
    discrepancy = max(abs(below_25(data, e)-strip_25(e)) for e in widths)
    print("inverted strip vs clipped cells, 28 widths:", discrepancy)
    check(discrepancy < 1.e-12, "strip", discrepancy)
    print("epsilon, Pr(25-epsilon < R < 25)/sqrt(epsilon), predicted limit")
    for j in (2, 4, 6, 8, 10, 12, 14):
        eps = F(1, 10**j)
        tail = below_25(data, eps)
        check(abs(cdf(data, 25-eps)+tail+rho-1) < 1.e-12, "partition", eps)
        print(f"{float(eps):.0e} {tail/sqrt(eps):.12f} {C:.12f}")
        check(abs(tail-strip_25(eps)) < 1.e-12, "strip", eps)
        check(abs(tail-C*sqrt(eps)-D*eps) < 0.0006*eps**1.5+2.e-15,
              "two-term expansion", eps)
        check(abs(tail/sqrt(eps)-C) < 0.001*sqrt(eps)+1.e-8, "edge", eps)


if __name__ == "__main__":
    main()
