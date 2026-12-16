"""Rational bounds for the covariance of the slope and the critical shift."""

import sys
from fractions import Fraction as Q
from pathlib import Path
from math import prod

from check_edge_shift import jacobi

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "spectrum"))
from check_law import UNITS, weight, short_events, long_events


def blocks(limit):
    """Retain the actual disjoint assignments from the spectrum calculation."""
    events = list(short_events()) + list(long_events(limit))
    rest = {a: [frozenset()] for a in UNITS}
    for time, a, signs, _ in sorted(events, key=lambda r: (r[0], len(r[2]))):
        if time > limit:
            break
        kept = []
        for cube in rest[a]:
            if any(-q in cube for q in signs):
                kept.append(cube)
                continue
            for q in sorted(signs-cube, key=abs):
                kept.append(cube | {-q})
                cube = cube | {q}
            yield a, cube, (time+1)/(6*time)
        rest[a] = kept
    for a, cells in rest.items():
        for cube in cells:
            yield a, cube, None


def terms(N):
    f = [[] for _ in range(N+1)]
    for q in range(2, N+1):
        if not f[q]:
            for k in range(q, N+1, q):
                f[k].append(q)
    for k in range(2, N+1):
        if len(f[k]) < 2:
            continue
        g = prod(1-Q(1, q*q) for q in f[k] if q > 2)
        yield k, Q(2**len(f[k])-2, k**4)*g


def main():
    limit = 10
    N = 625
    cells = list(blocks(limit))
    if sum(weight(C) for a, C, score in cells) != 1:
        raise ArithmeticError("mass")
    s0, s1 = Q(1, 6), Q(limit+1, 6*limit)
    lo = sum(weight(C)*(z or s0) for a,C,z in cells)
    hi = sum(weight(C)*(z or s1) for a,C,z in cells)
    # Cov(Z,S)/(9*pi/8). First average over each fixed component k.
    low, high = Q(0), Q(0)
    for k, scale in terms(N):
        for a, C, z in cells:
            c = {3: Q(8,3), 7: Q(4)}.get(k*a % 8, Q(2))
            w = weight(C)*c*scale*(1+Q(jacobi(-k*a, 3), 3))
            for q in C:
                w *= 1+Q(jacobi(6*k,abs(q)),q)
            low += w*((z or s0)-hi)
            high += w*((z or s1)-lo)
    # Bound the omitted covariance by the range of Z times the omitted mean.
    error = Q(1, 5)*Q(16,3)*Q(2,5)/25**5
    low, high = low-error, high+error
    print(len(cells), "disjoint cells")
    print("10^9 * 8 Cov(Z,S)/(9 pi) lies between",
          low*10**9//1, "and", -((-high*10**9)//1))
    if not 0 < low <= high:
        raise ArithmeticError("inconclusive")


if __name__ == "__main__":
    main()
