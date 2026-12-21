"""Exhaustive nonempty strip fibers, including both endpoints for L=8.

Run python -B -O paper/directional/pairs/check_frobenius_strips.py.
All tests use integers. The zero residue and all repeated hits are counted.
A tuple absent from the dictionary has N_L = 0, so its upper bounds hold
automatically. The only extra layer 1 in the L=8 tests checks summation.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod

from check_frobenius_tail import check, last_missing


def gap3(a, b, q):
    """Exact positive-coefficient gap when a or b is a unit modulo q.

    The moves (X,-Y), (-x,y) and their sum have residue zero. Subtract
    any available move in the nonnegative quadrant. These reductions
    strictly decrease (cost, second coordinate) in lexicographic order.
    Survivors form an X by y rectangle with its top right x by Y corner
    removed. The determinant check gives exactly q survivors. Every
    residue is reachable because a is a unit, so these are the minima.
    The largest minimum minus q plus a+b+q gives the positive gap.
    """
    if gcd(a, q) != 1:
        a, b = b, a
    X, Y, x, y = q, 0, b*pow(a, -1, q) % q, 1
    while a*x > b*y:
        c = (X+x-1)//x
        X, Y, x, y = x, y, c*x-X, c*y-Y
    check(0 <= x < X and 0 <= Y < y and X*y-x*Y == q,
          "rectangle", a, b, q)
    check((a*X-b*Y) % q == (b*y-a*x) % q == 0 and a*X > b*Y and b*y >= a*x,
          "moves", a, b, q)
    return a*X+b*y-min(a*x, b*Y)


def strips(n, q, L):
    check(1 <= L and L**3 <= q, "scale", q, L)
    ds = [d for d in range(1, q+1) if q % d == 0]
    hits = defaultdict(list)
    lost = total = 0
    for t in range(q):
        row = [a for a in range(1, q+1) if 1 <= t*a % q <= L]
        for d in ds:
            g = gcd(t*d, q)
            count = sum(a % d == 0 for a in row)
            check(d*count == g*(L//g) <= len(row), "strip", t, d, q, L)
        if gcd(t, q) > L:
            check(not row, "empty row", t, q, L)
            lost += 1
            continue
        count = 0
        for a in product(row, repeat=n):
            if gcd(*a, q) == 1:
                hits[a].append((t, tuple(t*x % q for x in a)))
                count += 1
        check(2*len(row) >= L and 4*count >= len(row)**n, "primitive", n, q, t)
        total += count
    check(lost*L <= len(ds)*q, "discarded", q, L)
    if q <= L**4:
        check(2*lost <= q and 2**(n+3)*total >= q*L**n, "lower", n, q, L)

    fibers = Counter()
    gaps = {}
    for a, points in hits.items():
        star = tuple(max(x, q-x) for x in a)
        fibers[star] += 1
        check(gcd(*star, q) == 1 and prod(star) <= q**n, "fold", a, q)
        key = tuple(sorted(star))
        if key not in gaps:
            if n == 2 and any(gcd(x, q) == 1 for x in key):
                f = gap3(*key, q)
                if q <= 36:
                    check(f == last_missing(key, q), "gap", key, q)
            else:
                f = last_missing(key, q)
            gaps[key] = f
        f = gaps[key]
        i = max(range(n), key=points[0][1].__getitem__)
        ordered = [(0, (0,)*n)] + sorted(points, key=lambda pair: pair[1][i])
        for j, (t, w) in enumerate(ordered):
            for s, v in ordered[:j]:
                h = w[i]-v[i]
                check(h > 0 and max(abs(x-y) for x, y in zip(w, v)) == h,
                      "projection", a, q, t, s)
                check(all(((x-y if u == r else y-x) - (t-s)*r) % q == 0
                          for x, y, u, r in zip(w, v, a, star)), "signs", a, q)
                check(6*f*h >= q*q, "spacing", a, q, s, t)
        m = len(points)
        check(m*q*q <= 6*f*L, "multiplicity", a, q, L)
        if L == 8:
            m += 8**n * sum(max(w) == 1 for _, w in points)
        check(m*q**(2*n) <= 2*(6*f*L)**n, "weighted", a, q, L)
    check(max(fibers.values()) <= 2**n, "fiber size", q)
    return len(hits), total, max(map(len, hits.values()))


if __name__ == "__main__":
    small = [strips(n, q, L) for n, end in [(2, 36), (3, 24), (4, 12)]
             for q in range(2, end+1) for L in (1, 2, 3) if L**3 <= q]
    print("Small tests, hits:", len(small), sum(t for _, t, _ in small))
    print("q, L, distinct samples, hits, maximum multiplicity")
    for q in (8**3, 8**4):
        print(q, 8, *strips(2, q, 8))
