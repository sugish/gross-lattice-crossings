"""Exact checks for the moving and supercritical Frobenius notes.

Python 3.10+, standard library. From the repository root run
python -B -O paper/directional/pairs/check_frobenius_directions.py

Use all primitive integer directions b in [-2,2]^n, with both signs.
Compare the first positive multiple in each scalar orbit against (15)
and the reduced-residue version of (14), with s=2n. This tests finite
identities, not the passage to integrals or the asymptotic errors.
"""

from collections import Counter
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import combinations, product
from math import gcd, prod


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def units(m):
    return [u for u in range(m) if gcd(u, m) == 1]


def transverse(k, b, c):
    return gcd(k, *(b[i]*c[j] - b[j]*c[i]
                    for i, j in combinations(range(len(b)), 2))) == 1


def last_gap(a, q):
    # Least cost in each residue, before shifting all coefficients by 1.
    dist = {0: 0}
    heap = [(0, 0)]
    while heap:
        cost, r = heappop(heap)
        if cost == dist[r]:
            for x in a:
                j = (r+x) % q
                if j not in dist or cost+x < dist[j]:
                    dist[j] = cost+x
                    heappush(heap, (cost+x, j))
    check(len(dist) == q, "residues", a, q)
    return max(dist.values()) + sum(a)


def verify(n, q):
    divisors = [k for k in range(1, q+1) if not q % k]
    primes = [k for k in divisors[1:] if all(k % i for i in range(2, k))]
    sample = {}
    for a in product(range(1, q+1), repeat=n):
        if gcd(q, *a) == 1:
            orbit = {tuple(t*x % q for x in a) for t in range(q)}
            sample[a] = (orbit, last_gap(a, q))

    # Width bound in (8), measured at every first multiple kb.
    directions = 0
    for b in product(range(-2, 3), repeat=n):
        if gcd(*b) != 1:
            continue
        directions += 1
        direct = {}
        for a, (orbit, f) in sample.items():
            k = next(i for i in range(1, q+1)
                     if tuple(i*x % q for x in b) in orbit)
            z = [Q(0)] + [Q(k*x, y) for x, y in zip(b, a)]
            width = max(z) - min(z)  # W_A(kb)/q
            check(f*width >= q, "width", a, q, b, k)
            direct[a] = (k, 1/(prod(a)*width**n))  # T_A(kb)^n

        # In (15), enumerate lifts instead of searching a scalar orbit.
        seen = set()
        angular = Q(0)
        for k in divisors:
            m = q//k
            moment = Q(0)
            for c in product(range(k), repeat=n):
                if not transverse(k, b, c):
                    continue
                size = prod(k*abs(x) if x else (y or k) for x, y in zip(b, c))
                for u in units(m):
                    a = tuple((u*x + m*y) % q or q for x, y in zip(b, c))
                    check(a in direct and a not in seen, "bijection", a, q, b, k)
                    seen.add(a)
                    v, power = direct[a]
                    check(k == v and power*size <= 1, "multiplier or (16)", a, b, k)
                    moment += power**2
            kappa = prod(Q(p, p-1) for p in primes if k % p == 0 and m % p)
            angular += kappa*moment/(2*k*len(units(m)))
        check(len(seen) == len(sample), "missing lift", n, q, b)
        left = sum(power**2 for _, power in direct.values()) / (2*len(units(q)))
        check(left == angular, "reduced-residue moment", n, q, b)
    return directions*len(sample)


def row_lifts(q):
    # The congruence in (9) permits exactly gcd(s,k) lifts of each row.
    checked = 0
    for k in range(1, q+1):
        if q % k:
            continue
        m = q//k
        for u, s, b in product(units(m), range(q), range(-2, 3)):
            d = gcd(s, k)
            counts = Counter(s*(u*b + m*c) % q for c in range(k))
            for x in range(q):
                expected = d if (x-s*u*b) % (m*d) == 0 else 0
                check(counts[x] == expected, "row", q, k, u, s, b, x)
                checked += 1
    return checked


if __name__ == "__main__":
    for n, end in ((2, 12), (3, 6), (4, 3)):
        total = sum(verify(n, q) for q in range(2, end+1))
        print(f"n={n}, q=2..{end}, signed sample-direction pairs={total}")
    print("row congruences, q=2..24:", sum(row_lifts(q) for q in range(2, 25)))
