"""Exact arithmetic checks for poisson-planes.md, independent of the limit law.

Run python -B -O paper/directional/pairs/check_poisson_planes.py.
Only the Python 3.10+ standard library is needed.
"""

from collections import Counter
from itertools import product
from math import gcd, isqrt


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def form(J, x, y):
    d, u, e = J
    return d*x*x + 2*u*x*y + e*y*y


def shell(x, y, k, p, J, limit):
    """Enumerate all primitive lifts of norm <= limit, including both signs."""
    d, u, e = J
    n = 2*k
    # J[v] >= (d/2)|v|^2 by reduction.  The shift in either coordinate
    # is at most |z| when 0 <= x,y < 2k.
    height = isqrt(limit*k//p)
    bound = height + isqrt(2*limit//d)
    coords = range(-bound, bound + 1)
    result = Counter()
    for i, j, z in product(coords, coords, range(-height, height + 1)):
        if gcd(i, j, z) != 1:
            continue
        num = form(J, n*i-z*x, n*j-z*y) + 4*k*p*z*z
        h, rem = divmod(num, n*n)
        check(rem == 0, i, j, z, num)
        if h <= limit:
            result[h] += 1
    return result


def example():
    k, p, J = 30, 162007, (3704, 288, 5271)
    expected = [(41, 3, 56, 110760, 5431), (1, 3, 16, 1410360, 5792),
                (49, 27, 4, 2846760, 6191), (29, 27, 44, 3800760, 6456)]
    result = {}
    for a in range(1, 60, 4):
        if (a*a-1) % 120:
            continue
        x, y = 3*a % 60, 16*a % 60
        result[a] = shell(x, y, k, p, J, 6456)
    rows = []
    for a, r in result.items():
        hits = {min(h for h in r if r[h] > s[h]) for b, s in result.items() if b != a}
        check(len(hits) == 1, a, hits)
        h = hits.pop()
        rows.append((a, 3*a % 60, 16*a % 60, 3600*h-4*k*p, h))
    check(sorted(rows, key=lambda r: r[-1]) == expected, rows)
    print("k=30, p=162007: direct primitive counts give 5431 5792 6191 6456")


def divisors(n, primes):
    out = [1]
    for q in primes:
        if q*q > n:
            break
        if n % q:
            continue
        old = out[:]
        power = 1
        while n % q == 0:
            n //= q
            power *= q
            out.extend(a*power for a in old)
    if n > 1:
        out += [a*n for a in out]
    return out


def reduced_forms(delta):
    """Enumerate reduced primitive forms [A,B,C] up to improper equivalence."""
    bound = isqrt(abs(delta)//3)
    # AC=(B^2-delta)/4 <= |delta|/3. An odd prime factor of AC
    # makes delta a square modulo that prime, possibly zero.
    primes = [q for q in range(2, bound + 1) if prime(q)
              and (q == 2 or pow(delta, (q-1)//2, q) in (0, 1))]
    for B in range(delta % 2, bound + 1, 2):
        n = (B*B-delta)//4
        for A in divisors(n, primes):
            if B <= A and A*A <= n:
                C = n//A
                if gcd(A, B, C) == 1:
                    weight = 1 if A == C or B in (0, A) else 2
                    yield A, B, C, weight


def layer(k, p, g):
    """Check the entire row by solving the three congruences independently."""
    m = sum(prime(q) and k % q == 0 for q in range(2, k+1))
    M = 2**(m-1)
    n = 2*k
    N, L = n//isqrt(g), 4*k//g
    delta = -16*k*p//(g*g)
    roots = [a for a in range(N) if (a*a-1) % L == 0]
    check(len(roots) == 2*M, k, p, g)
    squares = [[] for _ in range(4*k)]
    for a in range(n):
        squares[-a*a % (4*k)].append(a)
    total = allowed = retained = delays = 0
    for A, B, C, weight in reduced_forms(delta):
        total += weight
        J = d, u, e = g*A, g*B//2, g*C
        check(d*e-u*u == 4*k*p and gcd(d, 2*u, e) == g, k, p, J)
        labels = {(x, y) for x in squares[e % (4*k)] for y in squares[d % (4*k)]
                  if (x*y-u) % n == 0}
        if not labels:
            continue
        allowed += weight
        x, y = min(labels)
        check(gcd(x, y, n) == isqrt(g) and len(labels) == 2*M, k, p, J)
        check(labels == {(x*a % n, y*a % n) for a in roots}, k, p, J)
        if k*e >= p:
            continue
        check(weight == 2, k, p, J)
        retained += 1
        values = set()
        for x, y in labels:
            if (x, y) > (-x % n, -y % n):
                continue
            # Four lifts suffice by the bound in Section 5.
            t = min(form(J, i, j) for i, j in product((x, x-n), (y, y-n)))
            h, rem = divmod(t+4*k*p, n*n)
            check(rem == 0 and p < k*h and h < p, k, p, J, h)
            values.add(h)
            delays += 1
        check(len(values) == M, k, p, J)
    check(total == allowed*M*(4 if g == 1 else 2), k, p, g, total, allowed)
    return total, allowed, retained, delays


def main():
    example()
    cases = [(6, 1297), (12, 10369), (15, 20261), (15, 20297), (18, 35023),
             (20, 48017), (21, 55631), (21, 55579), (30, 162007),
             (45, 546863), (45, 546859), (60, 1296007),
             (105, 6945779), (105, 6945959)]
    totals = [0]*4
    for k, p in cases:
        check(prime(p) and k % p, k, p)
        a = layer(k, p, 1)
        b = (0,)*4
        if k*p % 4 == 3:
            b = layer(k, p, 4)
            check(a[1] == (3 if k*p % 8 == 3 else 1)*b[1], k, p, a, b)
        totals = [t+x+y for t, x, y in zip(totals, a, b)]
    check(totals == [147132, 12901, 1003, 3452], totals)
    print("proper classes, completable proper classes, retained planes, delays:", *totals)


if __name__ == "__main__":
    main()
