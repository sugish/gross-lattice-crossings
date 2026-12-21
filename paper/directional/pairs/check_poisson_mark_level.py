"""Finite checks for Sections 2 and 3 of poisson-mark-level.md.

Run with Python 3 and no external packages:
    python -B -O check_poisson_mark_level.py

Take 1 <= s <= 16, squarefree 1 <= kappa <= 18 and k = kappa*s*s
with at least two distinct prime factors. Test content 1 for every k
and content 4 for odd k. The local calculations are independent of p.

At the proposed level Q, test I + Q*X for X in {-1,0,1}^4 at the
primes dividing Q, with identity at the other primes. Separately,
for each prime ell dividing Q test a witness at level Q/ell, changing
only the ell-component. This checks local obstructions, not the
general proof about real shapes or the analytic estimate.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def prime_powers(n):
    """Return pairs (prime, full prime power) for this small positive n."""
    p = 2
    while p <= n:
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        if power > 1:
            yield p, power
        p += 1


def det(A):
    a, b, c, d = A
    return a*d - b*c


def mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h


def conjugate(C, u):
    """Evaluate C^(-1) u C by exact rational arithmetic."""
    a, b, c, d = C
    return tuple(Fraction(x, det(C)) for x in mul((d, -b, -c, a), mul(u, C)))


def apply(A, v):
    a, b, c, d = A
    x, y = v
    return a*x + b*y, c*x + d*y


def sufficient(C, v, N, L, Q, case):
    total = 0
    for a, b, c, d in product((-Q, 0, Q), repeat=4):
        u = (1+a, b, c, 1+d)
        h = conjugate(C, u)
        require(gcd(det(u), Q) == 1, "local unit", case, u)
        require(all(x.denominator == 1 for x in h), "integrality", case, u, h)
        require(det(h) == det(u) and (det(h)-1) % L == 0, "determinant", case, u, h)
        require(all((x-y) % N == 0 for x, y in zip(apply(h, v), v)),
                "mark", case, u, h)
        total += 1
    return total


@lru_cache(maxsize=None)
def local_marks(Lp, Np, z):
    """Second coordinates for B = diag(-1,1), h*v = v, det(h) = z.

    Enumerate roots modulo the local square modulus, then reduce
    modulo the order. The second coordinate of B*v is one.
    """
    return {b % Np for b in range(Lp) if (z*b*b - 1) % Lp == 0}


def lower_level(C, v, N, L, Q, case, ell, power):
    """Witness for the omitted factor ell at the maximal sublevel Q/ell."""
    if L % ell:
        # Content 4, missing the factor two. The mark has odd order.
        require(ell == power == 2 and Q == 2*L, "unexpected prime", case, ell)
        h = conjugate(C, (1, 1, 0, 1))
        require(det(h) == 1 and h[1].denominator % 2 == 0,
                "missing dyadic obstruction", case, h)
        return "lattice"

    # Here power is the full ell-part of L as well as of Q.
    z = 1 + power // ell
    require(gcd(z, ell) == 1 and (z-1) % (power//ell) == 0 and (z-1) % power,
            "wrong local level", case, ell, z)
    h = conjugate(C, (1, 0, 0, z))
    require(all(x.denominator % ell for x in h) and det(h) == z and apply(h, v) == v,
            "local action", case, ell, h)
    Np = gcd(N, power)
    old = local_marks(power, Np, 1)
    new = local_marks(power, Np, z)
    require(old and old.isdisjoint(new), "missing local obstruction", case, ell, old, new)
    return "orbit" if new else "square"


def main():
    upper = Counter()
    lower = Counter()
    for s in range(1, 17):
        for kappa in range(1, 19):
            if any(p != power for p, power in prime_powers(kappa)):
                continue
            k = kappa*s*s
            if len(list(prime_powers(k))) < 2:
                continue
            rows = [(1, (0, -2*s, 1, 0), (0, 1), 2*k, 4*k, 4*k)]
            if k % 2:
                rows.append((4, (0, -s, 2, 1), (Fraction(-1, 2), 1), k, k, 2*k))
            for g, C, v, N, L, Q in rows:
                case = (g, k, s)
                upper[g] += sufficient(C, v, N, L, Q, case)
                for ell, power in prime_powers(Q):
                    lower[lower_level(C, v, N, L, Q, case, ell, power)] += 1

    require(upper == {1: 13284, 4: 3645}, "incomplete grid", upper)
    require(lower == {"square": 206, "orbit": 327, "lattice": 45},
            "unexpected obstruction counts", lower)
    print(f"Sufficiency at Q: g=1 {upper[1]}, g=4 {upper[4]}, total {sum(upper.values())}")
    print(f"Witnesses at Q/ell: square test {lower['square']}, "
          f"changed orbit {lower['orbit']}, changed lattice {lower['lattice']}")

    # Separate test: the smaller bound is specific to the marking.
    # For g=1, k=12, s=2, u lies even in the principal group at 8k.
    h = conjugate((0, -4, 1, 0), (1, 96, 0, 1))
    require(h == (1, 0, -24, 1) and h[2] % 48 != 0, "general test", h)
    print("General level-48 test: h = I - 24 E21 is not scalar modulo 48")


if __name__ == "__main__":
    main()
