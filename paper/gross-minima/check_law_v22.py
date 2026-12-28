"""Exact finite checks of law-v22.md (1) and the expansion in (2).

Residue rings use only primes dividing the modulus. Integer boxes use
all prime factors. Neither check tests an asymptotic error constant.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, prod


@lru_cache(None)
def rho(n):
    # Direct enumeration, independent of the Euler factors.
    return F(sum(gcd(x, n) == 1 for x in range(n)), n)


def check_ring(primes):
    q = prod(primes)
    counts = Counter()
    singular = 0
    for a, b, u in product(range(q), repeat=3):
        g = gcd(a*b - u*u, q)
        singular += (g == q)
        if gcd(a, b, u, q) == 1:
            counts[g] += 1
    assert singular == q*q
    mass = {g: n*rho(g) for g, n in counts.items()}
    total = sum(mass.values())
    f = {p: F(p**3, p**3 + p**2 - 1) for p in primes}
    assert total / q**3 == prod(1-F(1, p**2)-F(1, p**3)+F(1, p**4) for p in primes)
    assert len(mass) == 2**len(primes)
    y = {}
    for g, w in mass.items():
        # Every fixed source divisibility pattern, then its partner mass.
        assert w / total == prod(f[p] if g % p else 1-f[p] for p in primes)
        y[g] = sum(v for h, v in mass.items() if gcd(g, h) == 1) / total
        assert y[g] == prod(f[p] for p in primes if g % p == 0)
    for k in range(6):
        assert sum(mass[g]*y[g]**k for g in mass) / total == prod(
            t + (1-t)*t**k for t in f.values())
    return len(mass)


@lru_cache(None)
def mobius(n):
    """List all squarefree divisors with their signs."""
    terms = [(1, 1)]
    for p in range(2, n+1):
        if n % p == 0:
            terms += [(p*d, -mu) for d, mu in terms]
            while n % p == 0:
                n //= p
            if n == 1:
                break
    return terms


def check_box(box, D):
    direct = F(0)
    terms = Counter()
    for a, b, u in product(*box):
        E = a*b - u*u
        assert E > 0 and E % 2
        if gcd(a, b, u) == gcd(E, D) == 1:
            direct += rho(E)
        # No primitivity or coprimality filter here. Expand all three
        # indices with disjoint supports before collecting coefficients.
        for r, mr in mobius(gcd(E, D)):
            for d, md in mobius(E):
                if gcd(d, D) != 1:
                    continue
                for c, mc in mobius(gcd(a, b, u)):
                    if gcd(c, d*D) == 1:
                        terms[r, d, c] += mr*md*mc
    # Evaluate the common-coordinate factor by inclusion-exclusion,
    # independently of the direct totative count rho(E).
    expanded = sum(F(n, d)*sum(F(mu, t) for t, mu in mobius(c))
                   for (r, d, c), n in terms.items())
    assert direct == expanded, (D, direct, expanded)
    return any(min(key) > 1 for key in terms)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    for p in (3, 5, 7):
        check_ring([p])
    print("Local densities OK for 3, 5, 7")
    patterns = check_ring([3, 5, 7])
    print(f"Mod 105 OK for {patterns} patterns, coprime masses and moments 0..5")
    boxes = [(range(12, 38, 2), range(12, 38, 2), range(-11, 12, 2)),
             (range(34, 48, 2), range(26, 38, 2), range(3, 22, 2))]
    moduli = (1, 3, 5, 9, 15, 105, 385)
    checks = [check_box(box, D) for box in boxes for D in moduli]
    assert any(checks)
    print(f"Primitive totient sums OK for {len(checks)} box/modulus pairs, including r,d,c > 1")
