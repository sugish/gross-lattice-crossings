"""Exact small-modulus and same-trace checks for circle-v20.md."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, lcm


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d != n)


def ramanujan(q, n):
    return sum(d * mu(q // d) for d in divisors(gcd(q, n)))


def g(p, r):
    if r <= 0:
        return Fraction(1)
    if r == 1:
        return Fraction(1, p**3)
    term = (1 - g(p, 1)) / p**(3*r//2) if r % 2 == 0 else 0
    return term + g(p, r - 3) / p**6


def predicted(q):
    if q == 1:
        return Fraction(1)
    p = divisors(q)[1]
    r = 0
    while q % p == 0:
        q //= p
        r += 1
    return predicted(q) * (g(2, r - 2) / 8 if p == 2 else g(p, r))


def local(q):
    counts = Counter()
    for a, b, l, u, x, y in product(range(q), repeat=6):
        e = 4*(a*b + b*l + l*a) - u*u - x*x - y*y
        f = 4*a*b*l + u*x*y - a*y*y - b*x*x - l*u*u
        counts[(a+b+l) % q, e % q, f % q] += 1
    # Test every Fourier mode at once by inverting the predicted sums.
    freq = Counter()
    for (_, _, f), n in counts.items():
        freq[f] += n
    for n in range(q):
        rhs = sum(predicted(d) * ramanujan(d, n) for d in divisors(q))
        assert freq[n] == q**5 * rhs, (q, n, freq[n], rhs)
    # Expand primitivity by Moebius inversion and gcd(4i,j,q) by
    # sum_{h|gcd} phi(h). The two character sums impose e, f congruences.
    tot = 0
    for k, h in product(divisors(q), repeat=2):
        a = q // lcm(k, h // gcd(h, 4))
        b = q // lcm(k, h)
        reduced = Counter()
        for (s, e, f), n in counts.items():
            reduced[s, e % a, f % b] += n
        phi = sum(gcd(t, h) == 1 for t in range(h))
        tot += mu(k) * phi * a * b * sum(n*n for n in reduced.values())
    return Fraction(tot, q**12)


# Six actual matrix entries in order 11,22,33,12,13,23.
def det(z):
    a, b, c, u, x, y = z
    return a*b*c + 2*u*x*y - a*y*y - b*x*x - c*u*u


def adj(z):
    a, b, c, u, x, y = z
    return b*c-y*y, a*c-x*x, a*b-u*u, x*y-u*c, u*y-b*x, u*x-a*y


def traceprod(y, z):
    return sum(a*b*(1 if i < 3 else 2) for i, (a, b) in enumerate(zip(y, z)))


def pairs():
    blocks = defaultdict(list)
    for a, b, c, u, x, y in product((-1, 0, 1), repeat=6):
        blocks[a+b+c].append((2*a, 2*b, 2*c, u, x, y))
    total = singular = 0
    for block in blocks.values():
        for a, b in product(block, repeat=2):
            y = tuple(i+j for i, j in zip(a, b))
            z = tuple(i-j for i, j in zip(a, b))
            shifted = tuple(v+(i < 3) for i, v in enumerate(y))
            linear = traceprod(y, z)
            quad = traceprod(adj(y), z)
            assert 2*(sum(adj(a)[:3])-sum(adj(b)[:3])) == -linear
            assert 4*(det(a)-det(b)) == quad + det(z)
            assert traceprod(adj(shifted), z) == quad - linear
            total += 1
            singular += det(z) == 0
    return total, singular


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    coefficients = {}
    for q in range(1, 10):
        coefficients[q] = local(q)
        if len(divisors(q)) == 2:
            assert coefficients[q] == Fraction(q-1, q**5)
        print(f"q={q}  G={predicted(q)}  C={coefficients[q]}")
    assert coefficients[6] == coefficients[2] * coefficients[3]
    assert coefficients[4] == Fraction(5, 16)
    assert coefficients[8] == Fraction(9, 512)
    assert coefficients[9] == Fraction(164, 19683)
    total, singular = pairs()
    assert (total, singular) == (102789, 27453)
    print(f"same-trace pairs={total}, singular differences={singular}, checks passed")
