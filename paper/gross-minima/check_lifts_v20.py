"""Exact checks for pairs of full odd denominators in return-v19.

Use Python 3.10 or later. See lifts-v20.md for the command.

The unit atom uses q = Q_C(w)/2, c = 1 without parities or 4 with
parities. Constant Fourier weights and parity signs are left outside
the atom. Its positive normalizing factor is omitted. The i in each
quadratic Gauss sum cancels against its conjugate since D = 3 mod 4.
Phases are rational turns modulo one. Comparisons include the Jacobi
signs, with no tolerance or floating-point approximation. None of these
tests estimates a growing weighted sum over determinants.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd


def inv(a, d):
    return pow(a, -1, d)


def jacobi(a, d):
    """Jacobi symbol computed by trial division and Euler's criterion."""
    assert d > 0 and d % 2
    value = 1
    p = 3
    while p * p <= d:
        while d % p == 0:
            d //= p
            t = pow(a, (p - 1) // 2, p)
            value *= -1 if t == p - 1 else t
        p += 2
    if d > 1:
        t = pow(a, (d - 1) // 2, d)
        value *= -1 if t == d - 1 else t
    return value


def turn(a, d):
    return Fraction(a, d) % 1


def norm(C, w):
    a, b, u = C
    x, y = w
    return b*x*x - 2*u*x*y + a*y*y


def block(C):
    a, b, u = C
    D = a*b - u*u
    assert a % 2 == b % 2 == 0 and u % 2 and gcd(a, b, u) == 1
    assert D > 0 and D % 4 == 3
    units = [norm(C, (x, y)) for x in range(6) for y in range(6)
             if gcd(norm(C, (x, y)), D) == 1]
    assert units and all(jacobi(2*A, D) == 1 for A in units)
    return D, units[0]


def atom(D, A, q, j, c):
    # Before simplification. This uses the inverse of j modulo D,
    # rather than the reciprocal variable from the determinant formula.
    return jacobi(2*A*j, D), turn(-q*inv(c*j, D), D)


def direct(C, E, q, Q, j, k, c):
    s, x = atom(*C, q, j, c)
    t, y = atom(*E, Q, k, c)
    return s*t, (x-y) % 1


def lifts(D, E, h):
    """Independent enumeration by j E - k D = h, with k allowed to wrap."""
    out = []
    for j in range(D):
        k, rem = divmod(j*E-h, D)
        if not rem and gcd(j, D) == gcd(k, E) == 1:
            out.append((j, k))
    return out


def jacobi_small(h, M):
    """Move the symbol to the odd part of |h|, with M = 1 mod 4."""
    assert M % 4 == 1 and h
    r = abs(h)
    v = 1
    while not r % 2:
        r //= 2
        v *= (-1)**((M*M-1)//8)
    return v*jacobi(M, r)


def small_phase(d, e, h, q, Q, c):
    M = d*e
    a = q*e*e + Q*d*d
    # Works for signed h, including |c h| = 1.
    x = turn(a*inv(M, abs(c*h)), c*h)
    y = turn(-a, c*h*M)
    assert (x+y) % 1 == turn(-a*inv(c*h, M), M)
    return (x+y) % 1


def compare_lifts(C, E, q, Q, h, c, pairs, stats):
    """General common gcd, including prime powers and non-coprime g,d."""
    D, F = C[0], E[0]
    g = gcd(D, F)
    d, e, r = D//g, F//g, h//g
    assert h == g*r and gcd(r, d*e) == 1
    j0, k0 = pairs[0]
    s0, x0 = direct(C, E, q, Q, j0, k0, c)
    found = []
    for z in range(g):
        j, k = j0 + d*z, k0 + e*z
        if gcd(j*k, g) != 1:
            continue
        found.append((j, k))
        s, x = direct(C, E, q, Q, j, k, c)
        assert s == s0*jacobi(j*k*j0*k0, g)
        shift = q*inv(j*j0, g) - Q*inv(k*k0, g)
        assert (x-x0) % 1 == turn(z*inv(c, g)*shift, g)
        stats["lifts"] += 1
        if gcd(g, d*e) != 1:
            stats["overlap"] += 1
        if gcd(g, d*e) == 1:
            # Complete signed CRT factorization without any squarefree
            # assumption on D or F.
            u = q*e*inv(c*d, g)
            v = Q*d*inv(c*e, g)
            t = j*e % g
            assert (t-r) % g == k*d % g
            sym = jacobi_small(r, d*e)*jacobi(d*e, g)*jacobi(t*(t-r), g)
            ph = turn(-u*inv(t, g)+v*inv(t-r, g), g)
            assert (s, x) == (sym, (small_phase(d, e, h, q, Q, c)+ph) % 1)
            stats["coprime" if g == 1 else "crt"] += 1
    assert found == pairs


def check_local(p, r, u, v, stats):
    """Prime factor of the CRT sum. Compare multisets before summing."""
    lhs = Counter((jacobi(x*(x-r), p), (-u*inv(x, p)+v*inv(x-r, p)) % p)
                  for x in range(p) if x % p and (x-r) % p)
    if r % p:
        # A complete Salie sum times a phase minus its t = 1 term.
        rhs = Counter((jacobi(t, p), (v*t+u*inv(t, p)-u-v)*inv(r, p) % p)
                      for t in range(2, p))
        stats["salie"] += 1
    elif (u-v) % p:
        # The nontrivial p-th roots each occur once, summing to -1.
        rhs = Counter((1, t) for t in range(1, p))
        stats["ramanujan"] += 1
    else:
        rhs = Counter({(1, 0): p-1})
        stats["coherent"] += 1
    assert lhs == rhs


def coherent_family(p):
    """All p-1 lifts align for distinct blocks in a narrowing box.

    t = 1 + p L with L odd and p not dividing L. Here L = 2 p^19 + 1
    keeps 2 p^2 below t^(1/7) even at the target exponent.
    """
    t = 1 + p*(2*p**19 + 1)
    D, F = t*t-1, t*(t+2*p*p)-1
    assert (2*p*p)**7 <= t and gcd(D, F) == p
    d, e = D//p, F//p
    assert d % p == e % p == 2
    # Both vectors are (0,1). Every lift has the same phase and sign.
    q = t//2
    h = p*p
    j0 = p*inv(e, d) % d
    k0 = (e*j0-p)//d
    for c in (1, 4):
        values = []
        for z in range(p):
            j, k = j0+d*z, k0+e*z
            if gcd(j, D) == gcd(k, F) == 1:
                assert j*F-k*D == h
                values.append((jacobi(j*k, p),
                               (turn(-q*inv(c*j, D), D)+turn(q*inv(c*k, F), F)) % 1))
        # The omitted character factors modulo d,e are common to all z.
        assert len(values) == p-1 and len(set(values)) == 1


def squarefree_part(a, g):
    """Keep only primes of exponent one outside the support of g."""
    part = 1
    p = 3
    while p <= a:
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        if e == 1 and g % p:
            part *= p
        p += 2
    return part


def split_checks():
    """CRT split for arbitrary odd reduced denominators d and e.

    Put g = gcd(d,e), r = d/g, s = e/g, t = s*j-r*k. Write r = rb*p,
    s = sb*q. Here c = p*q is squarefree and coprime to g*b, b = rb*sb.
    The sum over lifts modulo g*b is a cyclic correlation of zero-padded
    sequences of lengths v and w. The complementary factor modulo c
    contains a single reciprocal phase. A and B are arbitrary residues.
    """
    count = 0
    cases = [(15, 77), (15, 21), (27, 9), (81, 15), (15, 81),
             (135, 63), (75, 135), (315, 825), (99, 99), (45, 7), (125, 49)]
    for d, e in cases:
        g = gcd(d, e)
        r, s = d//g, e//g
        p, q = squarefree_part(r, g), squarefree_part(s, g)
        b, c = (r//p)*(s//q), p*q
        v, w = d//p, e//q
        assert gcd(c, g*b) == 1 and d*e == g*g*b*c
        assert gcd(s, g*b)*v == gcd(r, g*b)*w == g*b
        left = {s*x % (g*b): x for x in range(v) if gcd(x, v) == 1}
        right = {r*y % (g*b): y for y in range(w) if gcd(y, w) == 1}
        for t in range(-8, 9):
            pairs = lifts(d, e, g*t)
            lifted = {(x, right[(u-t) % (g*b)]) for u, x in left.items()
                      if (u-t) % (g*b) in right}
            if gcd(t, c) != 1:
                assert not pairs
                continue
            assert {(j % v, k % w) for j, k in pairs} == lifted
            assert len(pairs) == len(lifted)
            for A, B in ((0, 0), (1, 1), (3, 5), (7, 11), (35, -63)):
                L = A*s*q*inv(v, p) + B*r*p*inv(w, q)
                assert gcd(L, c) == gcd(A, p)*gcd(B, q)
                sign = jacobi(s, p)*jacobi(-r, q)*jacobi(t, c)
                phase = turn(-L*inv(t, c), c)
                for j, k in pairs:
                    x, y = j % v, k % w
                    lhs = (turn(-A*inv(j, d), d) + turn(B*inv(k, e), e)) % 1
                    rhs = (phase + turn(-A*inv(p*x, v), v) + turn(B*inv(q*y, w), w)) % 1
                    assert jacobi(j, d)*jacobi(k, e) == sign*jacobi(x, v)*jacobi(y, w)
                    assert lhs == rhs
                    count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the arithmetic checks are active")
    cases = [(4,4,1), (4,6,1), (6,6,1), (6,10,3), (8,8,1), (8,10,1),
             (10,10,1), (10,12,3), (12,12,1), (12,14,3), (14,14,1)]
    vectors = [((0,0),(0,0)), ((1,0),(0,1)), ((0,1),(0,0)),
               ((1,1),(1,-1)), ((2,-1),(-1,2))]
    stats = Counter()
    for C, E in combinations(cases, 2):
        left, right = block(C), block(E)
        D, F = left[0], right[0]
        g = gcd(D, F)
        for r in range(-7, 8):
            if not r:
                continue
            h = g*r
            pairs = lifts(D, F, h)
            assert bool(pairs) == (gcd(r, (D//g)*(F//g)) == 1)
            if not pairs:
                continue
            for w, z in vectors:
                q, Q = norm(C, w)//2, norm(E, z)//2
                for c in (1, 4):
                    compare_lifts(left, right, q, Q, h, c, pairs, stats)
    for p in (3, 5, 7, 11, 13):
        for r in (0, 1, 2):
            for u in range(p):
                for v in range(p):
                    check_local(p, r, u, v, stats)
    primes = (3, 5, 7, 11, 17, 31, 61, 127)
    for p in primes:
        coherent_family(p)
    assert stats["lifts"] == stats["coprime"] + stats["crt"] + stats["overlap"]
    print("Full-denominator checks:", dict(sorted(stats.items())))
    print("Coherent family, both parity conventions:", primes)
    print("Reduced-denominator CRT checks:", split_checks())


if __name__ == "__main__":
    main()
