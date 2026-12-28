"""Exact finite checks of (DA5), (DA6), (DA8) and the pair congruence.

All four vector parities are tested. Histograms live in Z[X]/(X^n-1).
At a primitive nth root a histogram vanishes iff Phi_n divides it.
"""

from functools import lru_cache
from itertools import product
from math import gcd


def divide(f, g):
    """Integer division by a monic polynomial, low coefficients first."""
    f = list(f)
    quotient = [0] * (len(f)-len(g)+1)
    for j in reversed(range(len(quotient))):
        h = quotient[j] = f[j+len(g)-1]
        if h:
            for i, x in enumerate(g):
                f[j+i] -= h*x
    return quotient, f[:len(g)-1]


@lru_cache(None)
def phi(n):
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            f, rem = divide(f, phi(d))
            assert not any(rem)
    return f


def terms(a, b, u, c, n, parity=None):
    rows = [range(n)]*2 if parity is None else [range(t, n, 2) for t in parity]
    return [(x, y, c*(b*x*x-2*u*x*y+a*y*y)) for x, y in product(*rows)]


def hist(rows, n, scale, i, j):
    h = [0]*n
    for x, y, z in rows:
        h[scale*(z+i*x+j*y) % n] += 1
    return h


def check(a, b, u, q, c, j0):
    D = a*b-u*u
    s, r = q*j0-c*D, gcd(q, D)
    assert s and gcd(q, s) == r and gcd(q, c) == gcd(a, b, u) == 1
    assert a % 2 == b % 2 == 0 and u % 2 == 1
    q1 = q
    while gcd(q1, 2*s) > 1:
        q1 //= gcd(q1, 2*s)
    q2 = q//q1
    assert q2 % r == 0 and (2*r)**q.bit_length() % q2 == 0
    n = 2*q2
    l1, l2 = pow(n, -1, q1), pow(q1, -1, n)
    kappa = pow(8*q2*s, -1, q1) if q1 > 1 else 0
    stride, rem = divmod(8*kappa*q2*s-1, q1)
    assert rem == 0 and gcd(stride, 4*s) == 1
    odd = terms(a, b, u, c, q1)
    gamma = hist(odd, q1, l1, 0, 0)
    square = [sum(h*gamma[x-t] for x, h in enumerate(gamma)) for t in range(q1)]
    square[0] -= q1*q1
    assert not any(divide(square, phi(q1))[1])

    support = set()
    trials = 0
    for parity in product(range(2), repeat=2):
        full = terms(a, b, u, c, 2*q, parity)
        even = terms(a, b, u, c, n, parity)
        # With parity fixed, changing m by q2 in either entry only
        # multiplies the even factor by a sign. Test all support classes.
        witness = None
        for i, j in product(range(q2), repeat=2):
            h = hist(even, n, l2, i, j)
            if any(divide(h, phi(n))[1]):
                assert (a*i+u*j) % r == (u*i+b*j) % r == 0
                support.add((i % r, j % r))
                witness = (i, j)
        assert witness is not None
        # Compare the full histogram to the two factors, including
        # the exact translation of the odd homogeneous histogram.
        for i, j in set(product(range(-2, 3), repeat=2)) | {witness}:
            h = hist(full, 2*q, 1, i, j)
            f = hist(odd, q1, l1, i, j)
            g = hist(even, n, l2, i, j)
            assert h == [f[l1*z % q1]*g[l2*z % n] for z in range(2*q)]
            shift = kappa*(a*i*i + 2*u*i*j + b*j*j)
            assert f == [gamma[(z-shift) % q1] for z in range(q1)]
            trials += 1

    allowed = {(t, k) for t, k in product(range(r), repeat=2)
               if ((a+b)*t+u*k) % r == 0}
    assert len(allowed) == r
    for (i, j), (x, y) in product(support, repeat=2):
        assert ((i*j-x*y) % r, (i*i+j*j-x*x-y*y) % r) in allowed
    return trials, 4*q2*q2, len(support)**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    # (a,b,u,q,c,j0). Includes q=1, a pure 2-power, composite q1,
    # mixed even/odd q2, q2=27 with r=9, and q=105 with r=15.
    cases = [(4, 4, 1, 1, 1, 14), (6, 6, 1, 16, 5, 11),
             (4, 10, 1, 35, 2, 3), (4, 10, 1, 40, 3, 2),
             (6, 8, -3, 45, 7, 7), (6, 6, 1, 84, 11, 4),
             (8, 8, 1, 27, 5, 11), (6, 4, 3, 105, 11, 2)]
    crt, modes, pairs = map(sum, zip(*(check(*row) for row in cases)))
    print(f"CRT and square completion OK for {crt} histograms on {len(cases)} cases")
    print(f"Support OK for {modes} parity/mode classes and {pairs} residue pairs")
