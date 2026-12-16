"""Check explicit primes and a pair of Gross lattices for each prime.

Run python -B -O check_progressions.py, adding --full for the exact integers.
The column pair_max is the larger of the first differences in this pair.
It is a lower bound for B(p). Equality to the global B(p) requires a
separate argument. This program does not enumerate all maximal orders.
"""
import argparse
from decimal import Decimal
from itertools import product
from math import gcd, isqrt, prod


# D, multiplier k in p = kQ+1, Lucas witness g.
CASES = ((311, 17519, 643), (359, 53343, 827), (383, 65134, 811))


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def prime_small(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def factor_small(n):
    """Return all prime factors, repeated with multiplicity."""
    require(n > 0, "factorization input")
    f = []
    j = 2
    while j*j <= n:
        while n % j == 0:
            f.append(j)
            n //= j
        j += 1
    if n > 1:
        f.append(n)
    return f


def prime_certificate(D, k, g):
    require(prime_small(D) and D % 24 == 23, (D, "auxiliary prime"))
    odd = [q for q in range(3, 2*D+1, 2) if q != D and prime_small(q)]
    Q = 8*prod(odd)
    p = k*Q+1
    require(k % D == (-7*pow(Q, -1, D)) % D and (p+6) % D == 0,
            (D, "progression modulo D"))
    require(p >= 10*D**3 and p % Q == 1, (D, "size and progression"))
    factors = [2, 2, 2] + odd + factor_small(k)
    require(prod(factors) == p-1 and all(prime_small(q) for q in factors),
            (D, "complete factorization"))
    # For any prime divisor r of p, g mod r has exact order p-1 by
    # these checks. Thus p-1 divides r-1, proving primality.
    require(pow(g, p-1, p) == 1, (D, "Lucas power"))
    for q in sorted(set(factors)):
        require(gcd(pow(g, (p-1)//q, p)-1, p) == 1, (D, "Lucas factor", q))
    return p


def adjugate(M):
    def cofactor(i, j):
        a, b = [r for r in range(3) if r != i]
        c, d = [s for s in range(3) if s != j]
        return (-1)**(i+j)*(M[a][c]*M[b][d]-M[a][d]*M[b][c])
    return [[cofactor(j, i) for j in range(3)] for i in range(3)]


def check_form(D, p, w, targets):
    """Prove the first norm outside x=0 and count both target shells."""
    b = (D+w*w)//24
    c = (p+6)//D
    M = [[12, w, 0], [w, 2*b, 1], [0, 1, 2*c]]
    G = adjugate(M)
    det = sum(M[0][j]*G[j][0] for j in range(3))
    require(24*b-w*w == D > 0 and det == 2*p, (D, w, "principal minors"))
    # The even Clifford input M is positive definite. Its Gross norm is
    # D*N = 4p*F + (D*z + w*x - 12*y)^2, F = b*x^2 - w*x*y + 6*y^2.
    A = [[4*p*b, -2*p*w, 0], [-2*p*w, 24*p, 0], [0, 0, 0]]
    h = [w, -12, D]
    for i, j in product(range(3), repeat=2):
        require(D*G[i][j] == A[i][j]+h[i]*h[j], (D, w, "norm identity"))

    # Coordinates with x=0 have identical norms and primitivity in both
    # forms. For all vectors up to the larger target, 24F = D*x^2 +
    # (12*y-w*x)^2 gives tiny bounds independent of the size of p.
    cap = D*max(targets)//(4*p)
    xmax = isqrt(24*cap//D)
    ymax = (isqrt(24*cap)+w*xmax)//12
    counts = [0, 0]
    first = None
    for x, y in product(range(-xmax, xmax+1), range(-ymax, ymax+1)):
        F = b*x*x-w*x*y+6*y*y
        if F > cap:
            continue
        shift = w*x-12*y
        if x:
            t = min(shift % D, (-shift) % D)
            nearest = 4*p*F+t*t
            first = nearest if first is None else min(first, nearest)
        for i, n in enumerate(targets):
            rem = D*n-4*p*F
            if rem < 0 or isqrt(rem)**2 != rem:
                continue
            for root in {isqrt(rem), -isqrt(rem)}:
                z, mod = divmod(root-shift, D)
                if mod == 0 and gcd(x, y, z) == 1:
                    counts[i] += 1
    index = (1, 5).index(w)
    require(first == D*targets[index], (D, w, "first with x != 0"))
    require(counts == ([2, 0] if index == 0 else [0, 2]), (D, w, counts))
    # The planes x=0 match. Before the right form first leaves the
    # plane, only the left form can have extra representations.


def check(D, k, g, full):
    p = prime_certificate(D, k, g)
    left, lrem = divmod((D+1)*p+6, 6*D)
    right, rrem = divmod((D+25)*p+150, 6*D)
    require(lrem == rrem == 0 and 0 < left < right < p, (D, "targets"))
    for w in (1, 5):
        check_form(D, p, w, (left, right))
    require(6*D*max(left, right) == (D+25)*p+150, (D, "pair maximum"))
    print(D, k, g, len(str(p)), len(str(right)),
          format(Decimal(left)/Decimal(p), ".12f"),
          format(Decimal(right)/Decimal(p), ".12f"))
    if full:
        print(" p =", p)
        print(" first_left =", left)
        print(" first_right = pair_max =", right)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="print exact values")
    args = parser.parse_args()
    print("D k g digits(p) digits(pair_max) first_left/p pair_max/p")
    for case in CASES:
        check(*case, args.full)
    print("PASS: Lucas primes, determinants and both first differences.")
    print("6D * pair_max = (D+25)p + 150. No global maximum is checked.")
