"""Exact test for B(p) >= 7p/40 at primes p >= 3,000,000,000.

Run python -B -O predict.py PRIME. Output is JSON. Above 10^13 the caller
must pass --certified-prime and independently prove primality. No probable
prime test is used. For a winning pair M_left, M_right are even polar
matrices, so the Gross Gram matrices are their adjugates.

The geometric inputs are the uniform large-axis bound and the fixed-axis
profile formula. For d >= 721, nonexceptional cases have h/p <= 1/6+d/p.
For k=6 the bound is 1/6+6/d+d/(4p), convex on [721,9*p^(2/3)/4].
Both bounds are below 7/40 for the indicated p. For d <= 720 the correction
is < d^2/32 <= 16200. A smaller slope loses >= 4p/720^2 and a slope below
7/40 misses by >= p/(40*720), both larger than that correction.
"""
import argparse
from fractions import Fraction
from itertools import permutations
import json
from math import gcd, isqrt

from check_spectrum import first, models, prime, require


MIN_P = 3_000_000_000
TRIAL_LIMIT = 10**13
CUTOFF = Fraction(7, 40)


def polar(p, d, data):
    k, w, b, u, v = data
    c, rem = divmod(p+k*u*u-w*u*v+b*v*v, d)
    require(not rem and 4*k*b-w*w == d and k > 0, "invalid polar model")
    return [[2*k, w, v], [w, 2*b, u], [v, u, 2*c]]


def shell(p, d, data, n):
    """Enumerate signed primitive solutions at exactly n, including x=y=0."""
    k, w, b, u, v = data
    X, Y = isqrt(n*k//p), isqrt(n*b//p)
    for x in range(-X, X+1):
        for y in range(-Y, Y+1):
            m = b*x*x-w*x*y+k*y*y
            rem = d*n-4*p*m
            if rem < 0 or isqrt(rem)**2 != rem:
                continue
            shift = (w*u-2*b*v)*x+(w*v-2*k*u)*y
            for T in sorted({isqrt(rem), -isqrt(rem)}):
                z, residue = divmod(T-shift, d)
                if not residue and gcd(x, y, z) == 1:
                    yield (x, y, z), m, T


def predict(p, certified_prime=False):
    """Return the exact maximum and a witness, or a strict upper bound.

    Below the cutoff, fixed_slope and fixed_d, when present, describe only
    the best common axis d <= 720. Larger axes can still beat that score.
    """
    if p < MIN_P:
        raise ValueError(f"expected p >= {MIN_P}")
    if p <= TRIAL_LIMIT:
        if not prime(p):
            raise ValueError("composite input")
        check = "verified by trial division"
    elif not certified_prime:
        raise ValueError("above 10^13, prove primality separately and use --certified-prime")
    else:
        check = "conditional on the caller's external primality certificate"
    answer = {"p": p, "primality": check}
    score = Fraction(0)
    winner = None
    for d in range(3, 721):
        if d >= 300 and Fraction(1, 6)+Fraction(6, d) < score:
            break
        # Gross norms are 0 or 3 mod 4. A scalar p-adic square root
        # of -d would contradict local division at p.
        if d % 4 not in (0, 3) or pow(-d, (p-1)//2, p) == 1:
            continue
        entries = models(d).get(p % d, {})
        for left, right in permutations(entries, 2):
            m, T2 = first(left, right)
            slope = Fraction(4*m, d)
            if slope < score:
                continue
            n, rem = divmod(4*m*p+T2, d)
            require(not rem and 32*T2 < d**3, "invalid fixed-axis correction")
            if winner is None or n > winner[0]:
                winner = n, d, m, T2, entries[left], entries[right]
                score = slope
    if score < CUTOFF:
        if winner is not None:
            answer.update(fixed_slope=str(score), fixed_d=winner[1])
        return dict(answer, result="B(p) < 7p/40", upper_bound=(7*p-1)//40)
    n, d, m, T2, left, right = winner
    xs, ys = list(shell(p, d, left, n)), list(shell(p, d, right, n))
    require(len(xs) == 2 and not ys and 40*n >= 7*p, "witness mismatch")
    vec, layer, T = max(xs, key=lambda item: item[2])
    require(layer == m and T*T == T2, "lift mismatch")
    return dict(answer, result="exact", B=n, d=d, m=m, T=T,
                slope=str(score), correction=str(Fraction(T2, d)),
                M_left=polar(p, d, left), M_right=polar(p, d, right),
                primitive_left=vec, signed_counts=[len(xs), len(ys)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("--certified-prime", action="store_true",
                        help="assert external proof of primality when p exceeds 10^13")
    args = parser.parse_args()
    try:
        print(json.dumps(predict(args.prime, args.certified_prime), indent=2))
    except ValueError as error:
        parser.error(str(error))
