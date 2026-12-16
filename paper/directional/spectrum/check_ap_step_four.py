"""Exact replay of the finite parts of ap-step-four.md.

Python 3.10+, standard library only. No input is required. Optionally pass
--csv PATH to compare all short-axis slopes to a separate spectrum run.
"""
import argparse
import csv
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def chi(r, q):
    v = pow(r, (q - 1) // 2, q)
    check(v in (1, q - 1), "unit", r, q)
    return 1 if v == 1 else -1


def profiles(d):
    """Dense kernel enumeration, using the fixed-axis result in proof.md."""
    rows = {r: set() for r in range(1, d) if gcd(r, d) == 1}
    # Blocks satisfy d = 4kb - w^2 >= 3k^2.
    for k in range(1, isqrt(d // 3) + 1):
        for w in range(k + 1):
            b, rem = divmod(d + w*w, 4*k)
            if rem or b < k or gcd(k, w, b) != 1:
                continue
            moves = []
            # For m = bx^2 - wxy + ky^2 < d/8, completion of squares
            # gives 2x^2 < k and 2y^2 < b. Keep one of each sign pair.
            for x in range(isqrt((k - 1) // 2) + 1):
                bound = isqrt((b - 1) // 2)
                for y in range(-bound, bound + 1):
                    m = b*x*x - w*x*y + k*y*y
                    if (x == 0 and y <= 0) or 8*m >= d:
                        continue
                    j = max(h for h in range(1, isqrt(m) + 1) if m % (h*h) == 0)
                    check(j % gcd(x, y) == 0, "period", d, x, y)
                    for z in range(j):
                        if gcd(x, y, z) == 1:
                            moves.append((x, y, m, d*z, d*j))
            # Scan the full kernel of [[2k,w],[w,2b]] modulo d.
            count = 0
            for s in range(d):
                for t in range(d):
                    v, vr = divmod(-2*k*s - w*t, d)
                    if vr:
                        continue
                    u, ur = divmod(-w*s - 2*b*t, d)
                    if ur:
                        continue
                    count += 1
                    r = (-k*u*u + w*u*v - b*v*v) % d
                    if r not in rows:
                        continue
                    profile = set()
                    for x, y, m, shift, period in moves:
                        h = (s*x + t*y + shift) % period
                        profile.add((m, min(h, period - h)))
                    rows[r].add(frozenset(profile))
            check(count == d, "kernel size", d, k, w, b, count)
    for r, entries in rows.items():
        best = 0
        for left, right in combinations(entries, 2):
            check(left - right and right - left, "inclusion", d, r)
            best = max(best, min(left - right)[0], min(right - left)[0])
        yield r, best


def short_axes(path):
    by_sign = {}
    direct = {}
    for d in range(3, 300):
        factors = [q for q in range(5, d + 1) if d % q == 0 and prime(q)]
        for r, m in profiles(d):
            direct[d, r] = m
            signs = tuple(q * chi(r, q) for q in factors)
            for a in (1, 5, 7, 11, 13, 17, 19, 23):
                if (a - r) % gcd(d, 24):
                    continue
                key = d, a, signs
                excess = F(max(0, 24*m - d), d)
                check(by_sign.setdefault(key, excess) == excess, "ambiguous", key)
    if path:
        with open(path, encoding="utf-8-sig", newline="") as f:
            data = {}
            for row in csv.DictReader(f):
                key = int(row["d"]), int(row["r"])
                check(key not in data, "duplicate", key)
                data[key] = int(row["m"])
            check(data == direct, "table mismatch")
        print("All short-axis m values agree with the supplied CSV.")
    check(direct[56, 29] == 3 and direct[84, 43] == 5, "period four")
    check(len(direct) == 27316 and sum(v > 0 for v in by_sign.values()) == 247,
          "coverage")
    print("27316 unit rows, 247 positive sign keys, lag obstruction verified")
    return {key: v for key, v in by_sign.items() if v > 0}


def verify(by_sign):
    primes = [q for q in range(23, 312, 24) if prime(q)]
    check(primes == [23, 47, 71, 167, 191, 239, 263, 311], "primes")
    chain = (263, 311, 503, 983, 1871, 3719, 7247, 14447, 28871)
    check(all(prime(q) and q % 24 == 23 for q in chain)
          and all(a < b < 2*a for a, b in zip(chain, chain[1:]))
          and chain[-1] >= 28800, "doubling chain")
    # abs(s) is a prime. The sign encodes (p/abs(s)), without a twist.
    check(max(abs(s) for d, a, sig in by_sign for s in sig) == 263, "support")
    check(all(chi(j, 71) == 1 for j in (1, 2, 5, 6))
          and chi(2, 79) == 1 and chi(6, 79) == -1, "first and fifth")
    previous = None
    for k in range(5, 264):
        q = next(q for q in primes if q > k)
        check(q < 5*k and (k < 9 or 3*k >= q + 4), "next prime", k, q)
        best = max((v for (d, a, sig), v in by_sign.items()
                    if any(abs(s) > k for s in sig)), default=F(0))
        if best != previous:
            print("k >=", k, "short maximum", best)
            previous = best
        if 23 <= k <= 30:
            P, num = 31, 17
        elif 71 <= k <= 78:
            P, num = 79, 17
        else:
            P, num = q, 25
        check(P > k and F(num, P) >= F(25, q), "overall comparison", k)
        if k == 263:
            check(best == 0, "no surviving short axis")
        else:
            check(best == F(num, P) == by_sign[P, 1, (-P,)], "short witness", k)
        n = 5 if k < 9 else (P + 4)//3 if num == 25 else (P + 8)//3
        check(5 <= n <= k and chi(n, P) != chi(n - 4, P), "flip", k, n)
    print("Finite bounds, witness signs and prime coverage verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", help="optional spectrum.csv to cross-check")
    verify(short_axes(parser.parse_args().csv))
