"""Independent finite checks for fixed-positions.md, Python 3.10+.

No input required. With --csv PATH, also compare all the m values.
Use direct (u,v) enumeration and signed lift sets, without kernel labels.
"""

import argparse
import csv
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def primes(end):
    sieve = bytearray([1]) * (end + 1)
    for p in range(2, end + 1):
        if sieve[p]:
            yield p
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))


PS = list(primes(311))
SQ = {p: {x*x % p for x in range(1, p)} for p in PS}


def layers(d):
    """For each unit r, find the last first missing layer in either direction."""
    rows = {r: set() for r in range(1, d) if gcd(r, d) == 1}
    for k in range(1, isqrt(d // 3) + 1):
        for b in range(k, (d + k*k) // (4*k) + 1):
            disc = 4*k*b - d
            if disc < 0:
                continue
            w = isqrt(disc)
            if w*w != disc or w > k or gcd(k, b, w) != 1:
                continue
            # b*x^2 - w*x*y + k*y^2 >= k*(x^2+y^2)/2.
            limit = (d - 1) // 8
            bound = isqrt((2*limit) // k)
            lifts = []
            for x, y in product(range(-bound, bound + 1), repeat=2):
                m = b*x*x - w*x*y + k*y*y
                if not 0 < m <= limit:
                    continue
                j = next(h for h in range(isqrt(m), 0, -1) if m % (h*h) == 0)
                for z in range(j):
                    if gcd(x, y, z) == 1:
                        lifts.append((m, x, y, d*z, d*j))
            # Changing a linear coefficient by d shifts z by a multiple
            # of gcd(x,y), preserving primitivity and the entire lift set.
            blocks = set()
            for u, v in product(range(d), repeat=2):
                r = (w*u*v - k*u*u - b*v*v) % d
                if r in rows:
                    blocks.add((r, (w*u - 2*b*v) % d, (w*v - 2*k*u) % d))
            for r, a, c in blocks:
                rows[r].add(frozenset((m, (a*x+c*y+z) % period)
                                      for m, x, y, z, period in lifts))
    for r, profiles in rows.items():
        yield r, max((min(m for m, t in left - right)
                      for left, right in product(profiles, repeat=2)
                      if left - right), default=0)


def short_bounds(path):
    """H[p] is an upper bound when an axis is distinguished at p."""
    H, table = {}, {}
    for d in range(3, 300):
        factors = [p for p in PS if p >= 5 and d % p == 0]
        groups = {}
        for r, m in layers(d):
            table[d, r] = m
            excess = max(F(0), F(24*m - d, d))
            key = r % gcd(d, 24), tuple(r % p in SQ[p] for p in factors)
            check(groups.setdefault(key, excess) == excess, "signs", d, r)
            for p in factors:
                H[p] = max(H.get(p, F(0)), excess)
            if d in PS and (d % 24 == 23 or d in (31, 79)):
                goal = F(25 if d % 24 == 23 else 17, d)
                check(excess == (0 if r in SQ[d] else goal), "witness", d, r)
    check(len(table) == 27316, "coverage")
    if path:
        supplied = {}
        with open(path, encoding="utf-8-sig", newline="") as src:
            for row in csv.DictReader(src):
                key = int(row["d"]), int(row["r"])
                check(key not in supplied, "duplicate", key)
                supplied[key] = int(row["m"])
        check(table == supplied, "mismatch with supplied table")
        print("All m values match the supplied table.")
    print("Direct lift enumeration:", len(table), "unit rows")
    return {p: v for p, v in H.items() if v > 0}


def sign_words(p, k):
    """Bit a-1 at position i is the square flag of a+i, 1 <= a <= p-k."""
    bits = sum(1 << (r - 1) for r in SQ[p])
    mask = (1 << (p-k)) - 1
    return [(bits >> i) & mask for i in range(k)]


def check_positions(H):
    check(max(H) == 263, "short support")
    qlist = [p for p in PS if p % 24 == 23]
    for p in H:
        if p % 24 == 23 or p in (31, 79):
            check(H[p] == F(25 if p % 24 == 23 else 17, p), "prime axis", p)
    total = 0
    exceptions = {31: set(), 79: set()}
    for k in range(5, 263):
        words = {p: sign_words(p, k) for p in set(H).union(qlist) if p > k}
        qs = [q for q in qlist if q > k]
        # The first differing word in descending order gives the maximum
        # over all applicable prime bounds. Include the long-axis bound.
        scores = {p: H.get(p, F(0)) for p in words}
        for q in qs:
            scores[q] = max(scores[q], F(25, q))
        ordered = sorted(words, key=scores.get, reverse=True)
        for i in range(k):
            for j in range(i+1, k):
                total += 1
                q = next((p for p in qs if words[p][i] != words[p][j]), None)
                check(q is not None and q < 5*k, "prime coverage", k, i, j)
                best = next(p for p in ordered if words[p][i] != words[p][j])
                if best != q:
                    check(best in exceptions and scores[best] == F(17, best),
                          "extra competitor", k, i, j, best)
                    if (i, j) == (0, 4):
                        exceptions[best].add(k)
    check(exceptions == {31: set(range(23, 30)), 79: set(range(69, 78))},
          "first and fifth", exceptions)
    print("All position pairs:", total, "over 5 <= k <= 262")
    print("First and fifth: 31 wins at 23..29, 79 at 69..77.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", help="optional spectrum.csv")
    check_positions(short_bounds(parser.parse_args().csv))
