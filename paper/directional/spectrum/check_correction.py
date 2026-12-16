"""Check the seven corrections to 2 N(p) - h(-96p)/8, for primes p >= 4096.

Usage (Python 3.9+, standard library, no external files):
  python -B -O check_correction.py
  python -B -O check_correction.py --by-d
  python -B -O check_correction.py --by-residue
  python -B -O check_correction.py --distribution
  python -B -O check_correction.py --extras

The four optional formats write CSV to stdout, with the summary on stderr.
The argument reducing an infinite range of primes to this table is on
paper. This file computes the two terms of each row independently.

For each 1 <= d <= 168 and unit residue r modulo 24d:
  T_d counts types of minimum d from blocks satisfying d <= 24k.
      Reduce the polar block under GL_2(Z), find the glue classes giving
      p = r mod d, then take orbits under the whole block isometry group.
  q_d counts proper primitive binary classes of discriminant -96p, minimum
      d and unit residue 23 if d <= 144. Put q_d = 0 above 144. Use the
      reduced middle coefficient convention -d < 2b <= d.
  E_d = T_d (T_d - 1) - q_d contributes to 2 N(p) - h(-96p)/8.

For d > 24k the quotient may still yield a type with only its shortest
line below p/6. A separate test through d = 242 checks that these extra
types cannot contribute any pairs. T_d counts only the ordinary types.

No residue representative is assumed to be prime. For each unit r, the
counts T_d and q_d for every prime p >= 4096 in that progression agree. No
small-prime extrapolation or hard-coded list of ternary types is used.
For the distribution, each unit modulo 24 and each of the 64 patterns
of six independent Legendre signs has equal weight by CRT and the prime
number theorem for fixed arithmetic progressions. The program checks
the finite weights, not that analytic theorem.
"""

import argparse
import csv
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt


THRESHOLD = 4096


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def check_margins():
    """Verify the rational endpoints of the estimates in the proof."""
    P, U = THRESHOLD, 576  # U = 9 P^(2/3) / 4
    check((4*U)**3 == 9**3*P**2 and 6*U < P, "axis bound")
    # Bounds at p = P for two convex functions. The values at both
    # endpoints decrease with p when the upper endpoint is 9 p^(2/3)/4.
    for d in (240, U):
        check(Fraction(1, 10) + Fraction(10, d) + Fraction(d, 4*P) < Fraction(1, 6),
              ("third vector at k = 10 or 11", d))
    for d in (243, U):
        gap = Fraction(1, 6) - Fraction(d, 4*P)
        check(gap > 0 and Fraction(16, 3*d) < gap**2, ("second vector", d))
    # Binary planes with chi = 23 have minima congruent to negative squares.
    possible = {(-x*x) % 24 for x in range(24)}
    check([d for d in range(145, 156) if d % 24 in possible] == [152], "plane range")
    # For d = 152 we have u^2 = 0 mod 8 and 19 does not divide u.
    check(max(u for u in range(77) if u*u % 8 == 0 and u % 19) == 72, "u bound")
    check(6*72**2 < 8*P, "plane at 152")
    check(Fraction(24, 156) + Fraction(191, 4*P) < Fraction(1, 6), "planes 156..191")


def blocks(d, extra=False):
    """Reduced primitive A = [[2k,W],[W,2b]] with det A = d.

    The determinant and reduction give d >= 3k^2. Improper equivalence
    allows the nonnegative sign of W. Any common prime divisor of k,W,b
    divides d and p, impossible here.
    """
    for k in range(1, isqrt(d // 3) + 1):
        if (24*k < d) != extra:
            continue
        if extra and 3*d*d < 2*THRESHOLD*(d-24*k):
            continue
        for W in range(k + 1):
            b, rem = divmod(d + W*W, 4*k)
            if rem == 0 and k <= b and gcd(k, W, b) == 1:
                yield k, W, b


def automorphisms(k, W, b):
    """Enumerate all U with U^t A U = A, without a list of generators."""
    # k x^2 + W xy + b y^2 >= k (x^2+y^2)/2 bounds each column.
    def column(norm):
        m = isqrt(2*norm // k)
        for x, y in product(range(-m, m+1), repeat=2):
            if k*x*x + W*x*y + b*y*y == norm:
                yield x, y

    for (x, y), (z, t) in product(column(k), column(b)):
        if abs(x*t - y*z) != 1:
            continue
        if 2*k*x*z + W*(x*t + y*z) + 2*b*y*t == W:
            yield x, z, y, t


def block_orbits(d, k, W, b):
    """Count complete glue orbits by their residue for p modulo d.

    The glue column q is taken modulo A Z^2. Equivalently use
    L = adj(A) q modulo d, exactly the kernel of A modulo d. Indeed,
    every kernel element gives q = A L / d and adj(A) q = L.
    The determinant condition is p = -q^t L/2 mod d. A block isometry U
    acts by U^(-1) on L. Inverses permute the full isometry group, which
    also contains -I, so all signs are covered by enumerating U L.
    """
    group = tuple(automorphisms(k, W, b))
    # F(i,j) >= k(i^2+j^2)/2, so the square [-1,1]^2 suffices at F=k.
    directions = [(i, j) for i, j in product((-1, 0, 1), repeat=2)
                  if b*i*i - W*i*j + k*j*j == k]
    by_glue = {}
    for x, y in product(range(d), repeat=2):
        v, r = divmod(2*k*x + W*y, d)
        u, s = divmod(W*x + 2*b*y, d)
        if r or s:
            continue
        check((2*b*v-W*u, 2*k*u-W*v) == (x, y), (d, "inverse glue"))
        value = b*v*v - W*u*v + k*u*u
        check(2*value == x*v + y*u, (d, "quadratic value"))
        by_glue[x, y] = -value % d
    check(len(by_glue) == d, (d, k, W, b, "group order"))
    seen = set()
    counts = Counter()
    for (x, y), r in by_glue.items():
        if (x, y) in seen:
            continue
        orbit = {((a*x+e*y) % d, (c*x+f*y) % d) for a, e, c, f in group}
        check((x, y) in orbit and seen.isdisjoint(orbit), (d, "orbit partition"))
        check(all(by_glue.get(pair) == r for pair in orbit), (d, "orbit residue"))
        seen.update(orbit)
        if gcd(r, d) != 1:
            continue
        if d > 24*k:
            # Both signs occur. Hence the smallest residue over these
            # directions is also the minimum absolute centered pairing.
            t = min((i*x + j*y) % d for i, j in directions)
            if 6*t*t < THRESHOLD*(d-24*k):
                continue
        counts[r] += 1
    check(len(seen) == d, (d, "glue coverage"))
    return counts


def extra_axes():
    """Rule out any additional pair of types with only one short axis."""
    rows = []
    for d in range(1, 243):
        ordinary = list(blocks(d))
        if d > 168:
            check(not ordinary, (d, "ordinary axis too long"))
        total = Counter()
        for k, W, b in blocks(d, extra=True):
            counts = block_orbits(d, k, W, b)
            rows.append((d, k, b, W, len(counts), sorted(counts)))
            total.update(counts)
        check(not total or (not ordinary and max(total.values()) == 1),
              (d, "extra axis contributes a pair"))
    check([row[:5] for row in rows] == [(124, 5, 7, 4, 4), (152, 6, 7, 4, 0),
          (171, 7, 7, 5, 5), (175, 7, 8, 7, 6), (207, 8, 8, 7, 0)],
          "extra block list")
    return rows


def small_planes(d, r):
    """Count the removed proper classes using p = r mod 24d.

    Replacing p by p+24d changes c by 576. For any unit r modulo 24d,
    a common prime divisor of d, 2b, c must be 2. An odd one would
    divide d and b, so its square divides 24r, impossible since it
    cannot divide r. Thus primitivity only depends on parity here.
    A primitive form takes a value prime to 6 on some vector modulo 6.
    All such values have the same residue modulo 24 by the binary
    determinant identity. One unit witness therefore tests chi = 23.
    """
    if d > 144:
        return 0
    p0 = r + ((THRESHOLD - r + 24*d - 1) // (24*d)) * (24*d)
    count = 0
    for b in range(-((d-1)//2), d//2 + 1):
        c, rem = divmod(24*p0 + b*b, d)
        if rem:
            continue
        check(-d < 2*b <= d < c, (d, r, b, c, "reduction"))
        if gcd(d, 2*b, c) > 1:
            continue
        for x, y in product(range(6), repeat=2):
            value = d*x*x + 2*b*x*y + c*y*y
            if gcd(value, 6) == 1:
                count += int(value % 24 == 23)
                break
        else:
            raise ArithmeticError((d, r, b, c, "no unit represented"))
    return count


def proposed(d, r):
    """The closed answer for twice the correction, tested only after counting."""
    if d == 8:
        return -int(r % 8 in (5, 7))
    if d == 24:
        return int(r % 24 in (17, 23))
    if d == 96:
        return 2 * int(r % 24 in (17, 19))
    if d == 160:
        return 2 * int(r % 40 in (17, 33))
    pairs = {95: (5, 19), 119: (7, 17), 143: (11, 13)}
    if d in pairs:
        a, b = pairs[d]
        return 2 * int(pow(r, (a-1)//2, a) == 1 and pow(r, (b-1)//2, b) == b-1)
    return 0


def distribution():
    """A CRT representative of each of the 8 * 2^6 equal-weight patterns."""
    representatives = [x for x in range(24) if gcd(x, 24) == 1]
    modulus = 24
    for ell in (5, 7, 11, 13, 17, 19):
        # Quadratic residue and nonresidue sets have equal size. One of
        # each suffices because the seven tests depend only on the signs
        # and the residue modulo 24. In particular 40 divides 24*5 and
        # {17,33} mod 40 means 1 mod 8 and a nonresidue mod 5.
        squares = {x*x % ell for x in range(1, ell)}
        nonsquares = set(range(1, ell)) - squares
        check(len(squares) == len(nonsquares), (ell, "unequal weights"))
        if ell == 5:
            check([x for x in range(1, 40) if x % 8 == 1 and x % 5 in nonsquares]
                  == [17, 33], "residue test modulo 40")
        representatives = [
            x + modulus * (((y-x)*pow(modulus, -1, ell)) % ell)
            for x in representatives for y in (min(squares), min(nonsquares))
        ]
        modulus *= ell
    check(len(set(representatives)) == 512, "missing CRT patterns")
    table = Counter(sum(proposed(d, x) for d in range(1, 169)) for x in representatives)
    check(sorted(table) == list(range(-1, 10)), "range of the correction")
    check([table[e] for e in range(-1, 10)] == [81, 63, 81, 114, 36, 64, 36, 14, 19, 1, 3],
          "correction distribution")
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--by-d", action="store_true", help="CSV summary for each d")
    output.add_argument("--by-residue", action="store_true", help="CSV of every tested row")
    output.add_argument("--distribution", action="store_true", help="CSV for 2N - h/8")
    output.add_argument("--extras", action="store_true", help="CSV of extra block candidates")
    args = parser.parse_args()
    check_margins()
    summary = sys.stderr if any(vars(args).values()) else sys.stdout
    out = csv.writer(sys.stdout, lineterminator="\n")
    extras = extra_axes()
    if args.extras:
        out.writerow(("d", "k", "b", "W", "count", "possible_residues_mod_d"))
        for d, k, b, W, size, residues in extras:
            out.writerow((d, k, b, W, size, " ".join(map(str, residues))))
    if args.by_residue:
        out.writerow(("d", "modulus", "r", "T", "q", "E", "proposed"))
    if args.by_d:
        out.writerow(("d", "blocks", "unit_orbits", "rows", "sum_T", "sum_q",
                      "E_minus_1", "E_0", "E_1", "E_2"))
    totals = Counter()
    exceptions = {}
    for d in range(1, 169):
        T = Counter()
        block_list = list(blocks(d))
        for k, W, b in block_list:
            T.update(block_orbits(d, k, W, b))
        freq = Counter()
        sum_t = sum_q = 0
        for r in range(1, 24*d):
            if gcd(r, 24*d) != 1:
                continue
            t = T[r % d]
            q = small_planes(d, r)
            E = t*(t-1)-q
            expected = proposed(d, r)
            check(E == expected, (d, r, t, q, E, expected))
            freq[E] += 1
            sum_t += t
            sum_q += q
            if args.by_residue:
                out.writerow((d, 24*d, r, t, q, E, expected))
        rows = sum(freq.values())
        unit_orbits = sum(T.values())
        totals.update(rows=rows, blocks=len(block_list), unit_orbits=unit_orbits,
                      sum_T=sum_t, sum_q=sum_q, nonzero=rows-freq[0])
        if freq[0] != rows:
            exceptions[d] = {key: freq[key] for key in sorted(freq) if key}
        if args.by_d:
            out.writerow((d, len(block_list), unit_orbits, rows, sum_t, sum_q,
                          freq[-1], freq[0], freq[1], freq[2]))
    check(totals == dict(rows=103640, blocks=59, unit_orbits=851,
                         sum_T=9524, sum_q=6368, nonzero=976), "coverage totals")
    table = distribution()
    if args.distribution:
        out.writerow(("E", "N_minus_h_over_16", "patterns", "total_patterns"))
        for e in sorted(table):
            out.writerow((e, Fraction(e, 2), table[e], 512))
    mean = Fraction(sum(e*n for e, n in table.items()), 2*512)
    print("PASS: 1 <= d <= 168, all units modulo 24d", file=summary)
    print("Extra axes with no pair (d, possible residue count):",
          [(row[0], row[4]) for row in extras], file=summary)
    print(dict(totals), file=summary)
    print("Nonzero E by d, with frequencies:", exceptions, file=summary)
    print("2N - h/8 from -1 to 9, frequencies out of 512:",
          [table[e] for e in sorted(table)], file=summary)
    print("Mean of N - h/16:", mean, file=summary)


if __name__ == "__main__":
    main()
