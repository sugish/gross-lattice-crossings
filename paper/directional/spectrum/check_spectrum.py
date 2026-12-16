"""Exact common-axis scores for all reduced prime residues, by integer arithmetic.

Run python -B -O check_spectrum.py --verify --csv spectrum.csv
Use --all-pairs instead of --verify for direct checks in every class with a pair.
Omit --csv for CSV on stdout. Diagnostics go to stderr.

For each fixed 3 <= d <= 299 and unit r modulo d the row is valid for all
primes p == r (mod d), p >= max(4096,d**3). If two or more types have
minimum d, their largest directed first excess equals (4*m*p+T2)/d.
The proof and the use of the directional theorem are in proof.md.
The script records local maxima, before competition from other minima.
"""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import sys


FIELDS = ("d", "r", "types", "has_pair", "above_sixth", "at_sixth",
          "strict_ratio", "m", "T2", "slope_num", "slope_den")


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def blocks(d):
    """All primitive reduced blocks of determinant d, up to reflection."""
    for k in range(1, isqrt(d // 3) + 1):
        for w in range(k + 1):
            b, rem = divmod(d + w*w, 4*k)
            if not rem and b >= k and gcd(k, w, b) == 1:
                yield k, w, b


def labels(d, k, w, b):
    """Enumerate the image of minus adj(A) modulo d, with A=[[2k,w],[w,2b]].

    Each label (s,t) determines (v,u) modulo A Z^2 via -(A/d)(s,t).
    Thus it fixes the admissible prime residue. The image has index d
    in (Z/d)^2 by the determinant, so it has precisely d elements.
    """
    seen = {(0, 0)}
    todo = [(0, 0)]
    while todo:
        s, t = todo.pop()
        for ds, dt in ((-2*b, w), (w, -2*k)):
            a = (s+ds) % d, (t+dt) % d
            if a not in seen:
                seen.add(a)
                todo.append(a)
        v, v0 = divmod(-2*k*s-w*t, d)
        u, u0 = divmod(-w*s-2*b*t, d)
        require(v0 == u0 == 0, ("integral lift", d, k, w, b, s, t))
        r = (-k*u*u+w*u*v-b*v*v) % d
        if gcd(r, d) == 1:
            yield r, s, t, u, v
    require(len(seen) == d, ("label count", d, k, w, b, len(seen)))


def square_divisor(m):
    """Return the largest j with j*j dividing m. Every such root divides j."""
    return next(j for j in range(isqrt(m), 0, -1) if m % (j*j) == 0)


def projected(d, k, w, b):
    """One of each sign pair. The box follows from completing either square."""
    cap = (d-1) // 8
    xmax, ymax = isqrt(4*k*cap // d), isqrt(4*b*cap // d)
    for x in range(xmax + 1):
        for y in range(-ymax, ymax + 1):
            if x == 0 and y <= 0:
                continue
            m = b*x*x - w*x*y + k*y*y
            if m > cap:
                continue
            j = square_divisor(m)
            g = gcd(x, y)
            require(j % g == 0, ("content", x, y, m))
            for z in range(j):
                if gcd(z, g) == 1:
                    yield x, y, m, d*j, d*z


def profile(s, t, moves):
    """Signed symmetry lets us retain a least absolute residue per sign pair."""
    result = set()
    for x, y, m, modulus, shift in moves:
        a = (s*x+t*y+shift) % modulus
        result.add((m, min(a, modulus-a)))
    return frozenset(result)


def models(d, verify=False):
    """Deduplicate by primitive profiles using the 8/23 bound for distinct types."""
    out = defaultdict(dict)
    for k, w, b in blocks(d):
        moves = list(projected(d, k, w, b))
        direct = {} if verify else None
        for r, s, t, u, v in labels(d, k, w, b):
            if verify:
                direct[s, t] = r
            h = profile(s, t, moves)
            out[r].setdefault(h, (k, w, b, u, v))
        if verify:
            # Independent dense enumeration of (u,v), including repetitions.
            expected = set()
            for u in range(d):
                for v in range(d):
                    r = (-k*u*u+w*u*v-b*v*v) % d
                    if gcd(r, d) == 1:
                        expected.add(((w*u-2*b*v) % d, (w*v-2*k*u) % d, r))
            require(expected == {(s, t, r) for (s, t), r in direct.items()},
                    ("dense labels", d, k, w, b))
    return out


def first(left, right):
    delta = left - right
    require(delta, "distinct profiles must differ in both directions")
    m, t = min(delta)
    return m, t*t


def row(d, r, entries):
    best = (0, 0)
    for left, right in combinations(entries, 2):
        best = max(best, first(left, right), first(right, left))
    m, T2 = best
    # T2 < d^3/32 and p >= d^3, so the layer order and the strict
    # comparison to p/6 cannot change as p increases in this progression.
    require(32*T2 < d**3 and 23*m <= 2*d, ("score", d, r, best))
    require((m > 0) == (len(entries) >= 2), ("pair flag", d, r))
    if m:
        require((4*m*r+T2) % d == 0, ("nonintegral norm", d, r, best))
    f = Fraction(4*m, d)
    return (d, r, len(entries), int(m > 0), int(24*m > d),
            int(24*m == d), int(24*m > d or (24*m == d and T2 > 0)),
            m, T2, f.numerator, f.denominator)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def direct_shells(p, d, data):
    """Enumerate 0 < n < p/2 by the full ternary adjugate, without profiles.

    For G=adj(M) and n=v^t G v one has 2p*v_i^2 <= n*M_ii.
    This independent box also includes coordinate triples on the axis.
    """
    k, w, b, u, v = data
    c, rem = divmod(p+k*u*u-w*u*v+b*v*v, d)
    require(rem == 0, ("polar determinant", p, d, data))
    cap = (p-1)//2
    X, Y, Z = (isqrt(cap*i//p) for i in (k, b, c))
    counts = Counter()
    for x in range(-X, X+1):
        for y in range(-Y, Y+1):
            n0 = (4*b*c-u*u)*x*x+2*(u*v-2*w*c)*x*y+(4*k*c-v*v)*y*y
            n1 = 2*((w*u-2*b*v)*x+(w*v-2*k*u)*y)
            for z in range(-Z, Z+1):
                n = n0+n1*z+d*z*z
                if 0 < n <= cap and gcd(x, y, z) == 1:
                    counts[n] += 1
    require(counts[d] == 2 and min(counts) == d and set(counts.values()) == {2},
            ("signed shell", d, p, data))
    return set(counts)


def direct_test(d, r, entries):
    """Two primes for each selected (d,r), all ordered pairs of profiles."""
    p = max(4096, d**3)
    p += (r-p) % d
    checks = 0
    for _ in range(2):
        while not prime(p):
            p += d
        supports = {h: direct_shells(p, d, data) for h, data in entries.items()}
        for a, b in combinations(entries, 2):
            for left, right in ((a, b), (b, a)):
                m, T2 = first(left, right)
                delta = supports[left] - supports[right]
                require(delta and d*min(delta) == 4*m*p+T2,
                        ("ternary check", d, r, p, m, T2))
                checks += 1
        p += d
    return checks


def generate(stop, verify, all_pairs=False):
    table = []
    tested = 0
    cases = {15: 11, 23: 5, 39: 14, 55: 3, 79: 3, 103: 3,
             127: 3, 299: 2, 311: 11, 359: 7}
    for d in range(3, stop+1):
        R = models(d, verify)
        for r in range(1, d):
            if gcd(r, d) != 1:
                continue
            entries = R.get(r, {})
            table.append(row(d, r, entries))
            if verify and (cases.get(d) == r or (all_pairs and len(entries) >= 2)):
                require(len(entries) >= 2, ("missing sample pair", d, r))
                tested += direct_test(d, r, entries)
    if verify:
        print("Dense label checks passed. Direct ternary directions:", tested,
              file=sys.stderr)
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-d", type=int, default=299)
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--all-pairs", action="store_true")
    args = parser.parse_args()
    if args.max_d < 3:
        parser.error("--max-d must be at least 3")
    table = generate(args.max_d, args.verify or args.all_pairs, args.all_pairs)
    def write(stream):
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows(table)
    if args.csv:
        with args.csv.open("w", encoding="utf-8", newline="") as stream:
            write(stream)
    else:
        write(sys.stdout)
    print("rows, with_pair, above_sixth, at_sixth, strict_ratio:",
          len(table), *(sum(r[i] for r in table) for i in range(3, 7)),
          file=sys.stderr)


if __name__ == "__main__":
    main()
