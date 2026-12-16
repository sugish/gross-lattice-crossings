"""Compare N(p) and h(-96p)/16 at all primes p < 4096 (Python 3.9+).

N counts unordered pairs of distinct types whose primitive counts agree at
every positive integer n < p/6. Type coverage and primitive supports come
from ../../recognition/independent-audit/enumeration.md and its data. The
class number is computed here from primitive reduced binary forms. This is
a finite comparison only. It does not establish a uniform error estimate.

Use --by-prime for CSV on stdout. The summary then goes to stderr.
"""

import argparse
import csv
import gzip
import hashlib
import sys
from collections import Counter
from itertools import groupby
from math import comb, gcd, isqrt
from pathlib import Path


DATA = (Path(__file__).resolve().parents[2] / "recognition" / "independent-audit"
        / "results" / "type-signatures.csv.gz")
SHA256 = "845472a25ce6c1cb03d2184032188e650feb8e7dae55dbb82405388e27c55095"


def class_number(p):
    """Count proper classes [a,b,c] of discriminant -96p, including p=2,3."""
    # |b| <= a <= c implies 3a^2 <= 96p. The middle coefficient is even.
    # Both signs count in the interior. At |b|=a or a=c use only b>=0.
    h = 0
    for a in range(1, isqrt(32*p) + 1):
        for b in range(0, a + 1, 2):
            c, rem = divmod(24*p + (b//2)**2, a)
            if rem == 0 and c >= a and gcd(a, b, c) == 1:
                h += 1 if b == 0 or b == a or a == c else 2
    return h


def pair_count(p, records):
    # The stored prefix ends at floor((4p+4)/15), beyond our cutoff.
    # Below p each nonempty primitive shell has exactly one sign pair.
    counts = Counter()
    for expected, row in enumerate(records, 1):
        norms = tuple(map(int, row["primitive_norms"].split()))
        if int(row["type_id"]) != expected or tuple(sorted(set(norms))) != norms:
            raise ValueError(f"p={p}: invalid representative {expected}")
        counts[tuple(n for n in norms if 6*n < p)] += 1
    return sum(counts.values()), sum(comb(k, 2) for k in counts.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--by-prime", action="store_true", help="print CSV rows")
    parser.add_argument("--input", type=Path, default=DATA, help="path to type-signatures.csv.gz")
    args = parser.parse_args()
    if hashlib.sha256(args.input.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Unexpected type certificate. Check the recognition audit data.")
    rows = []
    with gzip.open(args.input, "rt", encoding="ascii", newline="") as stream:
        for p, records in groupby(csv.DictReader(stream), key=lambda r: int(r["p"])):
            types, n = pair_count(p, records)
            h = class_number(p)
            rows.append((p, types, n, h, 16*n - h))
    primes = [p for p in range(2, 4096) if all(p % d for d in range(2, isqrt(p)+1))]
    if [r[0] for r in rows] != primes:
        raise ValueError("Incomplete prime list")
    totals = tuple(sum(col) for col in list(zip(*rows))[1:4])
    if totals != (50682, 5544, 77968):
        raise ValueError(f"Unexpected totals (types, N, h): {totals}")
    if args.by_prime:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("p", "types", "N", "h_minus_96p", "16N_minus_h"))
        writer.writerows(rows)
    out = sys.stderr if args.by_prime else sys.stdout
    print(f"{len(rows)} primes, {totals[0]} types, sum N = {totals[1]}, "
          f"sum h(-96p) = {totals[2]}", file=out)
    print("N = 0 at", [r[0] for r in rows if r[2] == 0], file=out)
    for lower in (1, 1000):
        gap = {p: g for p, _, _, _, g in rows if p > lower}
        print(f"{lower} < p < 4096: 16N - h(-96p) ranges from {min(gap.values())} "
              f"to {max(gap.values())}, maximum at p = {max(gap, key=gap.get)}", file=out)


if __name__ == "__main__":
    main()
