"""Rebuild every support by a second path, then compare every ordered pair.

Run python -B rebuild.py with Python 3.10+. Uses the original recognition
generator, independently of the input matrices of check_small.py.
"""
import csv
import gzip
import sys
from itertools import groupby
from math import isqrt
from pathlib import Path

import check_small as audit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "recognition"))
from verify import even_matrices, require, shell_bits, type_number


def recheck(p, records, result):
    total = type_number(p)
    require(total == len(records) == int(result["types"]), ("type count", p))
    if p < 5:
        require(total == 1 and int(result["B"]) == 0, ("single type", p))
        return 0
    cap = min(p, (8*p + 121)//23)
    fresh = {shell_bits(p, m, cap) for m in even_matrices(p)}
    require(len(fresh) == total, ("independent types", p, len(fresh), total))
    profiles = [audit.primitive_support(p, tuple(int(r[f]) for f in audit.FIELDS), cap)
                for r in records]
    require(fresh == set(profiles), ("supports", p))
    # Second implementation. Remove the entire common prefix at once by
    # a symmetric difference, then select norms represented on the left.
    best = ways = count = 0
    for a in fresh:
        for b in fresh:
            if a == b:
                continue
            count += 1
            only = (a ^ b) & a
            require(only, ("missing direction", p))
            n = (only ^ (only - 1)).bit_length() - 1
            if n > best:
                best, ways = n, 0
            ways += (n == best)
    require((best, ways, count) == tuple(int(result[k]) for k in
            ("B", "maximizers", "ordered_pairs")), ("extremum", p, best, ways))
    if count:
        x, y = (profiles[int(result[key])-1] for key in ("left_id", "right_id"))
        for a, b, key in [(x,y,"first_positive"), (y,x,"first_negative")]:
            n = int(result[key])
            require(((a ^ b) & a) % (2 << n) == (1 << n), ("witness", p, key))
    return count


if __name__ == "__main__":
    with Path(__file__).with_name("by-prime.csv").open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f))
    primes = [p for p in range(2,4096) if all(p % a for a in range(2,isqrt(p)+1))]
    require([int(r["p"]) for r in rows] == primes, "prime list")
    total = 0
    with gzip.open(audit.INPUT, "rt", encoding="ascii", newline="") as f:
        groups = groupby(csv.DictReader(f), key=lambda r:int(r["p"]))
        for (p, group), row in zip(groups, rows, strict=True):
            require(p == int(row["p"]), ("row", p))
            total += recheck(p, list(group), row)
    print(f"PASS: {len(primes)} type counts, {total} ordered pairs, "
          "all maxima, multiplicities and witnesses agree.")
