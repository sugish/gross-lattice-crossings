"""Check every unordered pair agreeing below p/6 for primes p < 4096.

Run python -B -O check_ratio_small.py with Python 3.10+ and the repository
certificate. Add --details for every R > 25. Type IDs start at 1 within
each prime in recognition/independent-audit/results/type-signatures.csv.gz.
The stored primitive supports select the groups. Recount every member of
a nonsingleton group through a longer cutoff to find both first leads.
"""

import argparse
import csv
import gzip
import hashlib
import importlib.util
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, groupby
from math import isqrt
from pathlib import Path

from check_plane_layers import check


def load_checker():
    source = Path(__file__).resolve().parents[1] / "check_small.py"
    spec = importlib.util.spec_from_file_location("check_small", source)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    check(hashlib.sha256(checker.INPUT.read_bytes()).hexdigest() == checker.SHA256,
          "type certificate")
    return checker


def first(bits):
    check(bits > 0, "missing first lead")
    return (bits & -bits).bit_length()-1


def leads(checker, p, records):
    groups = defaultdict(list)
    stored_cap = (4*p+4)//15
    for i, row in enumerate(records, 1):
        norms = tuple(map(int, row["primitive_norms"].split()))
        check(int(row["type_id"]) == i and tuple(sorted(set(norms))) == norms,
              "certificate row", p, i)
        prefix = tuple(n for n in norms if 6*n < p)
        groups[prefix].append((i, norms, row))

    # The certificate separates types. The longer directional cutoff
    # also catches both signs, as checked explicitly for each pair.
    cap = min(p-1, (8*p+121)//23)
    for prefix, group in groups.items():
        if len(group) < 2:
            continue
        profiles = []
        for i, norms, row in group:
            M = tuple(int(row[f]) for f in checker.FIELDS)
            bits = checker.primitive_support(p, M, cap)
            check(bits & ((1 << (stored_cap+1))-1) == sum(1 << n for n in norms),
                  "recount", p, i)
            profiles.append((i, bits))
        for (i, X), (j, Y) in combinations(profiles, 2):
            h, k = first(X & ~Y), first(Y & ~X)
            a, b = sorted((6*h-p, 6*k-p))
            check(0 < a < b, "delays", p, i, j)
            yield prefix, i, j, h, k, Fraction(b, a)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    checker = load_checker()
    primes = []
    types = 0
    ratios = Counter()
    family, maxima = [], []
    empty = defaultdict(list)
    if args.details:
        print("p type_X type_Y h_X h_Y R common_norms_below_p/6")
    with gzip.open(checker.INPUT, "rt", encoding="ascii", newline="") as stream:
        for p, rows in groupby(csv.DictReader(stream), key=lambda row: int(row["p"])):
            primes.append(p)
            records = list(rows)
            types += len(records)
            for prefix, i, j, h, k, R in leads(checker, p, records):
                ratios[R] += 1
                if R <= 25:
                    continue
                if args.details:
                    print(p, i, j, h, k, R, prefix)
                if prefix:
                    family.append((p, prefix, R))
                else:
                    empty[p].append(R)
                if R >= 175:
                    maxima.append((p, i, j, h, k, R))

    expected = [p for p in range(2, 4096) if all(p % t for t in range(2, isqrt(p)+1))]
    check(primes == expected and types == 50682 and sum(ratios.values()) == 5544,
          "coverage")
    check(family == [(p, (96,), 49) for p in primes if p > 576 and p % 48 == 41],
          "single-axis family", family)
    check(maxima == [(281, 14, 17, 47, 76, 175)], "maximum", maxima)
    above = lambda bound: sum(n for r, n in ratios.items() if r > bound)
    check((ratios[25], above(25), ratios[49], above(49)) == (733, 60, 44, 9),
          "ratio counts")
    check(list(empty) == [41, 89, 113, 137, 233, 281, 331, 353, 521, 569, 647]
          and max(p for p, rs in empty.items() if max(rs) > 49) == 353,
          "exceptions", empty)
    print("primes types pairs R=25 R>25 R=49 R>49 maximum")
    print(len(primes), types, sum(ratios.values()), ratios[25], above(25),
          ratios[49], above(49), max(ratios))
    print("R > 25 with a common short axis", len(family))
    print("R > 25 without a common short axis, with repetitions")
    for p, values in empty.items():
        print(p, *sorted(values))


if __name__ == "__main__":
    main()
