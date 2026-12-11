"""Audit every unordered pair below 4096 from independently computed input.

Run after generating finite_signatures.csv and finite_type_counts.csv.
Integers in the input's primitive_norms and order_counts fields are space-separated.
The reference table from the submission is opened only after the computations.
"""

import argparse
import csv
import gzip
from array import array
from collections import Counter
from contextlib import ExitStack
from dataclasses import dataclass
from io import TextIOWrapper
from itertools import combinations, groupby
from math import isqrt
from pathlib import Path
from audit_paths import GENERATED, PAPER


REFERENCE = PAPER / "primes.csv"
REFERENCE_FIELDS = ("p", "types", "H_Gross", "H_order", "maximizing_Gross_pairs",
                    "maximizing_Gross_pairs_with_common_minimum_15")
EXTRA_FIELDS = ("pairs", "maximizing_order_pairs", "sample_left", "sample_right",
                "sample_left_min", "sample_right_min", "sample_left_order_count",
                "sample_right_order_count")


def check(test, message):
    if not test:
        raise ValueError(message)


def primes_under(n):
    return [k for k in range(2, n) if all(k % i for i in range(2, isqrt(k) + 1))]


@dataclass
class Signature:
    type_id: str
    gross: tuple
    order: tuple
    minimum: int | None


def read_signature(p, row):
    bound = (4*p + 4) // 15
    degree_bound = (bound + 3) // 4
    gross = tuple(map(int, row["primitive_norms"].split()))
    order = tuple(map(int, row["order_counts"].split()))
    minimum = int(row["minimum"]) if row.get("minimum") else (gross[0] if gross else None)
    check(all(1 <= x <= bound and x % 4 in (0, 3) for x in gross)
          and all(x < y for x, y in zip(gross, gross[1:])), f"invalid Gross prefix at {p}")
    check(len(order) >= degree_bound and all(x >= 0 for x in order), f"invalid order prefix at {p}")
    if minimum is not None:
        check((gross and gross[0] == minimum) or (not gross and minimum > bound),
              f"minimum differs from Gross prefix at {p}")
    return Signature(row["type_id"], gross, order[:degree_bound], minimum)


def first_gross(left, right):
    for x, y in zip(left, right):
        if x != y:
            return min(x, y)
    if len(left) < len(right):
        return right[len(left)]
    if len(right) < len(left):
        return left[len(right)]
    raise ValueError("distinct types have identical primitive prefixes")


def pair_index(i, j):
    return j*(j-1)//2 + i if i < j else i*(i-1)//2 + j


def first_degrees(types):
    # All members of an active group agree through the previous degree.
    # Each split assigns every crossing pair exactly once.
    n = len(types)
    degrees = array("H", [0]) * (n*(n-1)//2)
    groups = [list(range(n))] if n > 1 else []
    for k in range(len(types[0].order)):
        if not groups:
            break
        still_equal = []
        for group in groups:
            blocks = {}
            for i in group:
                blocks.setdefault(types[i].order[k], []).append(i)
            for left, right in combinations(blocks.values(), 2):
                for i in left:
                    for j in right:
                        degrees[pair_index(i, j)] = k+1
            still_equal.extend(block for block in blocks.values() if len(block) > 1)
        groups = still_equal
    check(not groups and 0 not in degrees, "two orders have identical ordinary prefixes")
    return degrees


def compare_prime(p, types, pair_writer=None):
    n = len(types)
    check(n and len({t.type_id for t in types}) == n, f"empty or duplicate type IDs at {p}")
    h_hist = Counter()
    max_h = max_order = n_max_h = n_max_order = n_common15 = 0
    sample = ("", "", "", "", "", "")
    degrees = first_degrees(types)
    for j, right in enumerate(types):
        for i in range(j):
            left = types[i]
            h = first_gross(left.gross, right.gross)
            deg = degrees[pair_index(i, j)]
            check(h in (4*deg, 4*deg - 1),
                  f"degree transfer fails at p={p}, pair {(left.type_id, right.type_id)}, h={h}, m={deg}")
            if pair_writer is not None:
                pair_writer.writerow((p, left.type_id, right.type_id, h, deg))
            h_hist[h] += 1
            if deg > max_order:
                max_order, n_max_order = deg, 0
            if deg == max_order:
                n_max_order += 1
            if h > max_h:
                max_h, n_max_h, n_common15 = h, 0, 0
                sample = (left.type_id, right.type_id, left.minimum, right.minimum,
                          left.order[deg-1], right.order[deg-1])
            if h == max_h:
                n_max_h += 1
                n_common15 += (left.minimum == right.minimum == 15)
    n_pairs = n*(n-1)//2
    check(sum(h_hist.values()) == n_pairs, f"wrong number of compared pairs at {p}")
    raw = (p, n, max_h, max_order, n_max_h, n_common15, n_pairs, n_max_order) + sample
    return dict(zip(REFERENCE_FIELDS + EXTRA_FIELDS, raw)), h_hist


def check_claims(rows):
    def values(condition):
        return sorted(r["p"] for r in rows if condition(r))

    check(values(lambda r: r["types"] == 1) == [2, 3, 5, 7, 13], "single-type exceptions differ")
    check(values(lambda r: r["types"] == 1 and r["H_order"] == (r["p"]+4)//15)
          == [2, 3, 5, 7], "single-type rounded-degree equality differs")
    sharp_small = []
    for r in rows:
        p, h, m = r["p"], r["H_Gross"], r["H_order"]
        check(15*h <= 4*p+4 and m <= (p+4)//15, f"global bound fails at {p}")
        residue = p % 15
        if residue in (11, 14):
            offset = 1 if residue == 11 else 4
            check(15*h == 4*p+offset and r["maximizing_Gross_pairs"] == 1,
                  f"sharp class or multiplicity mismatch at {p}")
            check(15*m == p+(4 if residue == 11 else 1), f"sharp order equality fails at {p}")
            if r["maximizing_Gross_pairs_with_common_minimum_15"] == 0:
                sharp_small.append(p)
        elif r["pairs"]:
            check(15*h < 4*p, f"strict bound in other classes fails at {p}")
    check(sharp_small == [11, 29, 41], "common-minimum exceptions differ")
    other = [r for r in rows if r["p"] % 15 not in (11, 14) and r["pairs"]]
    check([r["p"] for r in other if r["H_Gross"] == (4*r["p"]+4)//15] == [43],
          "rounded Gross equality exceptions differ")
    check([r["p"] for r in other if r["H_order"] == (r["p"]+4)//15]
          == [17,19,23,31,37,43,53,67,79,127], "rounded order equality exceptions differ")
    check((len(rows), sum(r["types"] for r in rows), sum(r["pairs"] for r in rows))
          == (564, 50682, 3114181), "manuscript aggregate differs")


def compare_published(rows, reference):
    with reference.open(encoding="utf-8-sig", newline="") as t:
        reader = csv.DictReader(t)
        check(tuple(reader.fieldnames) == REFERENCE_FIELDS, "unexpected reference table columns")
        published = [tuple(int(r[k]) for k in REFERENCE_FIELDS) for r in reader]
    actual = [tuple(r[k] for k in REFERENCE_FIELDS) for r in rows]
    check(len(actual) == len(published), "reference table has a different row count")
    for a, b in zip(actual, published):
        check(a == b, f"new row {a} differs from reference {b}")


def audit(args):
    rows = []
    histograms = []
    with ExitStack() as stack:
        f = stack.enter_context(args.signatures.open(encoding="utf-8-sig", newline=""))
        pair_writer = None
        if args.all_pairs is not None:
            binary = stack.enter_context(args.all_pairs.open("wb"))
            compressed = stack.enter_context(gzip.GzipFile(filename="", mode="wb", compresslevel=5,
                                                           fileobj=binary, mtime=0))
            stream = stack.enter_context(TextIOWrapper(compressed, encoding="utf-8", newline=""))
            pair_writer = csv.writer(stream)
            pair_writer.writerow(("p", "left_type_id", "right_type_id", "first_Gross", "first_order"))
        for p, records in groupby(csv.DictReader(f), key=lambda r: int(r["p"])):
            row, hist = compare_prime(p, [read_signature(p, r) for r in records], pair_writer)
            rows.append(row)
            histograms.extend((p, h, num) for h, num in sorted(hist.items()))
    check([r["p"] for r in rows] == primes_under(4096), "prime list incomplete or out of order")
    with args.type_counts.open(encoding="utf-8-sig", newline="") as f:
        expected = sorted((int(r["p"]), int(r["types"])) for r in csv.DictReader(f))
    check([(r["p"], r["types"]) for r in rows] == expected, "type coverage mismatch")
    check_claims(rows)
    compare_published(rows, args.reference)
    with (args.output / "finite_pairs.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=REFERENCE_FIELDS + EXTRA_FIELDS)
        writer.writeheader()
        writer.writerows(rows)
    with (args.output / "finite_histogram.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(("p", "first_gross_norm", "unordered_pairs"))
        writer.writerows(histograms)
    print(f"{len(rows)} primes, {sum(r['types'] for r in rows)} types, "
          f"{sum(r['pairs'] for r in rows)} unordered pairs checked individually.")
    print("Every pair has h in {4m-1,4m}; all six submitted columns agree for every prime.")
    print("Sharp-class primes: " + ", ".join(
        f"{r} mod 15: {sum(row['p'] % 15 == r for row in rows)}" for r in (11, 14)))
    print("Single types: 2,3,5,7,13. Sharp pairs without common minimum 15: 11,29,41.")
    print("Other rounded equalities: Gross 43; ordinary degree 17,19,23,31,37,43,53,67,79,127.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--signatures", type=Path, default=GENERATED / "finite_signatures.csv")
    parser.add_argument("--type-counts", type=Path, default=GENERATED / "finite_type_counts.csv")
    parser.add_argument("--reference", type=Path, default=REFERENCE)
    parser.add_argument("--output", type=Path, default=GENERATED)
    parser.add_argument("--all-pairs", type=Path, metavar="FILE.csv.gz",
                        help="also write a compressed row for each pair, using the source type IDs")
    audit(parser.parse_args())
