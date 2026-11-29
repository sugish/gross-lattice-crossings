"""Find every pair attaining B(p) in each complete genus in the catalogue."""

import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from io import StringIO
import sys

from crossings import ROOT, table


def later_witness(row):
    return max(row["primitive_pos_n"], row["primitive_neg_n"])


def slow_pairs(all_pairs):
    by_prime = defaultdict(list)
    for row in csv.DictReader(StringIO(all_pairs)):
        values = {key: int(value) for key, value in row.items()}
        by_prime[values["p"]].append(values)

    stream = StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(("p", "pairs", "B", "B_over_p", "left", "right",
                     "min_left", "min_right", "primitive_pos_n", "primitive_pos_diff",
                     "primitive_neg_n", "primitive_neg_diff"))
    for p, rows in sorted(by_prime.items()):
        bound = max(map(later_witness, rows))
        for row in rows:
            if later_witness(row) == bound:
                writer.writerow((p, len(rows), bound, Fraction(bound, p),
                                 row["left"], row["right"], row["min_left"], row["min_right"],
                                 row["primitive_pos_n"], row["primitive_pos_diff"],
                                 row["primitive_neg_n"], row["primitive_neg_diff"]))
    return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify both published CSV files")
    args = parser.parse_args()
    # Re-enumerate from the order forms so the summary does not rely on a
    # hand-selected list of candidate pairs, maxima or ties.
    all_pairs = table()
    summary = slow_pairs(all_pairs)
    if args.check:
        for filename, calculated in (("crossings.csv", all_pairs), ("slow-pairs.csv", summary)):
            if calculated != (ROOT / filename).read_text(encoding="utf-8"):
                raise SystemExit(f"{filename} differs from the exact enumeration")
        print(f"Verified {len(summary.splitlines()) - 1} maximizing rows "
              f"among {len(all_pairs.splitlines()) - 1} unordered pairs.")
    else:
        sys.stdout.write(summary)


if __name__ == "__main__":
    main()
