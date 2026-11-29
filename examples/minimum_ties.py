"""Check primitive counts at the larger minimum and area equality for the 59 pairs.

Run python examples/minimum_ties.py --check, or omit --check to print the CSV.
Type numbers refer to extended_slow_pairs.FORMS. Equal minima retain type order
and have empty A, B, witness-count and witness-coordinate fields.
"""

import argparse
import csv
from collections import Counter
from io import StringIO
from itertools import combinations, product
from math import gcd, isqrt
import sys

from crossings import ROOT, counts, first_signs
from extended_slow_pairs import FORMS


HEADER = (
    "p", "case", "left", "right", "min_left", "min_right",
    "primitive_left_at_min_right", "primitive_right_at_min_right",
    "A", "B", "signed_witness_pairs", "witness_x", "witness_y",
    "primitive_pos_n", "primitive_pos_diff", "primitive_neg_n", "primitive_neg_diff",
)


def cross(x, y):
    return (x[1]*y[2] - x[2]*y[1], x[2]*y[0] - x[0]*y[2], x[0]*y[1] - x[1]*y[0])


def inner(gram, x, y):
    return sum(a*g*b for a, row in zip(x, gram) for g, b in zip(row, y))


def minimum_shells(p, form, record, minima):
    """Enumerate every signed primitive vector at each minimum in this genus."""
    a, b, c, u, v, w = form
    m1, m2, m3 = (2*a, w, v), (w, 2*b, u), (v, u, 2*c)
    gram = (cross(m2, m3), cross(m3, m1), cross(m1, m2))
    shells = {n: [] for n in minima}
    # The norm matrix is adj(M), with inverse M/(2p). Hence a vector of
    # norm <= bound has |x_i|^2 <= bound * M_ii / (2p).
    bound = max(minima)
    radii = [isqrt(bound*entry // p) for entry in (a, b, c)]
    for x in product(*(range(-r, r+1) for r in radii)):
        if gcd(*x) == 1:
            n = inner(gram, x, x)
            if n in shells:
                shells[n].append(x)
    for n, vectors in shells.items():
        if len(vectors) != record.primitive[n]:
            raise ArithmeticError(f"primitive shell count differs at p={p}, form={form}, n={n}")
    return gram, shells


def table():
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(HEADER)
    frequencies = Counter()
    equal = 0
    for p, forms in FORMS.items():
        records = [counts(p, form) for form in forms]
        minima = {r.minimum for r in records}
        lattices = [minimum_shells(p, form, record, minima)
                    for form, record in zip(forms, records)]
        ordered = sorted(range(len(forms)), key=lambda i: (records[i].minimum, i))
        for i, j in combinations(ordered, 2):
            left, right = records[i], records[j]
            ds, dt = left.minimum, right.minimum
            gram, left_shells = lattices[i]
            right_count = len(lattices[j][1][dt])
            left_count = len(left_shells[dt])
            first = first_signs(left.primitive, right.primitive)
            if ds == dt:
                equal += 1
                writer.writerow((p, "equal", i+1, j+1, ds, dt, left_count, right_count,
                                 "", "", "", "", "", *first))
                continue

            # Test *all* signed shortest vectors and all signed primitive
            # vectors at dt. The positive determinant certifies independence.
            witnesses = []
            for x, y in product(left_shells[ds], left_shells[dt]):
                det = ds*dt - inner(gram, x, y)**2
                if det <= 0 or det % (4*p):
                    raise ArithmeticError(f"invalid area at p={p}, type={i+1}, x={x}, y={y}")
                if det == 4*p:
                    witnesses.append((x, y))
            tie = left_count == right_count
            attained = bool(witnesses)
            frequencies[tie, attained] += 1
            witness_x, witness_y = ("", "")
            if attained:
                witness_x, witness_y = (" ".join(map(str, v)) for v in witnesses[0])
            writer.writerow((p, "unequal", i+1, j+1, ds, dt, left_count, right_count,
                             int(tie), int(attained), len(witnesses), witness_x, witness_y, *first))
    return output.getvalue(), frequencies, equal


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with minimum_ties.csv")
    args = parser.parse_args()
    result, frequencies, equal = table()
    if args.check:
        if result != (ROOT / "minimum_ties.csv").read_text(encoding="utf-8"):
            raise SystemExit("minimum_ties.csv differs from the exact enumeration")
        for tie, attained in product((True, False), repeat=2):
            print(f"A={tie}, B={attained}: {frequencies[tie, attained]}")
        print(f"Equal minima (separate): {equal}")
    else:
        sys.stdout.write(result)
