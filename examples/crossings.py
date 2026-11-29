"""Reproduce the first signed differences in the four Gross-lattice genera.

Run python examples/crossings.py --check, or omit --check to print the CSV.
Only the Python standard library is needed.
"""

import argparse
import csv
from dataclasses import dataclass
from io import StringIO
from itertools import combinations, product
import json
from math import gcd, isqrt
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
CUTOFF = 256
HEADER = (
    "p", "left", "right", "min_left", "min_right",
    "r_pos_n", "r_pos_diff", "r_neg_n", "r_neg_diff",
    "primitive_pos_n", "primitive_pos_diff", "primitive_neg_n", "primitive_neg_diff",
)


@dataclass
class Counts:
    minimum: int
    ordinary: list
    primitive: list


def counts(p, form):
    a, b, c, u, v, w = form
    discriminant = 4*a*b*c + u*v*w - a*u*u - b*v*v - c*w*w
    if discriminant != p or a <= 0 or 4*a*b <= w*w:
        raise ValueError(f"invalid Clifford input {form} at {p}")

    # G = adj(M), with M the doubled symmetric matrix of the input ternary
    # form. The last three entries below are its off-diagonal entries.
    xx, yy, zz = 4*b*c-u*u, 4*a*c-v*v, 4*a*b-w*w
    xy, zx, yz = u*v-2*c*w, w*u-2*b*v, v*w-2*a*u
    # G^-1 = M/(2p). Cauchy-Schwarz gives x_i^2 <= B*(G^-1)_ii.
    radii = [isqrt(CUTOFF * t // p) for t in (a, b, c)]
    ordinary = [0] * (CUTOFF+1)
    primitive = [0] * (CUTOFF+1)
    for x, y, z in product(*(range(-r, r+1) for r in radii)):
        n = xx*x*x + yy*y*y + zz*z*z + 2*(xy*x*y + zx*z*x + yz*y*z)
        if n <= CUTOFF:
            ordinary[n] += 1
            if gcd(x, y, z) == 1:
                primitive[n] += 1

    if ordinary[0] != 1 or primitive[0] != 0:
        raise ArithmeticError("incorrect constant coefficients")
    # Independently check that decomposition by lattice content recovers r(n).
    rebuilt = [0] * (CUTOFF+1)
    for n in range(1, CUTOFF+1):
        for k in range(1, isqrt(CUTOFF // n)+1):
            rebuilt[k*k*n] += primitive[n]
    if rebuilt[1:] != ordinary[1:]:
        raise ArithmeticError("square-content check failed")
    minimum = next(n for n in range(1, CUTOFF+1) if ordinary[n])
    return Counts(minimum, ordinary, primitive)


def first_signs(left, right):
    positive = negative = None
    for n in range(1, CUTOFF+1):
        diff = left[n] - right[n]
        if diff > 0 and positive is None:
            positive = (n, diff)
        if diff < 0 and negative is None:
            negative = (n, diff)
        if positive is not None and negative is not None:
            return (*positive, *negative)
    raise ValueError(f"both signs were not found by {CUTOFF}")


def table():
    catalogue = json.loads((ROOT / "orders.json").read_text(encoding="utf-8"))
    stream = StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(HEADER)
    for prime, forms in catalogue.items():
        p = int(prime)
        if p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            raise ValueError(f"composite discriminant {p}")
        records = [counts(p, q) for q in forms]
        # For p=11 mod 12 the ideal class number equals floor(p/12)+2.
        # Different representation counts certify pairwise different types.
        if p % 12 != 11 or len(records) != p//12+2:
            raise ValueError(f"unexpected class-number bound at {p}")
        for i, j in combinations(range(len(records)), 2):
            left, right = records[i], records[j]
            writer.writerow((p, i+1, j+1, left.minimum, right.minimum,
                             *first_signs(left.ordinary, right.ordinary),
                             *first_signs(left.primitive, right.primitive)))
    return stream.getvalue()


def check_families():
    # These six additional primes are outside the complete small-prime table.
    for p in (89, 101, 131, 149, 179, 191):
        if p % 15 == 14:
            k = (p+1)//15
            forms = ((1, 4, k, 1, 0, 1), (1, 4, k+1, 4, 0, 1))
            shifts = (4, 49)
        else:
            if p % 15 != 11:
                raise ValueError(f"unexpected congruence class at {p}")
            k = (p+4)//15
            forms = ((1, 4, k, 0, 1, 1), (1, 4, k, 2, 0, 1))
            shifts = (1, 16)
        first, second = counts(p, forms[0]), counts(p, forms[1])
        expected = ((4*p+shifts[0])//15, 2, (4*p+shifts[1])//15, -2)
        observed = (first_signs(first.ordinary, second.ordinary),
                    first_signs(first.primitive, second.primitive))
        if observed != (expected, expected):
            raise ArithmeticError(f"crossing prediction failed at {p}: {observed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with crossings.csv")
    args = parser.parse_args()
    output = table()
    if args.check:
        if output != (ROOT / "crossings.csv").read_text(encoding="utf-8"):
            raise SystemExit("crossings.csv differs from the exact enumeration")
        check_families()
        print(f"Verified {len(output.splitlines())-1} pairs through n={CUTOFF} and "
              "the two crossing formulas at six additional primes.")
    else:
        sys.stdout.write(output)


if __name__ == "__main__":
    main()
