"""Verify all maximal-order pairs for every prime in [89, 101]."""

import argparse
import csv
from io import StringIO
from itertools import combinations
from math import gcd, isqrt
import sys

from crossings import HEADER, ROOT, counts, first_signs


# One-based row numbers are the type labels. The entries are (a,b,c,u,v,w)
# in the even Clifford construction documented in examples/README.md.
FORMS = {
    89: (
        (1, 1, 30, 1, 0, 1), (1, 2, 13, 0, 1, 1), (1, 3, 8, 2, 1, 0),
        (1, 4, 6, 1, 0, 1), (1, 4, 7, 4, 0, 1), (1, 5, 6, 5, 0, 1),
        (2, 3, 4, 0, 1, 1),
    ),
    97: (
        (1, 2, 14, 1, 0, 1), (2, 2, 7, 2, 0, 1), (1, 5, 6, -3, 1, 1),
        (2, 3, 5, 0, 1, 2), (2, 3, 5, 3, 0, 1),
    ),
    101: (
        (1, 1, 34, 1, 0, 1), (1, 2, 15, 2, 0, 1), (1, 2, 13, 1, 1, 0),
        (1, 3, 10, 3, 0, 1), (1, 3, 9, 2, 1, 0), (1, 4, 7, 0, 1, 1),
        (1, 4, 7, 2, 0, 1), (3, 3, 4, 3, 0, 2),
    ),
}


def quadratic_class_number(p):
    """Count reduced primitive positive binary forms of discriminant -4p."""
    total = 0
    for a in range(1, isqrt(4 * p // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b + 4*p, 4*a)
            if remainder or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (-b == a or a == c):
                continue
            total += 1
    return total


def rational_supersingular_j(p):
    """For p>3 a curve over F_p is supersingular exactly at trace zero."""
    characters = [-1] * p
    for y in range(1, p):
        characters[y*y % p] = 1
    characters[0] = 0
    fixed = []
    for j in range(p):
        if j == 0:
            a, b = 0, 1
        elif j == 1728 % p:
            a, b = 1, 0
        else:
            k = j * pow(1728-j, -1, p) % p
            a, b = 3*k, 2*k
        trace = -sum(characters[(x**3 + a*x + b) % p] for x in range(p))
        if trace == 0:
            fixed.append(j)
    return fixed


def table():
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow((*HEADER, "later_primitive", "maximizer"))
    summary = []
    primes = [p for p in range(89, 102) if all(p % d for d in range(2, isqrt(p)+1))]
    if primes != list(FORMS):
        raise ValueError("incomplete interval of primes")
    for p, forms in FORMS.items():
        ideal_classes = p // 12 + {1: 0, 5: 1}[p % 12]
        h = quadratic_class_number(p)
        fixed = rational_supersingular_j(p)
        types = len(forms)
        if 4*types != 2*ideal_classes + h or 2*types != ideal_classes + len(fixed):
            raise ValueError(f"inconsistent type count at {p}")
        records = [counts(p, form) for form in forms]
        rows = []
        for i, j in combinations(range(types), 2):
            left, right = records[i], records[j]
            ordinary = first_signs(left.ordinary, right.ordinary)
            primitive = first_signs(left.primitive, right.primitive)
            later = max(primitive[0], primitive[2])
            rows.append((p, i+1, j+1, left.minimum, right.minimum, *ordinary, *primitive, later))
        maximum = max(row[-1] for row in rows)
        for row in rows:
            writer.writerow((*row, int(row[-1] == maximum)))
        winners = [(row[1], row[2]) for row in rows if row[-1] == maximum]
        summary.append(f"p={p}: {types} types, {len(rows)} pairs, B={maximum}, maximizers {winners}")
    return output.getvalue(), summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the checked-in CSV")
    options = parser.parse_args()
    data, summaries = table()
    if options.check:
        if data != (ROOT / "extended_slow_pairs.csv").read_text(encoding="utf-8"):
            raise SystemExit("extended_slow_pairs.csv differs from the exact enumeration")
        print("\n".join(summaries))
    else:
        sys.stdout.write(data)
