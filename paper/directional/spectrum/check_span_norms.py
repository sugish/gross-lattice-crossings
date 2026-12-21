"""Independently verify the packed quadratic norm witnesses from LawNormRows.

Use the full centering box for every reduced leading block. For every
pair of feasible leading coefficients at one unit residue, also check
the composed norm identity using exact rational arithmetic.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re

SOURCE = (Path(__file__).resolve().parents[3] / "lean" / "GrossCrossings" /
          "Directional" / "LawNormRows.lean")


def verify():
    text = SOURCE.read_text(encoding="utf-8-sig")
    body = text.split("private def normCerts", 1)[1].split("private def normRow", 1)[0]
    certs = [(int(s), int(t)) for s, t in re.findall(r"\((\d+),\s*(\d+)\)", body)]
    if len(certs) != 149:
        raise ValueError("certificate length", len(certs))
    points = defaultdict(dict)
    count = 0
    for k, b in product(range(1, 10), range(1, 76)):
        if b < k:
            continue
        for w in range(k+1):
            d = 4*k*b - w*w
            if not 3 <= d < 300:
                continue
            refs, digits = certs[d//2-1]
            for u, v in product(range(-79, 5), range(-13, 10)):
                if not 0 <= 2*(w*v-2*k*u) <= d or 2*abs(w*u-2*b*v) > d:
                    continue
                r = (w*u*v-k*u*u-b*v*v) % d
                if gcd(d, r) > 1:
                    continue
                t = (refs // 16**r) % 16
                code = (digits // 2048**k) % 2048
                x, y, z = code % 64, code // 64 % 2, code // 128
                if min(t, z) <= 0 or x*x + d*y*y != k*t*z*z:
                    raise ArithmeticError("invalid norm", d, r, k)
                points[d, r][k] = (Fraction(x, t*z), Fraction(y, t*z))
                count += 1
    pairs = set()
    for (d, r), row in points.items():
        for k, j in combinations(sorted(row), 2):
            x, y = row[k]
            u, v = row[j]
            den = x*x + d*y*y
            X, Y = (x*u + d*y*v)/den, (x*v-y*u)/den
            if k*(X*X + d*Y*Y) != j:
                raise ArithmeticError("invalid quotient", d, r, k, j)
            pairs.add((d, k, j))
    result = (count, sum(map(len, points.values())), len(pairs),
              len({d for d, _, _ in pairs}))
    if result != (28120, 16745, 317, 96):
        raise ArithmeticError("coverage", result)
    print("unit labels, distinct (d,r,k), distinct (d,k,j), mixed axes:", *result)


if __name__ == "__main__":
    verify()
