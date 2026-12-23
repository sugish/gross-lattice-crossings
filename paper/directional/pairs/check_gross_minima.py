"""Check the six Gross lattices at p=59 from examples/orders.json.

Run python -B -O paper/directional/pairs/check_gross_minima.py.
Order labels and the Clifford certificate G=adj(M) are from
examples/README.md#certificates-for-the-orders. We use only the six
input forms. No computed shells or counts are imported.

Write d1,d2 for the first two successive squared lengths before scaling.
In three-minima.md and three-transfer.md Section 3 the corresponding
normalized lengths satisfy lambda_i^6 = d_i^3 / (2p)^2. In particular
(lambda_1 lambda_2^2)^2 = d1*d2^2 / (2p)^2. This is a finite test of
the observables on individual order types. It assigns no probabilities
to types and gives no test of the asymptotic error term.
"""

from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path


P = 59
D = (2*P)**2
E2, E3 = (0, 1, 0), (0, 0, 1)


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"expected {expected}, got {actual}")


def det(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def minima(form):
    a, b, c, u, v, w = form
    M = ((2*a, w, v), (w, 2*b, u), (v, u, 2*c))
    check(det(M), 2*P)
    check(a > 0 and 4*a*b > w*w, True)

    def norm(t):
        # det(M + t t^T) - det M = t^T adj(M) t.
        return det([[entry + x*y for entry, y in zip(row, t)]
                    for row, x in zip(M, t)]) - 2*P

    # Two independent witnesses give d2 <= B. Since M is positive
    # definite, G = 2p M^-1 >= (2p / tr M) I. Thus the sphere below
    # contains every vector of norm <= B, including all ties.
    B = max(norm(E2), norm(E3))
    radius_sq = B * (a+b+c) // P
    R = isqrt(radius_sq)
    shells = {}
    for t in product(range(-R, R+1), repeat=3):
        if gcd(*t) != 1 or sum(x*x for x in t) > radius_sq:
            continue
        n = norm(t)
        if n <= B:
            shells.setdefault(n, set()).add(t)

    # Dividing by content shortens a nonprimitive vector on its line.
    # Distinct primitive vectors modulo sign are on independent lines.
    lines = []
    for n in sorted(shells):
        signed = shells[n]
        check({tuple(-x for x in t) for t in signed}, signed)
        lines.extend((n, t) for t in sorted(signed) if t > (0, 0, 0))
    (s, first), (t, _) = lines[:2]
    companions = [z for n, z in lines[1:] if n == t]
    check(s < t, True)  # All six examples have a unique shortest line.
    raw = []
    for z in companions:
        twice = abs(norm(tuple(x+y for x, y in zip(first, z))) - s - t)
        check(twice <= s, True)
        check(4*s*t - twice**2, 16*P)  # Four times the Gram determinant.
        raw.append(Q(twice, s))
    # Type 1 has three distinct second lines even though all give 2/3.
    # The convention tests uniqueness of the lines, not of the raw value.
    if len(companions) > 1:
        check(raw, [Q(2, 3)] * 3)
    mark = raw[0] if len(companions) == 1 else Q(0)
    return s, t, first, companions, mark


def main():
    source = Path(__file__).resolve().parents[3] / "examples" / "orders.json"
    forms = json.loads(source.read_text(encoding="utf-8"))[str(P)]
    rows = [minima(form) for form in forms]
    expected = [
        (3, 79, 3, 0),  # Three second lines, so U=0 by the tie convention.
        (4, 59, 1, 0),  # A unique orthogonal pair on lambda_1 lambda_2^2=1.
        (7, 35, 1, Q(6, 7)),
        (12, 20, 1, Q(1, 3)),
        (15, 16, 1, Q(4, 15)),
        (15, 19, 1, Q(14, 15)),
    ]
    check([(s, t, len(z), U) for s, t, _, z, U in rows], expected)
    check([row[2:4] for row in rows[4:]], [(E3, [E2]), (E3, [(0, 1, 1)])])

    numbered = list(enumerate(rows, 1))
    for i, (s, t, _, z, U) in numbered:
        print(f"type {i}: d1={s} d2={t} second lines={len(z)} U={U} "
              f"(lambda1*lambda2^2)^2={Q(s*t*t, D)}")
    check([i for i, (s, t, *_) in numbered if s*t*t <= D], [2, 3, 4, 5, 6])
    check([i for i, (s, t, *_) in numbered if s*t*t == D], [2])
    for a, b, types in [(1, 1, [4, 5, 6]), (Q(3, 4), 1, [4]),
                        (Q(4, 5), Q(5, 6), [5])]:
        inside = [i for i, (s, t, *_) in numbered if s**3 <= D*a**6 and t**3 <= D*b**6]
        check(inside, types)
        print(f"lambda1 <= {a}, lambda2 <= {b}: types {inside}")


if __name__ == "__main__":
    main()
