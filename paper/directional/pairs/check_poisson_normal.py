"""Finite checks for the weight-one columns of poisson-normal.md, Section 2.

From the repository root run
    python -B -O paper/directional/pairs/check_poisson_normal.py
Python 3.10+ standard library only.

Use every oriented primitive normal n in [-3,3]^r, r = 2, 3, 4,
excluding lines containing a sign vector. For each 3 <= N <= 20
test *all* sign columns c (both orientations). Weight one means
c annihilates the saturated plane n^perp intersect Z^r modulo N.
The paper passes from a previous congruence lattice to this plane
because the input orders are pairwise coprime.

We compare integer basis reduction with scalar multiples modulo N
and check every nonzero square difference, including a separate
coprime-product example. This does not test the asymptotic estimates.
"""

from itertools import product
from math import gcd, prod


def kernel_basis(n):
    """Unimodular row operations send n to (+/-1,0,...,0)."""
    rows = [tuple(int(i == j) for j in range(len(n))) for i in range(len(n))]
    values = list(n)
    for j in range(1, len(n)):
        while values[j]:
            q, r = divmod(values[0], values[j])
            values[0], values[j] = values[j], r
            rows[0], rows[j] = rows[j], tuple(
                a - q * b for a, b in zip(rows[0], rows[j])
            )
    if abs(values[0]) != 1:
        raise ValueError("normal must be primitive", n)
    return rows[1:]


def annihilators(rows, signs, order):
    return {c for c in signs if all(
        sum(a * b for a, b in zip(row, c)) % order == 0 for row in rows
    )}


def exhaustive():
    cases = columns = 0
    for r in (2, 3, 4):
        signs = list(product((-1, 1), repeat=r))
        for n in product(range(-3, 4), repeat=r):
            if gcd(*n) != 1 or all(abs(a) == 1 for a in n):
                continue
            rows = kernel_basis(n)
            deltas = {abs(a*a - b*b) for a in n for b in n if a*a != b*b}
            if not deltas:
                raise ArithmeticError("missing square difference", n)
            for order in range(3, 21):
                cases += 1
                good = annihilators(rows, signs, order)
                # Independent computation in the residue module.
                line = {tuple(t * a % order for a in n) for t in range(order)}
                direct = {c for c in signs if tuple(a % order for a in c) in line}
                if good != direct or len(good) not in (0, 2):
                    raise ArithmeticError("annihilator", n, order, good, direct)
                if good and any(d % order for d in deltas):
                    raise ArithmeticError("square obstruction", n, order)
                columns += len(good)
    if (cases, columns) != (45612, 1680):
        raise ArithmeticError("unexpected totals", cases, columns)
    print(f"{cases} normal/order pairs, {columns} weight-one columns")


def prefix_example():
    # W is generated over Z by (11,-1). A previous column (1,1)
    # at order 7 cuts it down to 7W since 11-1 is a unit modulo 7.
    rows = [(11, -1)]
    previous = [(77, -7)]
    signs = list(product((-1, 1), repeat=2))
    orders = (3, 4, 5, 8)
    delta = 11**2 - 1
    for order in orders:
        if annihilators(previous, signs, order) != annihilators(rows, signs, order):
            raise ArithmeticError("saturation at a coprime order", order)
    if len(annihilators(previous, signs, 7)) != 4 or annihilators(rows, signs, 7):
        raise ArithmeticError("noncoprime control")
    # Order 8 divides delta but admits no sign: 11 is not +/-1 mod 8.
    possible = [q for q in orders if annihilators(rows, signs, q)]
    if possible != [3, 4, 5] or delta % 8:
        raise ArithmeticError("divisibility is only necessary", possible)
    if any(gcd(a, b) != 1 for a in possible for b in possible if a < b):
        raise ArithmeticError("coprimality")
    # Exact version of Q^count <= product <= |delta| when all q >= Q.
    if delta % prod(possible) or min(possible)**len(possible) > prod(possible):
        raise ArithmeticError("coprime divisor count", possible)
    print(f"orders {possible}, product {prod(possible)} divides {delta}, order 8 excluded")


if __name__ == "__main__":
    exhaustive()
    prefix_example()
