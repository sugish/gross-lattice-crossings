"""Finite exact checks of the cut weights in poisson-threshold.md.

From the repository root run
    python -B -O paper/directional/pairs/check_poisson_cuts.py
Only the Python 3.10+ standard library is needed.

We test the coefficient algebra from (4) to (5), the exponent comparison
in (6), the low-rank bound of Section 7 and an integer inequality.
The range is every 1 <= k <= r <= 8, every nondecreasing dimension
profile i <= D_i <= r and every suffix length u. The reported cut count
uses u > 0. We also check the empty suffix separately on every profile.

These are finite regression checks. The proof for unbounded ranks,
the lattice estimates, the limiting integrals and the transfer to
Gross planes are separate arguments in the paper.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, prod


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def coefficients(dimensions):
    """Solve the triangular equalities corresponding to (4).

    Set Y_0 = 0 and drop the additive errors. Each vector below represents
    Y_i in the formal variables Q_1, ..., Q_i. The factor on Q_i is
    1/(D_i-i+1), with the rest of the weight carried over from Y_{i-1}.
    """
    result = []
    for i, dimension in enumerate(dimensions, start=1):
        gap = dimension - i
        carry = Fraction(gap, gap + 1)
        result = [carry * term for term in result] + [1 - carry]
    return result


def check_profile(r, dimensions):
    k = len(dimensions)
    j = r - k
    gaps = [dimension - i for i, dimension in enumerate(dimensions, start=1)]
    terms = coefficients(dimensions)
    # In sum_i terms[i] Q_i, every increment Y_i - Y_{i-1} has weight one.
    for i, gap in enumerate(gaps):
        check(sum(terms[i:]) + gap * terms[i] == 1, "increment", r, dimensions, i + 1)

    for u in range(k + 1):
        # Use k-u as the slice start so that the empty suffix stays empty.
        weight = sum(terms[k-u:], Fraction(0))
        formula = 1 - prod(Fraction(g, g + 1) for g in gaps[k-u:])
        check(weight == formula, "suffix", r, dimensions, u)
        if u == 0:
            check(weight == 0, "empty", r, dimensions)
            continue

        baseline = Fraction(u, j + u)
        check(baseline <= weight <= 1, "comparison", r, dimensions, u)
        loss = r * baseline - u
        check(loss == Fraction(u * (k-u), j + u), "exact loss", r, dimensions, u)
        check(loss >= Fraction(u * (k-u), r), "branch bound", r, dimensions, u)
        if dimensions[-1] < r:
            check(weight >= Fraction(u, j - 1 + u), "proper span", r, dimensions, u)
        if dimensions[-1] <= k + 1:
            check(weight >= Fraction(u, u + 1), "low rank", r, dimensions, u)
        if dimensions[-1] == k:
            check(weight == 1, "full charge", r, dimensions, u)


def main():
    profiles = cuts = 0
    for r in range(1, 9):
        for k in range(1, r + 1):
            count = 0
            for dims in combinations_with_replacement(range(1, r + 1), k):
                if any(d < i for i, d in enumerate(dims, start=1)):
                    continue
                check_profile(r, dims)
                count += 1
            # The ballot number counts these profiles independently.
            check(count == comb(r+k, k) - comb(r+k, k-1), "profiles", r, k, count)
            profiles += count
            cuts += k * count
    check((profiles, cuts) == (6908, 42484), "totals", profiles, cuts)
    print(f"r <= 8, {profiles} dimension profiles, {cuts} nonempty cuts")
    print("Empty cuts and rational coefficient checks passed.")

    # Clear denominators after exponentiating the strict comparisons.
    check(13**13 > 2**10 * 3**3 * 10**10, "f(3/10) > log 2")
    print("Integer check passed for f(3/10) > log 2.")


if __name__ == "__main__":
    main()
