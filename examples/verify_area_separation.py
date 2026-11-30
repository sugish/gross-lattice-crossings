"""Verify the fixed Gross lattice example using exact integer arithmetic."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt

from minimum_ties import cross, inner


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def certified_shells(p, form, bound):
    """Recover the Gross Gram matrix and enumerate every vector up to bound."""
    require(gcd(*form) == 1, "Clifford form has nontrivial content")
    a, b, c, u, v, w = form
    matrix = ((2*a, w, v), (w, 2*b, u), (v, u, 2*c))
    m1, m2, m3 = matrix
    gram = (cross(m2, m3), cross(m3, m1), cross(m1, m2))
    determinant = sum(k*h for k, h in zip(m1, gram[0]))
    require(determinant == 2*p, "incorrect Clifford form determinant")
    require(m1[0] > 0 and gram[2][2] > 0, "form fails Sylvester's criterion")
    for i, row in enumerate(matrix):
        for j, column in enumerate(zip(*gram)):
            expected = determinant if i == j else 0
            require(sum(k*h for k, h in zip(row, column)) == expected,
                    "incorrect Gross Gram matrix")

    # Cauchy-Schwarz gives x_i^2 <= bound * (gram^-1)_ii.
    radii = tuple(isqrt(bound * matrix[i][i] // determinant) for i in range(3))
    shells = defaultdict(list)
    represented = set()
    for x in product(*(range(-r, r+1) for r in radii)):
        norm = inner(gram, x, x)
        if 0 < norm <= bound:
            represented.add(norm)
            if gcd(*x) == 1:
                shells[norm].append(x)
    require(represented, "no nonzero vectors found below the bound")
    return gram, radii, min(represented), shells


def main():
    p, s, t = 163, 36, 39
    left_form = (2, 5, 5, -2, 2, 1)
    right_form = (2, 5, 5, -4, 1, 0)
    require(p > 1 and all(p % k for k in range(2, isqrt(p)+1)), "p is not prime")
    require(s < t <= p and 8*p <= s*t < 12*p, "incorrect minimum range")
    left_gram, left_radii, left_min, left = certified_shells(p, left_form, t)
    right_gram, right_radii, right_min, right = certified_shells(p, right_form, t)
    require((left_min, right_min) == (s, t), "incorrect first represented norms")
    require(len(left[t]) == len(right[t]) == 2, "incorrect signed counts at t")

    areas = Counter(s*t - inner(left_gram, x, y)**2 for x, y in product(left[s], left[t]))
    require(areas == {8*p: 4}, "unexpected signed area histogram")
    x, y = (0, 1, 0), (0, 0, 1)
    require(x in left[s] and y in left[t], "witness vectors missing from shells")
    dot = inner(left_gram, x, y)
    require(dot == 10 and s*t - dot**2 == 8*p, "incorrect witness area")

    gap4, gap8 = s*t - 4*p, s*t - 8*p
    floor4 = isqrt(gap4)
    require(floor4**2 < gap4 < (floor4+1)**2 and isqrt(gap8)**2 == gap8,
            "incorrect square test")

    print(f"p={p}, s={left_min}, t={right_min}, st={s*t}")
    print(f"Left Gram {left_gram}, coordinate radii {left_radii}")
    print(f"Right Gram {right_gram}, coordinate radii {right_radii}")
    print(f"Left primitive shells at {s} and {t}: {left[s]} and {left[t]}")
    print(f"Right primitive shell at {t}: {right[t]}")
    print(f"Signed primitive counts at {t}: left={len(left[t])}, right={len(right[t])}")
    print(f"Signed pairs: det=4p ({4*p}): {areas[4*p]}, det=8p ({8*p}): {areas[8*p]}")
    print(f"Witness x={x}, y={y}, inner product={dot}, determinant={s*t-dot**2}")
    print(f"st-4p={gap4} lies between {floor4}^2 and {floor4+1}^2; st-8p={gap8}={isqrt(gap8)}^2")
    print("A=true, B=false")


if __name__ == "__main__":
    main()
