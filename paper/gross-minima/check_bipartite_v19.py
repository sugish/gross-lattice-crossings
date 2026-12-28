"""Exact checks for the K_{a,a+1} contact configuration.

Run from the repository root with
    python paper/gross-minima/check_bipartite_v19.py

All matrix calculations use fractions. We compute the projected Gram
matrix from a reduced graph Laplacian, independently of the conjectured
closed formula. The short-line enumeration for a=2,3 is exhaustive.
This is a finite check, not a proof for arbitrary a.
"""

from fractions import Fraction as F
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def solve(matrix, rhs):
    """Solve a nonsingular rational system with several right-hand sides."""
    n = len(matrix)
    rows = [list(map(F, left + right)) for left, right in zip(matrix, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        check(pivot is not None, f"singular matrix at column {j}")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j and (scale := rows[i][j]):
                rows[i] = [v - scale * w for v, w in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def vertex_gram(a, cross):
    """Ground the final vertex. Use e_i - e_last as the lattice basis."""
    n = 2 * a
    lap = [[0] * n for _ in range(n)]
    for i, j in cross:
        lap[i][i] += 1
        if j < n:
            lap[j][j] += 1
            lap[i][j] -= 1
            lap[j][i] -= 1
    inverse = solve(lap, identity(n))
    # Normalize using the first cross edge, without assuming its resistance.
    i, j = cross[0]
    scale = inverse[i][i] + inverse[j][j] - 2 * inverse[i][j]
    check(scale == F(2, a + 1), f"unexpected cross resistance at a={a}")
    gram = [[v / scale for v in row] + [F(0)] for row in inverse]
    gram.append([F(0)] * (n + 1))

    # Compare all entries with the polarized quadratic form on the
    # sum-zero lattice, in the same basis with the final coordinate deleted.
    for i, j in product(range(n), repeat=2):
        weight = a if i < a else a + 1
        entry = F((i == j) * weight + a + 1 - (i < a and j < a), 2 * a)
        check(gram[i][j] == entry, f"quadratic form mismatch at {(a, i, j)}")
    return gram


def contact_gram(gram, edges, others):
    """Frobenius products of the symmetric edge tensors vv^t."""
    def entry(i, j, k, l):
        return (gram[i][k] - gram[i][l] - gram[j][k] + gram[j][l]) ** 2

    return [[entry(i, j, k, l) for k, l in others] for i, j in edges]


def verify_projection(a, gram, cross, extra):
    # Remove the component spanned by the cross-edge tensors via their
    # normal equations. No symmetry reduction or assumed block inverse.
    cc = contact_gram(gram, cross, cross)
    ce = contact_gram(gram, cross, extra)
    ee = contact_gram(gram, extra, extra)
    check(all(cc[i][i] == 1 for i in range(len(cross))), "cross contact")
    check(all(ee[i][i] == 1 for i in range(len(extra))), "internal contact")
    coeff = solve(cc, ce)
    for i, j in product(range(len(extra)), repeat=2):
        projection = sum(ce[k][i] * coeff[k][j] for k in range(len(cross)))
        residual = ee[i][j] - projection
        expected = F(a * (i == j) + 1, 2 * a)
        check(residual == expected, f"projected Gram mismatch at {(a, i, j)}")


def short_lines(a, gram, edges):
    """Enumerate nonzero vectors modulo sign without a primitivity filter."""
    # For w=(x,y) with sum x = -sum y = h, Cauchy gives BOTH
    # h^2 <= a ||x||^2 and h^2 <= (a+1) ||y||^2. Their average gives
    # Q(w) >= ||w||^2 / 4. Thus all coordinates lie in [-2,2].
    n = 2 * a + 1
    found = set()
    tested = 0
    for head in product(range(-2, 3), repeat=n - 1):
        w = head + (-sum(head),)
        if not 0 < sum(z * z for z in w) <= 4:
            continue
        if next(z for z in w if z) < 0:
            continue
        tested += 1
        q = sum(w[i] * w[j] * gram[i][j] for i, j in product(range(n), repeat=2))
        if q <= 1:
            check(q == 1, f"strictly shorter vector {w}")
            found.add(w)
    expected = {tuple((k == i) - (k == j) for k in range(n)) for i, j in edges}
    check(found == expected, f"short-line discrepancy at a={a}: {found ^ expected}")
    return f", tested={tested}, unit_lines={len(found)}, unexpected=0"


def main():
    for a in range(2, 9):
        cross = list(product(range(a), range(a, 2 * a + 1)))
        extra = list(combinations(range(a), 2))
        gram = vertex_gram(a, cross)
        verify_projection(a, gram, cross, extra)
        details = short_lines(a, gram, cross + extra) if a <= 3 else ""
        print(f"a={a}, cross={len(cross)}, internal={len(extra)}, "
              f"projected Gram=(I+J/{a})/2{details}")


if __name__ == "__main__":
    main()
