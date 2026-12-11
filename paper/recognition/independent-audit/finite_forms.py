"""Construct even ternary Gram matrices of determinant 2p by weighted graphs.

Run python finite_forms.py, optionally with --limit N (exclusive prime bound)
and --output file.csv. No tables, number theory libraries or submission code
are used. The default CSV is written to generated/.

To each connected weighting of K4 attach its Laplacian, delete row and column
3, and call the resulting positive definite matrix M. Its determinant is the
sum of the products of edge weights over spanning trees. The three diagonals
of M are even iff the four weighted degrees are even. If det M = 2p for p
prime, the even Clifford correspondence gives a maximal order of B_{p,inf}.
Different edge weightings may describe the same lattice. finite_graph_types.py
separates the resulting types using only the minima of the seven nonzero
cosets modulo 2. Comparing their per-prime count with the Frobenius orbit
count of supersingular j-invariants certifies completeness.
"""

import argparse
import csv
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path

from audit_paths import GENERATED


EDGES = tuple(combinations(range(4), 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
EDGE_MASK = tuple((1 << u) | (1 << v) for u, v in EDGES)
PERMUTATIONS = tuple(
    tuple(EDGE_INDEX[tuple(sorted((sigma[u], sigma[v])))] for u, v in EDGES)
    for sigma in permutations(range(4))
)


def is_tree(indices):
    # Three different edges on four vertices fail to span exactly for a triangle.
    touched = 0
    for index in indices:
        touched |= EDGE_MASK[index]
    return touched == 15


def prime_flags(limit):
    prime = bytearray([1]) * limit
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit - 1) + 1):
        if prime[d]:
            prime[d*d::d] = bytes(len(range(d*d, limit, d)))
    return prime


def support_orders():
    # Relabel vertices first; weakly ordered weights cover all tie conventions.
    for size in range(3, 7):
        for edges in permutations(range(6), size):
            if any(tuple(perm[i] for i in edges) < edges for perm in PERMUTATIONS):
                continue
            trees = [triple for triple in combinations(range(size), 3)
                     if is_tree(edges[i] for i in triple)]
            if trees:
                yield edges, trees


def parity_patterns(edges):
    for bits in range(1, 1 << len(edges)):
        boundary = 0
        for i, edge in enumerate(edges):
            if bits & (1 << i):
                boundary ^= EDGE_MASK[edge]
        if not boundary:
            yield [(bits >> i) & 1 for i in range(len(edges))]
    # The all-even weighting gives determinant divisible by 8, never 2p.


def admissible_weights(edges, trees, parity, prime):
    max_det = 2 * (len(prime) - 1)
    size = len(edges)
    weights = [0] * size

    def visit(pos, minimum):
        # Fill the suffix with a common indeterminate z. The resulting
        # polynomial is a lower bound for any weakly increasing completion.
        coeff = [0, 0, 0, 0]
        for i, j, k in trees:
            if k < pos:
                coeff[0] += weights[i] * weights[j] * weights[k]
            elif j < pos:
                coeff[1] += weights[i] * weights[j]
            elif i < pos:
                coeff[2] += weights[i]
            else:
                coeff[3] += 1
        c0, c1, c2, c3 = coeff
        first = minimum + ((parity[pos] - minimum) % 2)
        if pos == size - 1:
            assert c1 > 0 and c2 == c3 == 0
            for z in range(first, (max_det-c0)//c1 + 1, 2):
                determinant = c0 + c1*z
                p, rem = divmod(determinant, 2)
                if not rem and prime[p]:
                    weights[pos] = z
                    yield p, tuple(weights)
            return
        z = first
        while ((c3*z+c2)*z+c1)*z+c0 <= max_det:
            weights[pos] = z
            yield from visit(pos+1, z)
            z += 2

    yield from visit(0, 1)


def canonical_weighting(weights):
    return min(tuple(weights[i] for i in perm) for perm in PERMUTATIONS)


def matrix_for(weights):
    e01, e02, e03, e12, e13, e23 = weights
    return (e01+e02+e03, e01+e12+e13, e02+e12+e23, -e01, -e02, -e12)


def determinant(matrix):
    a, b, c, u, v, w = matrix
    return a*b*c + 2*u*v*w - a*w*w - b*v*v - c*u*u


def write_matrices(limit, output):
    prime = prime_flags(limit)
    matrices = set()
    for edges, trees in support_orders():
        for parity in parity_patterns(edges):
            for p, positive in admissible_weights(edges, trees, parity, prime):
                weights = [0] * 6
                for edge, value in zip(edges, positive):
                    weights[edge] = value
                matrix = matrix_for(canonical_weighting(weights))
                assert all(n % 2 == 0 for n in matrix[:3])
                assert determinant(matrix) == 2*p
                matrices.add((p, *matrix))
    with output.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("p", "m11", "m22", "m33", "m12", "m13", "m23"))
        writer.writerows(sorted(matrices))
    print(f"p < {limit}: {len(matrices)} inequivalent weighted graphs, "
          f"{len({row[0] for row in matrices})} represented primes; {output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=4096)
    parser.add_argument("--output", type=Path, default=GENERATED / "finite_forms.csv")
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("the exclusive prime bound must be at least 3")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    write_matrices(args.limit, args.output)
