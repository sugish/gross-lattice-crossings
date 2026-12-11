"""Distinguish the even ternary lattices from finite_forms.py by seven cut norms.

For the reduced Laplacian M of a graph with nonnegative edge weights, write
x_3=0. Its squared norm is sum w_ij*(x_i-x_j)^2. For prescribed parities,
the sum of weights with differing endpoint parities is a lower bound, and
taking coordinates in {0,1} attains it. The seven values for nonzero
parity vectors are therefore intrinsic minima of cosets of 2L in L.
The GL(3,2) orbit of the seven labeled values is an isometry invariant.
A different invariant thus proves that two even lattices are not isometric.
No theorem asserting that this invariant always suffices is needed if the
number of distinct invariants reaches the independently counted type number.
"""

import argparse
import csv
from collections import defaultdict
from operator import itemgetter
from pathlib import Path


from audit_paths import GENERATED


def linear_actions():
    for x in range(1, 8):
        for y in range(1, 8):
            if y == x:
                continue
            for z in range(1, 8):
                if z in (x, y, x^y):
                    continue
                yield itemgetter(x-1, y-1, (x^y)-1, z-1,
                                 (x^z)-1, (y^z)-1, (x^y^z)-1)


def cut_norms(matrix):
    a, b, c, u, v, w = matrix
    assert min(-u, -v, -w, a+u+v, b+u+w, c+v+w) >= 0
    return (a, b, a+b+2*u, c, a+c+2*v, b+c+2*w, a+b+c+2*(u+v+w))


def check(source, counts, representatives):
    actions = list(linear_actions())
    assert len(actions) == 168
    by_prime = defaultdict(dict)
    graph_counts = defaultdict(int)
    with source.open(encoding="utf-8", newline="") as f:
        reader = csv.reader(f)
        header = next(reader)
        assert header == ["p", "m11", "m22", "m33", "m12", "m13", "m23"]
        for row in reader:
            p, *matrix = map(int, row)
            graph_counts[p] += 1
            values = cut_norms(matrix)
            canonical = min(action(values) for action in actions)
            by_prime[p].setdefault(canonical, matrix)

    with counts.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("p", "graphs", "unlabeled_cut_sets", "parity_invariants"))
        for p, lattices in sorted(by_prime.items()):
            permuted = {tuple(sorted(key)) for key in lattices}
            writer.writerow((p, graph_counts[p], len(permuted), len(lattices)))

    if representatives:
        with representatives.open("w", encoding="utf-8", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(("p", "m11", "m22", "m33", "m12", "m13", "m23"))
            for p, lattices in sorted(by_prime.items()):
                for key in sorted(lattices):
                    writer.writerow((p, *lattices[key]))
    print(f"{len(by_prime)} primes; {sum(graph_counts.values())} graphs; "
          f"{sum(map(len, by_prime.values()))} distinct parity invariants; "
          f"{sum(len(x)*(len(x)-1)//2 for x in by_prime.values())} unordered pairs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forms", type=Path, default=GENERATED / "finite_forms.csv")
    parser.add_argument("--counts", type=Path, default=GENERATED / "finite_graph_types.csv")
    parser.add_argument("--representatives", type=Path)
    options = parser.parse_args()
    check(options.forms, options.counts, options.representatives)
