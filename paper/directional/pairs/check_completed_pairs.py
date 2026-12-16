"""Completion labels, actual Gross lattices and first primitive excesses.

Run python -B -O check_completed_pairs.py, optionally with --details.
From paper/directional/pairs this uses the sibling check_plane_layers.py
and paper/recognition/verify.py. Pass --paper PATH for a separate checkout.
Python 3.10+ and the standard library suffice. The last example constructs
eight types explicitly without attempting a census at that prime.

Detailed rows give the plane (d,u,e), label, even-matrix entries
(a,b,c,u',v',w) in recognition order, type ID, first off-plane norm,
and the census witness (representative entries, three change-of-basis
columns). Pair rows give both IDs, first positive and negative differences,
and the common integral bounds.
"""

import argparse
import importlib.util
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, gcd, isqrt
from pathlib import Path

from check_plane_layers import check, factors, labels


def prime(p):
    return p >= 2 and all(p % t for t in range(2, isqrt(p)+1))


def det(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def gram(p, entries):
    """Check the even matrix and return its adjugate in Gross coordinates."""
    a, b, c, u, v, w = entries
    M = ((2*a, w, v), (w, 2*b, u), (v, u, 2*c))
    check(a > 0 and 4*a*b > w*w and det(M) == 2*p, "even matrix", p, entries)
    h, j, l = u*v - 2*c*w, w*u - 2*b*v, v*w - 2*a*u
    return ((4*b*c-u*u, h, j), (h, 4*a*c-v*v, l), (j, l, 4*a*b-w*w))


def pairing(G, x, y):
    return sum(a*b*c for a, row in zip(x, G) for b, c in zip(row, y))


def plane_symmetries(d, u, e):
    """Inverse Gram bounds on both columns of every plane isometry."""
    J = ((d, u), (u, e))
    def shell(n):
        a, b = (isqrt(m*n // (d*e-u*u)) for m in (e, d))
        return [v for v in product(range(-a, a+1), range(-b, b+1))
                if pairing(J, v, v) == n]
    group = {(s, t) for s, t in product(shell(d), shell(e)) if pairing(J, s, t) == u}
    check(group == {((1, 0), (0, 1)), ((-1, 0), (0, -1))}, "automorphisms", J)


def completion(k, p, J, label):
    d, u, e = J
    x, y = ((v + k) % (2*k) - k for v in label)
    check((e+x*x) % (4*k) == (d+y*y) % (4*k) == (x*y-u) % (2*k) == 0,
          "congruences", k, J, label)
    M = ((e+x*x)//(4*k), (d+y*y)//(4*k), k, y, x, (x*y-u)//(2*k))
    G = gram(p, M)
    check((G[0][0], G[0][1], G[1][1]) == J, "plane recovered", k, J, label)
    return M, G


def signed_shells(k, p, J, M, G, cap):
    """Independent signed enumeration using the completed square (4).

    For v=(X,Y,Z), let A=2kX-xZ, B=2kY-yZ. Then
    4k^2 G[v] = J[A,B] + 4kp Z^2. Inverse binary Gram bounds at each
    fixed Z cover the full ellipsoid, including its boundary.
    """
    d, u, e = J
    _, _, _, y, x, _ = M
    counts = Counter()
    outside = []
    zmax = isqrt(k*cap // p)
    def coords(offset, radius):
        return range(-((radius-offset)//(2*k)), (offset+radius)//(2*k)+1)
    for Z in range(-zmax, zmax+1):
        rem = 4*k*k*cap - 4*k*p*Z*Z
        xs = coords(x*Z, isqrt(e*rem // (4*k*p)))
        ys = coords(y*Z, isqrt(d*rem // (4*k*p)))
        for X, Y in product(xs, ys):
            if gcd(X, Y, Z) != 1:
                continue
            A, B = 2*k*X - x*Z, 2*k*Y - y*Z
            n, r = divmod(d*A*A + 2*u*A*B + e*B*B + 4*k*p*Z*Z, 4*k*k)
            check(r == 0 and n == pairing(G, (X,Y,Z), (X,Y,Z)), "norm", M, X, Y, Z)
            if n <= cap:
                check(n > 0, "positivity", M)
                counts[n] += 1
                if Z:
                    outside.append((n, abs(Z)))
    check(counts and set(counts.values()) == {2}, "multiplicities", M)
    check(outside, "missing off-plane lift", M)
    first, height = min(outside)
    check(height == 1, "first off-plane layer", M, first)
    return counts, first


def isometry(p, representative, G):
    """Find columns U with det U = ±1 and U^t adj(M_rep) U = G."""
    R = gram(p, representative)
    lengths = [G[i][i] for i in range(3)]
    # R^-1 = M_rep/(2p). Enumerate every potential basis column.
    bounds = [isqrt(a*max(lengths) // p) for a in representative[:3]]
    vectors = defaultdict(list)
    for v in product(*(range(-a, a+1) for a in bounds)):
        n = pairing(R, v, v)
        if n in lengths:
            vectors[n].append(v)
    for cols in product(*(vectors[t] for t in lengths)):
        if abs(det(cols)) == 1 and all(pairing(R, cols[i], cols[j]) == G[i][j]
                                       for i, j in combinations(range(3), 2)):
            return cols
    raise ArithmeticError(("missing unimodular identification", p, representative, G))


def census(rec, p):
    """As in check_samples.py, distinct prefixes reach the full type number."""
    check(prime(p), "prime", p)
    cap = (4*p + 4)//15
    representatives = {}
    for M in rec.even_matrices(p):
        gram(p, M)
        bits = rec.shell_bits(p, M, cap)
        if bits not in representatives or M < representatives[bits]:
            representatives[bits] = M
    check(len(representatives) == rec.type_number(p), "coverage", p)
    # Type IDs here are one-based ranks of the chosen representative tuples.
    return {s: (i, m) for i, (m, s) in enumerate(sorted(
        (m, s) for s, m in representatives.items()), 1)}


def good_planes(k, p):
    """One orientation per strict plane. e < p/k forces d > 4k^2."""
    for d in range(4*k*k+1, isqrt(16*k*p//3)+1):
        for u in range(1, (d+1)//2):
            e, r = divmod(4*k*p+u*u, d)
            if r == 0 and d < e and k*e < p and 4*e < p:
                reps = labels(k, p, d, u, e)
                if reps:
                    yield (d, u, e), reps


def first_two(bits):
    d = (bits & -bits).bit_length()-1
    rest = bits & (bits-1)
    e = (rest & -rest).bit_length()-1
    return d, e


def census_groups(catalog, k, p):
    """Read potential layer-k planes back from the first two occupied shells."""
    groups = defaultdict(set)
    for bits, (number, _) in catalog.items():
        d, e = first_two(bits)
        if e < 0 or k*e >= p or 4*e >= p:
            continue
        square = d*e - 4*k*p
        if square > 0:
            u = isqrt(square)
            if u*u == square and 2*u < d:
                groups[d, u, e].add(number)
    return groups


def verify_plane(rec, p, k, J, reps, catalog, details):
    d, u, e = J
    m = 2**(len(factors(k))-1)
    check(0 < 2*u < d < e and k*e < p and 4*e < p and d*e-u*u == 4*k*p,
          "good plane", k, p, J)
    plane_symmetries(d, u, e)
    check(len(reps) == m, "label count", k, J)
    upper = (4*p+k*(d+e))//(4*k)
    cap = (4*p+4)//15 if catalog is not None else upper
    check(upper <= cap < p, "cutoff", k, p, J)
    shells, first_off = {}, {}
    for rank, label in enumerate(reps, 1):
        M, G = completion(k, p, J, label)
        counts, first = signed_shells(k, p, J, M, G, cap)
        bits = sum(1 << n for n in counts)
        check(bits == rec.shell_bits(p, M, cap), "second shell check", p, M)
        check(first_two(bits) == (d, e), "successive minima", M)
        if catalog is None:
            name, witness = rank, None
        else:
            name, matrix = catalog[bits]
            witness = (matrix, isometry(p, matrix, G))
        check(name not in shells, "repeated type", p, k, J)
        shells[name] = counts
        first_off[name] = first
        if details:
            print("type", p, k, J, label, M, name, "first_off", first, witness)
    check(len(set(first_off.values())) == m, "first off-plane ties", p, k, J)
    if u == 1 and (d+1) % (4*k) == (e+1) % (4*k) == 0:
        a, b = (d+1)//(4*k), (e+1)//(4*k)
        roots = [t for t in range(1, k) if (t*t-1) % (4*k) == 0]
        check(reps == [(t, t) for t in roots], "diagonal labels", p, k, J)
        check(list(first_off.values()) == [4*a*b+(a+b)*((t*t-1)//k) for t in roots],
              "explicit firsts", p, k, J)
    firsts = []
    for left, right in combinations(shells, 2):
        X, Y = shells[left], shells[right]
        plus, minus = min(X-Y), min(Y-X)
        check((plus, minus) == (first_off[left], first_off[right]),
              "partner independence", p, k, J, left, right)
        check(p <= k*min(plus, minus) and max(plus, minus) <= upper,
              "directional bounds", p, k, J, plus, minus)
        check(X[plus]-Y[plus] == 2 and X[minus]-Y[minus] == -2,
              "signed counts", p, k, J)
        firsts.extend((plus, minus))
        if details:
            print("pair", p, k, J, left, right, plus, minus, "bounds", p//k+1, upper)
    check(len(firsts) == 2*comb(m, 2), "ordered pairs", p, k, J)
    return set(shells), firsts


def verify_layer(rec, p, k, catalog, planes, details):
    groups = census_groups(catalog, k, p) if catalog is not None else None
    histogram = Counter()
    seen = set()
    firsts = []
    for J, reps in planes:
        ids, values = verify_plane(rec, p, k, J, reps, catalog, details)
        if groups is not None:
            check(groups.pop(J) == ids, "all completions", p, k, J)
        check(seen.isdisjoint(ids), "duplicate plane", p, k, J)
        seen.update(ids)
        d, u, e = J
        histogram[gcd(d, 2*u, e)] += 1
        firsts.extend(values)
    check(firsts and not groups, "missing plane", p, k, groups)
    print(p, k, len(catalog) if catalog is not None else "-", histogram[1],
          histogram[4], len(seen), len(firsts)//2, min(firsts), max(firsts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="matrices, IDs, bases and both firsts")
    here = Path(__file__).resolve()
    paper = here.parents[2]
    if not (paper / "recognition" / "verify.py").is_file():
        paper = here.parents[1] / "gross-lattice-crossings" / "paper"
    parser.add_argument("--paper", type=Path, default=paper,
                        help="path to the repository's paper directory")
    args = parser.parse_args()
    source = args.paper / "recognition" / "verify.py"
    spec = importlib.util.spec_from_file_location("recognition", source)
    rec = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rec)
    print("p k census planes_g1 planes_g4 types unordered_pairs min_first max_first")
    for p, ks in ((65537, (10, 12, 14, 15)), (120011, (30,))):
        catalog = census(rec, p)
        for k in ks:
            verify_layer(rec, p, k, catalog, good_planes(k, p), args.details)
    # A single plane with eight sign orbits. Records here use local label IDs.
    p, k, J = 39346847, 210, (177239, 1, 186479)
    check(prime(p), "prime", p)
    verify_layer(rec, p, k, None, [(J, labels(k, p, *J))], args.details)


if __name__ == "__main__":
    main()
