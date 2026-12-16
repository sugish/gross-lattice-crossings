"""Unequal-minimum delays for all types at primes below 4096.

Python 3.9+ and the standard library. Read only the prime, ID and even
matrix entries from the recognition audit. All shells and first excesses
are computed afresh. See unequal-examples.md for the identities tested.
"""

import argparse
import csv
import gzip
import hashlib
from collections import Counter, namedtuple
from itertools import combinations, groupby
from math import gcd, isqrt
from pathlib import Path

TYPES = (Path(__file__).resolve().parents[2] / "recognition" / "independent-audit"
         / "results" / "type-signatures.csv.gz")
SHA256 = "845472a25ce6c1cb03d2184032188e650feb8e7dae55dbb82405388e27c55095"
Type = namedtuple("Type", "id matrix shells norms")


def check(test, detail):
    if not test:
        raise ValueError(detail)


def reps(p, row, i):
    """One primitive representative per norm below p, up to sign."""
    check(int(row["type_id"]) == i, (p, i, "type numbering"))
    matrix = tuple(int(row["m"+ij]) for ij in ("11", "22", "33", "12", "13", "23"))
    a, b, c, d, e, f = matrix
    A, B, C = a*b-d*d, d*f-b*e, d*e-a*f
    det = c*A + e*B + f*C
    check((a | b | c) % 2 == 0 and a > 0 and A > 0 and det == 2*p,
          (p, i, "even positive matrix", matrix))
    cap = p-1
    shells = {}
    # Complete the z square, then the y square. Keep the first nonzero
    # coordinate positive and require gcd 1. All endpoints are inclusive.
    for x in range(isqrt(a*cap//det)+1):
        u = isqrt(A*(a*cap-det*x*x)//det)
        for y in range(-((u-d*x)//a), (u+d*x)//a+1):
            if x == 0 and y < 0:
                continue
            D = det*(b*x*x - 2*d*x*y + a*y*y)
            j = B*x + C*y
            w = isqrt(A*cap-D)
            for z in range(-((w+j)//A), (w-j)//A+1):
                if (x == y == 0 and z <= 0) or gcd(x, y, z) != 1:
                    continue
                n, rem = divmod((A*z + j)**2 + D, A)
                check(rem == 0 and 0 < n < p and n not in shells,
                      (p, i, "unexpected shell", n))
                shells[n] = (x, y, z)
    return Type(i, matrix, shells, sorted(shells))


def first(x, y):
    for n in x.norms:
        if n not in y.shells:
            return n
    raise ValueError(("missing first excess", x, y))


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]


def plane(p, x, d, g):
    """Normal, saturation index, area parameter k and signed pairing."""
    a, b, c, h, i, j = x.matrix
    s, t, u = x.shells[d]
    v, w, z = x.shells[g]
    normal = (t*z-u*w, u*v-s*z, s*w-t*v)
    r = gcd(*normal)
    # For G = adj(M), adj(G) = 2p M.
    l, m, n = normal
    q = a*l*l+b*m*m+c*n*n+2*(h*l*m+i*l*n+j*m*n)
    check(r > 0 and q > 0 and q % (2*r*r) == 0, (p, x.id, normal))
    pairing = ((b*c-j*j)*s*v + (a*c-i*i)*t*w + (a*b-h*h)*u*z
               + (i*j-c*h)*(s*w+t*v) + (h*j-b*i)*(s*z+u*v)
               + (h*i-a*j)*(t*z+u*w))
    check(d*g-pairing**2 == 2*p*q, (p, x.id, "area"))
    return normal, r, q//2, pairing


def diagnose(p, x, y, h, counts):
    """Examine the two shortest X shells when both precede h."""
    d, g = x.norms[:2]
    s = y.norms[0]
    ident = (p, x.id, y.id)
    normal, rx, k, tx = plane(p, x, d, g)
    ynormal, ry, ky, ty = plane(p, y, d, g)
    check(rx == 1 and 4 <= k == ky and abs(tx) == abs(ty), (ident, "area or saturation", rx, k, ky))
    L = next(n for n in x.norms if dot(normal, x.shells[n]))
    check(abs(dot(normal, x.shells[L])) == 1 and L not in y.shells,
          (ident, "third vector", L))
    if ry == 1:
        check(h == L, (ident, h, L))
        branch = "off"
    else:
        check(dot(ynormal, y.shells[s]) == 0, (ident, "Y minimum outside"))
        if ry == 2:
            T = d+g-2*abs(ty)
        elif ry == 3:
            coeffs = [i for i in (-1, 1) if all((u-i*v) % 3 == 0
                      for u, v in zip(y.shells[g], y.shells[d]))]
            check(len(coeffs) == 1, (ident, "thirds"))
            T = d+g-2*coeffs[0]*ty
        else:
            raise ValueError((ident, "unanticipated saturation index", ry))
        check(T % (ry*ry) == 0, (ident, T, "divisibility"))
        if s < d:
            check(T == ry*ry*s, (ident, T, "Y minimum"))
        check(h == min(L, T) and L != T, (ident, h, L, T))
        if T < p:
            check(T in x.shells and T not in y.shells, (ident, "lost primitive", T))
        branch = "off" if L < T else "plane"
    counts[k, ry, branch] += 1
    return g, abs(tx), k, ry, L


def compare(peak, item, scale):
    """Keep all exact ties for h or h/p^(3/4) by cross multiplication."""
    p, _, _, _, _, h = item
    if peak:
        q, _, _, _, _, j = peak[0]
        diff = h**4*q**3-j**4*p**3 if scale else h-j
        if diff < 0:
            return
        if diff > 0:
            peak.clear()
    peak.append(item)


def run(path):
    check(hashlib.sha256(path.read_bytes()).hexdigest() == SHA256, "input hash")
    expected = [p for p in range(2, 4096) if all(p % q for q in range(2, isqrt(p)+1))]
    seen, total, ordered = [], 0, 0
    prefixes, unequal, both = Counter(), Counter(), Counter()
    equal = 0
    largest, peak, witness = [], [], None
    with gzip.open(path, "rt", encoding="ascii", newline="") as stream:
        for p, rows in groupby(csv.DictReader(stream), key=lambda row: int(row["p"])):
            seen.append(p)
            types = [reps(p, row, i) for i, row in enumerate(rows, 1)]
            total += len(types)
            if len(types) == 1:
                continue
            mins = Counter(x.norms[0] for x in types)
            shared = Counter(n for x in types for n in x.norms)
            E = B = pairs = 0
            for x, y in combinations(types, 2):
                pairs += 2
                if x.norms[0] < y.norms[0]:
                    x, y = y, x
                d, s = x.norms[0], y.norms[0]
                h, hrev = first(x, y), first(y, x)
                if d == s:
                    check(h > d and hrev > d, (p, x.id, y.id, "equal"))
                    B += 2
                    if x.norms.index(h) >= 2:
                        diagnose(p, x, y, h, both)
                    if y.norms.index(hrev) >= 2:
                        diagnose(p, y, x, hrev, both)
                    continue
                check(hrev == s and h >= d, (p, x.id, y.id, "unequal"))
                item = (p, x.id, y.id, d, s, h)
                compare(peak, item, True)
                if h == d:
                    continue
                E += 1
                length = x.norms.index(h)
                prefixes[length] += 1
                if length >= 2:
                    extra = diagnose(p, x, y, h, unequal)
                    if (p, x.id, y.id) == (883, 22, 18):
                        witness = (item, extra, x, y)
                compare(largest, item, False)
            check(pairs == len(types)*(len(types)-1), (p, "pair count"))
            check(E == sum(v*(shared[m]-v) for m, v in mins.items()), (p, "E"))
            check(B == sum(v*(v-1) for v in mins.values()), (p, "B"))
            ordered += pairs
            equal += B
    check(seen == expected, "prime coverage")
    coverage = len(seen), total, ordered
    print("Primes, types, ordered pairs", *coverage)
    print("E, B", sum(prefixes.values()), equal)
    print("X prefix lengths on E", sorted(prefixes.items()))
    print("event k r off plane")
    for event, tab in (("E", unequal), ("B", both)):
        for k, r in sorted({(k, r) for k, r, _ in tab}):
            print(event, k, r, tab[k, r, "off"], tab[k, r, "plane"])
    print("Largest h_X on E", largest[0][-1], sorted((p, i, j) for p, i, j, *_ in largest))
    print("Scaled maximum over unequal minima (p, X, Y, d_X, d_Y, h_X)", peak)
    check(witness is not None, "missing 883 witness")
    item, extra, x, y = witness
    print("Plane at (883, 22, 18) (g, |t|, k, r, L)", extra)
    for lattice in (x, y):
        print(lattice.id, lattice.matrix, "shells below 260",
              [(n, lattice.shells[n]) for n in lattice.norms if n < 260])

    # Compare independent observations with the regression targets last.
    check(coverage == (564, 50682, 6228362), coverage)
    check((sum(prefixes.values()), equal) == (49241, 69810), "event totals")
    check(prefixes == {1: 46248, 2: 2948, 3: 45}, prefixes)
    for counts, expected in ((unequal, {(4, 2): (68, 1319), (6, 1): (7, 0),
                                      (8, 2): (588, 177), (9, 3): (677, 34),
                                      (10, 1): (92, 0), (12, 1): (23, 0),
                                      (12, 2): (8, 0)}),
                             (both, {(4, 2): (116, 513), (6, 1): (4110, 0),
                                     (10, 1): (341, 0), (12, 1): (5, 0)})):
        observed = {(k, r): (counts[k, r, "off"], counts[k, r, "plane"])
                    for k, r, _ in counts}
        check(observed == expected, observed)
    check(peak == [item] == [(883, 22, 18, 71, 67, 259)], "scaled maximum")
    check(extra == (199, 1, 4, 2, 259), extra)
    check(largest[0][-1] == 671 and Counter(row[0] for row in largest) == {4057: 4, 4079: 4},
          "absolute maximum")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--types", type=Path, default=TYPES)
    run(parser.parse_args().types)
