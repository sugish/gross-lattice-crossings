"""Independent exact check of the short-axis table in the recognition paper.

Run with Python 3.10+; an optional argument selects the manuscript TeX file.
No part of the submission's verification programs is imported.
"""

import re
import sys
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from pathlib import Path


from audit_paths import PAPER

DEFAULT_TEX = PAPER / "sharp-recognition.tex"
P = 4096
SMALL = tuple(product((-1, 0, 1), repeat=2))


def bezout(a, b):
    if b == 0:
        return a, 1, 0
    g, u, v = bezout(b, a % b)
    return g, v, u - (a // b) * v


def reduced_blocks():
    # Start from the determinant. The inequalities w <= a <= b imply
    # 3a^2 <= d, so scanning 1 <= a <= d is deliberately overcomplete.
    for d in range(3, 96):
        for a in range(1, d + 1):
            for w in range(a + 1):
                b, remainder = divmod(d + w*w, 4*a)
                if remainder == 0 and a <= b:
                    yield d, a, b, w


def candidate_margin(d, a):
    # Maximum possible numerator of 15e-4p+59 at p=P, with
    # |t| <= floor(d/2). For 15a <= d the envelope is nonincreasing.
    return 4*P*(15*a - d) + 15*(d//2)**2 + 59*d


def orbit_table(d, a, b, w):
    # Work directly on h=(v,u) modulo A Z^2. A basis of A Z^2
    # consists of (d/g,0) and (shift,g), where g=gcd(w,2b).
    g, i, j = bezout(w, 2*b)
    width, shift = d//g, 2*a*i + w*j

    def reduce_coset(x, y):
        q, y = divmod(y, g)
        return (x - q*shift) % width, y

    def q(x, y):
        return a*x*x + w*x*y + b*y*y

    def residue(x, y):
        return (-b*x*x + w*x*y - a*y*y) % d

    # Enumerate Aut(A), acting on the columns h by transpose.
    # A primitive column with Q <= b has |y| <= 1, since completing
    # the square gives Q >= 3b*y^2/4. If |y|=1 then a*x^2 <= w*|x|,
    # and if y=0 primitivity gives |x|=1. Thus SMALL contains all columns.
    aut = [(i, j, k, l) for (i, j), (k, l) in product(SMALL, repeat=2)
           if abs(i*l - j*k) == 1 and q(i, j) == a and q(k, l) == b
           and q(i+k, j+l) == a+b+w]
    assert aut
    # F(X,Y)=Q(Y,-X), so the same box contains the minimizers of F.
    directions = [(x, y) for x, y in SMALL if q(y, -x) == a]

    def lift_distance(x, y):
        lam = (w*y - 2*b*x, w*x - 2*a*y)
        residues = [(lam[0]*s + lam[1]*t) % d for s, t in directions]
        return min(min(r, d-r) for r in residues)

    cosets = set(product(range(width), range(g)))
    assert len(cosets) == d
    for x, y in cosets:
        assert reduce_coset(x+2*a, y+w) == reduce_coset(x+w, y+2*b) == (x, y)
    remaining = {v for v in cosets if gcd(residue(*v), d) == 1}
    n_units = len(remaining)
    table = defaultdict(list)
    while remaining:
        x, y = min(remaining)
        orbit = {reduce_coset(i*x + j*y, k*x + l*y) for i, j, k, l in aut}
        assert (x, y) in orbit and orbit <= remaining
        assert len({residue(*v) for v in orbit}) == 1
        assert len({lift_distance(*v) for v in orbit}) == 1
        table[residue(x, y)].append(lift_distance(x, y))
        remaining -= orbit
    return {r: sorted(values) for r, values in table.items()}, n_units


def read_table(tex):
    raw = tex.read_text(encoding="utf-8")
    table = raw.split(r"\label{tab:axis}", 1)[1].split(r"\end{tabular}", 1)[0]
    result = {}
    row = re.compile(r"^[ \t]*(\d+)\s*&\s*\\\(\((\d+),(\d+),(\d+)\)\\\)\s*&[ \t]*(.*?)(?:\\\\)?[ \t]*$", re.M)
    for d, a, b, w, cells in row.findall(table):
        key = tuple(map(int, (d, a, b, w)))
        assert key not in result
        cells = cells.replace(r"\(", "").replace(r"\)", "")
        counts = {}
        for cell in cells.split(","):
            m = re.fullmatch(r"\s*(\d+)(?:\^\{(\d+)\})?\s*", cell)
            assert m, cell
            r = int(m.group(1))
            assert r not in counts
            counts[r] = int(m.group(2) or 1)
        result[key] = counts
    assert result, "Manuscript table could not be parsed"
    return result


def main(tex):
    printed = read_table(tex)
    all_blocks = list(reduced_blocks())
    primitive = [k for k in all_blocks if gcd(gcd(k[1], k[2]), k[3]) == 1]
    candidates = [k for k in primitive if 15*k[1] > k[0] or candidate_margin(*k[:2]) > 0]
    excluded = sorted((candidate_margin(*k[:2]), k) for k in primitive if k not in candidates)
    computed = {}
    total_cosets = total_units = total_orbits = 0
    by_dr = defaultdict(list)
    for d, a, b, w in candidates:
        key = (d, a, b, w)
        table, unit_cosets = orbit_table(*key)
        computed[key] = {r: len(values) for r, values in table.items()}
        for r, distances in table.items():
            by_dr[d, r].extend((key, t) for t in distances)
        total_cosets += d
        total_units += unit_cosets
        total_orbits += sum(computed[key].values())
        print(f"{key}: " + " ".join(f"{r}^{len(table[r])}" for r in sorted(table)))
    assert computed == printed, "A triple, residue or multiplicity differs from the paper"
    assert (len(all_blocks), len(primitive), len(candidates)) == (120, 99, 16)
    assert (total_cosets, total_units, total_orbits, len(by_dr)) == (347, 206, 71, 69)
    multi = {key: sorted(t for _, t in values) for key, values in by_dr.items() if len(values) > 1}
    assert multi == {(15, 11): [1, 4], (15, 14): [2, 7]}
    print(f"All reduced blocks={len(all_blocks)}, primitive={len(primitive)}, candidates={len(candidates)}")
    print(f"Candidate cosets={total_cosets}, with unit residue={total_units}, orbits={total_orbits}")
    print(f"Distinct (d,r)={len(by_dr)}, multiplicity histogram={dict(Counter(map(len, by_dr.values())))}")
    print(f"Rows and multiplicities agree with {tex.name}; double-orbit lift distances={multi}")
    print(f"Largest excluded candidate-test numerator={excluded[-1][0]}, at {[k for x,k in excluded if x == excluded[-1][0]]}")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_TEX)
