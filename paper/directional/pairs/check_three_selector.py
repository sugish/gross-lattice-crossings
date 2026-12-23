"""All-radius mark selection on the six p=59 Gross lattices.

Run: python -B -O paper/directional/pairs/check_three_selector.py

Use equal weights on these six order types. This is a finite optimization
example, not the supersingular class law or an asymptotic experiment.
Each type gets a pair of nonzero numerators mod 3 and 5. Use the same first
mark for the order-3 prefix. Both assignments have the same convention as
check_three_marks.py. The lower base-26 digit belongs to the prime 3.

Three distinct, equally weighted scores at a closed ball centered at zero:
  order 3 alone: Y (one sign label)
  orders 3,5: Y/2 and 1_{Y=2} = (Y)_2/2 = 1_{Y>1}
All scores eventually equal 1, so the independent second moment at the
largest radius is 1. The largest shape weight is 1/6. For each score take
the supremum of the absolute difference between the selected and independent
averages over all radii. Minimize twice the sum of these three squared
suprema (one third times six), with *one* assignment shared by all radii.

Integer jump coordinate z means squared radius z/225 in the basis of the
Gross lattice, or z/(225 * 118^(2/3)) at covolume one. Indexing choices
from 0, this program searches all 3224^6 assignments by exact cover with
bounds. It also runs a direct 3^6 comparison without pruning.
"""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from json import loads
from pathlib import Path

N = 26 * 124
TYPES = 6
DEN = 15


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"expected {expected}, got {actual}")


def distances(form):
    """Return the least integral norm numerator for each class mod 15."""
    # The Clifford certificate in examples/README.md gives G = adj(M).
    a, b, c, u, v, w = form
    check(4*a*b*c + u*v*w - a*u*u - b*v*v - c*w*w, 59)
    check(a > 0 and 4*a*b > w*w, True)
    xx, yy, zz = 4*b*c-u*u, 4*a*c-v*v, 4*a*b-w*w
    yz, zx, xy = v*w-2*a*u, w*u-2*b*v, u*v-2*c*w

    def norm(i, j, k):
        return (xx*i*i + yy*j*j + zz*k*k +
                2*(yz*j*k + zx*k*i + xy*i*j))

    # Each residue has a centered representative with |coordinate| <= 7.
    # For any improving lift, its ith coordinate squared is at most
    # cap * (G^-1)_ii, where G^-1 = M / 118 and G = adj(M).
    cap = max(norm(*pt) for pt in product(range(-7, 8), repeat=3))
    widths = tuple(isqrt(cap*t // 59) for t in (a, b, c))
    table = {}
    shortest = cap
    for i, j, k in product(*(range(-d, d+1) for d in widths)):
        q = norm(i, j, k)
        if q:
            shortest = min(shortest, q)
        key = i % DEN, j % DEN, k % DEN
        table[key] = min(table.get(key, q), q)
    check(shortest, zz)  # The third basis vector is a shortest vector.
    check(len(table), DEN**3)
    return table


def grid(q):
    return [(i % q, i // q % q, i // (q*q)) for i in range(1, q**3)]


def choices(form):
    """Return every score jump and its integer index, with multiplicity."""
    table = distances(form)
    data = []
    for v, u in product(grid(5), grid(3)):
        pre = table[tuple(5*x for x in u)]
        a, b = sorted(table[tuple((5*x+s*3*y) % DEN for x, y in zip(u, v))]
                      for s in (-1, 1))
        data.append((pre, a, b))
    check(len(data), N)
    return data


def penalties(hist, size):
    """True discrepancy on sorted jumps is the largest slot cost.

    At a selected jump value z and slot i (zero based), compare the
    independent count just before z with i*N and the independent count
    through z with (i+1)*N. For ties the first and last slots give the
    exact one-sided errors. Between jumps the target CDF is monotone.
    """
    check(sum(hist.values()), N*size)
    before = 0
    tab = {}
    for value in sorted(hist):
        after = before + hist[value]
        tab[value] = [max(before-i*N, (i+1)*N-after, 0) for i in range(size)]
        before = after
    return tab


def tables(sets):
    # Do not collapse repeated jump triples in the independent law.
    rows = sum(sets, [])
    return (penalties(Counter(p for p, x, y in rows), TYPES),
            penalties(Counter(z for p, x, y in rows for z in (x, y)), 2*TYPES),
            penalties(Counter(y for p, x, y in rows), TYPES))


def errors(assignment, tables):
    ps = sorted(p for p, x, y in assignment)
    xy = sorted(z for p, x, y in assignment for z in (x, y))
    ys = sorted(y for p, x, y in assignment)
    return tuple(max(tab[z][i] for i, z in enumerate(vals))
                 for tab, vals in zip(tables, (ps, xy, ys)))


def lower(tab):
    # Each sorted slot must contain one of the possible jumps.
    return max(map(min, zip(*tab.values())))


def energy(d):
    # Prefix and complete-hit denominators 6*N, first-moment denominator 12*N.
    a, b, c = d
    return 4*a*a + b*b + 4*c*c


def objective(d):
    return Fraction(2 * energy(d), (2*TYPES*N)**2)


def solve(sets, tabs, seed, restrict=None):
    """Test every potentially improving assignment via its sorted slots.

    Each row covers a type and four slots (prefix, two label jumps, maximum).
    For any assignment we can order its ties, placing the first label jump
    before the second. Thus some exact cover represents that assignment.
    Assigned slot penalties are lower bounds for its sorted presentation.
    We may generate unsorted covers too, so evaluate a completed assignment
    afresh in sorted order. A pruned unsorted presentation cannot exclude
    a better assignment, whose sorted presentation would remain available.
    """
    best = seed
    top = energy(errors(selected(sets, best), tabs))
    lo = tuple(map(lower, tabs))
    hi = tuple(isqrt((top-energy(lo))//w + base*base)
               for w, base in zip((4, 1, 4), lo))
    # Bits 0..5 are types. The three groups of slots have sizes 6, 12, 6.
    possible = [{z: [(i+off, c) for i, c in enumerate(cs) if c <= d]
                 for z, cs in tab.items()}
                for tab, d, off in zip(tabs, hi, (6, 12, 24))]
    pt, qt, rt = possible
    columns = [[] for _ in range(30)]
    for typ, row in enumerate(sets):
        seen = set()
        for ix in range(N) if restrict is None else restrict[typ]:
            if row[ix] in seen:
                continue  # Equivalent choices only for optimization.
            seen.add(row[ix])
            p, x, y = row[ix]
            for (a,h), (b,i), (c,j), (d,k) in product(pt[p], qt[x], qt[y], rt[y]):
                bound = max(lo[0],h), max(lo[1],i,j), max(lo[2],k)
                if b >= c or energy(bound) >= top:
                    continue
                mask = (1 << typ) | (1 << a) | (1 << b) | (1 << c) | (1 << d)
                for col in (typ, a, b, c, d):
                    columns[col].append((mask, bound, typ, ix))

    assignment = [None]*TYPES

    def visit(left, bd):
        nonlocal best, top
        if not left:
            found = energy(errors(selected(sets, assignment), tabs))
            if found < top:
                best, top = tuple(assignment), found
            return
        rows = None
        for i, col in enumerate(columns):
            if not (left >> i) & 1:
                continue
            opts = []
            for mask, bound, typ, ix in col:
                if mask & left != mask:
                    continue
                val = tuple(map(max, bound, bd))
                if energy(val) < top:
                    opts.append((mask, val, typ, ix))
            if rows is None or len(opts) < len(rows):
                rows = opts
                if not rows:
                    return
        for mask, val, typ, ix in rows:
            assignment[typ] = ix
            visit(left ^ mask, val)

    visit((1 << 30)-1, lo)
    return best


def selected(sets, indices):
    return [row[i] for row, i in zip(sets, indices)]


def direct_cdfs(sets):
    """Independent check. Visit every jump of the full reference CDF."""
    all_choices = list(product(range(TYPES), range(N)))
    target = [sets[i][j] for i, j in all_choices]
    reference = []
    for events in ((p for p,x,y in target), (z for p,x,y in target for z in (x,y)),
                   (y for p,x,y in target)):
        hist = Counter(events)
        count = 0
        tab = []
        for z in sorted(hist):
            count += hist[z]
            tab.append((z, count))
        reference.append(tab)
    return reference


def direct(assignment, reference):
    p = sorted(a for a, _, _ in assignment)
    xy = sorted(z for _, x, y in assignment for z in (x, y))
    y = sorted(b for _, _, b in assignment)
    return tuple(max(abs(N * bisect_right(row, z) - cumulative)
                     for z, cumulative in tab)
                 for row, tab in zip((p, xy, y), reference))


def main():
    path = Path(__file__).resolve().parents[3] / "examples" / "orders.json"
    forms = loads(path.read_text(encoding="utf-8"))["59"]
    check(len(forms), TYPES)
    sets = list(map(choices, forms))
    tabs = tables(sets)
    ref = direct_cdfs(sets)
    axis = (8 + 26*24,) * TYPES  # (0,0,1) at each prime
    seed = (272, 13, 14, 949, 840, 818)  # Feasible upper bound only.
    best = solve(sets, tabs, seed)
    check(best, (867, 13, 1336, 1716, 1354, 1365))
    check(errors(selected(sets, best), tabs), (1488, 2672, 2000))
    print("p=59 6 equal type weights, jumps per score", tuple(map(len, ref)))
    print("assignments covered", N**TYPES)
    for label, indices in (("axis", axis), ("seed", seed), ("optimal", best)):
        d = errors(selected(sets, indices), tabs)
        check(d, direct(selected(sets, indices), ref))
        delta = [Fraction(a, b) for a, b in zip(d, (6*N, 12*N, 6*N))]
        print(label, indices, "sup errors", ",".join(map(str, delta)),
              "objective", objective(d))

    # A smaller search compares with literal enumeration, including all ties.
    options = list(zip(axis, seed, (9, 169, 974, 286, 1354, 1807)))
    check(all(len(set(opts)) == 3 for opts in options), True)
    values = []
    for js in product(*options):
        sample = selected(sets, js)
        actual = direct(sample, ref)
        check(errors(sample, tabs), actual)
        values.append(energy(actual))
    check(len(values), 729)
    optimum = min(values)
    limited = solve(sets, tabs, seed, options)
    check(energy(errors(selected(sets, limited), tabs)), optimum)
    check(energy(errors(selected(sets, best), tabs)) <= optimum, True)
    print("OK: all radii, complete 3^6 subsearch verified. Restricted objective",
          objective(errors(selected(sets, limited), tabs)))


if __name__ == "__main__":
    main()
