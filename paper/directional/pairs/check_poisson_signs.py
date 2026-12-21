"""Independent finite checks for poisson-signs.md and poisson-expansion.md.

Python 3.10+, standard library only. Run this file without arguments.
All calculations are exact. None of these finite checks proves a limit law.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt, perm, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def signs(n):
    """Sign classes represented by the row with first entry +1."""
    return [(1,) + v for v in product((1, -1), repeat=n - 1)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rank(rows):
    """Rational rank by division-free integer elimination."""
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            p = pivots[i]
            row = tuple(p[i]*x - row[i]*y for x, y in zip(row, p))
    return len(pivots)


def cube_sections(r):
    """All spans of subsets of the r-cube, up to no equivalences."""
    cube = signs(r)  # Each antipodal pair contributes the same line.
    seen = set()
    counts = Counter()
    for j in range(1, r + 1):
        for basis in combinations(cube, j):
            if rank(basis) != j:
                continue
            section = tuple(v for v in cube if rank(basis + (v,)) == j)
            if section in seen:
                continue
            seen.add(section)
            b = 2*len(section)
            check(b <= 2**j, section)
            # Do two row positions agree up to sign throughout this span?
            columns = list(zip(*section))
            repeats = any(abs(dot(a, c)) == len(section)
                          for a, c in combinations(columns, 2))
            if repeats:
                continue
            counts[j, b] += 1
            if j == r:
                check(b == 2**j, section)
            elif 8*b > 5*2**j:
                check(j == r-1 and 4*b == 3*2**j, section)
                check(any(all(sum(a*v[i] for a, i in zip(rel, idx)) == 0
                              for v in section)
                          for idx in combinations(range(r), 4)
                          for rel in signs(4)), section)
    check(counts[r, 2**r] == 1, counts)
    if r >= 4:
        check(counts[r-1, 3*2**(r-3)] == 8*comb(r, 4), counts)
    print(f"cube r={r}: {len(seen)} spans, (rank, size) without repeats {dict(counts)}")


def check_overlap():
    """One-column covariance and a surviving triangular mixed moment."""
    for r in range(2, 8):
        pairs = list(combinations(range(r), 2))
        samples = [tuple(v[i]*v[j] for i, j in pairs)
                   for v in product((1, -1), repeat=r)]
        columns = list(zip(*samples))
        check(all(sum(c) == 0 for c in columns), r)
        for i, a in enumerate(columns):
            for j, b in enumerate(columns):
                check(dot(a, b) == (len(samples) if i == j else 0), r, i, j)
        if r >= 3:
            tri = [pairs.index(p) for p in ((0, 1), (0, 2), (1, 2))]
            check(all(prod(v[i] for i in tri) == 1 for v in samples), r)
    print("overlaps r=2..7: covariance identity, triangle product identically one")


def check_four(m):
    """Count rank defects and modular resonances separately.

    A signed relation has even values in [-4,4] on every column.
    Among orders >=3, only 4 can divide a nonzero such value.
    """
    rows = signs(m)
    M = len(rows)
    counts = Counter()
    values = {v: tuple(dot(v, c) for c in signs(4))
              for v in product((1, -1), repeat=4)}
    for four in combinations(rows, 4):
        j = rank(four)
        check(j in (3, 4), four, j)
        counts[j] += 24
        rels = list(zip(*(values[v] for v in zip(*four))))
        exact = sum(not any(w) for w in rels)
        check(exact == 4-j, four, rels)
        # Put order 4 either in the normalized column or a free column.
        for a in (0, 1):
            extra = sum(abs(w[a]) == 4 and not any(w[:a]+w[a+1:]) for w in rels)
            check(extra <= 1, four, a)
            counts[a, "extra"] += 24*extra
            counts[a, "both"] += 24*extra*exact
    check(counts[3] == 3*M*(3**(m-1) - 2*M + 1), counts)
    check(counts[3]+counts[4] == perm(M, 4), counts)
    for a in (0, 1):
        check(counts[a, "extra"] == 6**(m-1) - 3*M, counts)
        check(counts[a, "both"] == 24*comb(M//2, 2), counts)
    print(f"m={m}: ordered quadruples {perm(M, 4)}, rank 3 {counts[3]}, "
          f"extra mod 4 {counts[0,'extra']}, both {counts[0,'both']}")


def representatives(n):
    """Points of exact order n, one from each pair modulo inversion."""
    for a, b in product(range(n), repeat=2):
        if gcd(a, b, n) == 1 and (a, b) < (-a % n, -b % n):
            yield (a, b)


def signed_sum(points, orders, row):
    K = prod(orders)
    return tuple(sum(s*t*(K//n) for s, t, n in zip(row, col, orders)) % K
                 for col in zip(*points))


def canonical(q, n):
    return min(q, tuple(-a % n for a in q))


def orbit(points, rows, K):
    ordered = sorted((canonical(q, K), row) for q, row in zip(points, rows))
    marks, labels = zip(*ordered)
    check(len(set(marks)) == len(rows), marks)
    overlaps = tuple(dot(a, b) for a, b in combinations(labels, 2))
    return marks, overlaps


def direct_orbits(orders):
    """Scan the full K-grid and act by all admissible scalar multipliers."""
    K = prod(orders)
    rows = list(product((1, -1), repeat=len(orders)))
    multipliers = {row: a for a in range(K) for row in rows
                   if all((a-s) % n == 0 for n, s in zip(orders, row))}
    check(len(multipliers) == len(rows), orders)
    done = bytearray(K*K)
    records = {}
    for i, j in product(range(K), repeat=2):
        if done[i*K+j] or gcd(i, j, K) > 1:
            continue
        raw = {row: (i*a % K, j*a % K) for row, a in multipliers.items()}
        for x, y in raw.values():
            check(not done[x*K+y], orders, x, y)
            done[x*K+y] = 1
        labels = signs(len(orders))
        marks, overlaps = orbit([raw[v] for v in labels], labels, K)
        records[marks] = overlaps
    check(sum(done) == len(records)*len(rows), orders)
    return records


def norm(H, i, j):
    a, b, c = H
    return a*i*i + 2*b*i*j + c*j*j


def direct_norm_table(H, D):
    """Scan one enclosing box, with no use of CRT or sign labels."""
    a, b, c = H
    det = a*c-b*b
    cap = (a+2*abs(b)+c)*(D//2)**2
    # H inverse bounds the coordinates of every vector of norm <= cap.
    X, Y = isqrt(c*cap//det), isqrt(a*cap//det)
    table = [cap+1]*(D*D)
    for i in range(-X, X+1):
        offset = (i % D)*D
        for j in range(-Y, Y+1):
            idx = offset + j % D
            table[idx] = min(table[idx], norm(H, i, j))
    check(max(table) <= cap, H, D)
    return table


def minimum(H, D, q):
    """Single coset by completing the square in the first coordinate."""
    a, b, c = H
    det = a*c-b*b
    x, y = (h % D for h in q)
    Y = isqrt(a*norm(H, x, y)//det)
    best = None
    for j in range((y+Y) % D-Y, Y+1, D):
        z = (a*x + b*j) % (a*D)
        v = min(z, a*D-z)**2 + det*j*j
        check(v % a == 0, H, q, j)
        if best is None or v < best:
            best = v
    return best//a


def first_four(orders, rows, points, D, scores):
    """Compare coordinate congruences with a direct equality in the torus."""
    ix = sorted(range(len(rows)), key=scores.__getitem__)
    if scores[ix[3]] == scores[ix[4]]:
        return "cutoff tie"
    labels = [rows[i] for i in ix[:4]]
    coordinates = [points[i] for i in ix[:4]]
    modular = False
    for c in signs(4):
        by_columns = all(dot(c, col) % n == 0 for n, col in zip(orders, zip(*labels)))
        by_points = all(dot(c, xy) % D == 0 for xy in zip(*coordinates))
        check(by_columns == by_points, labels, c, coordinates)
        modular |= by_points
    if rank(labels) == 3:
        check(modular, labels, points)
        return "exact"
    return "modular only" if modular else "neither"


def check_grid(orders, H):
    """Exhaustive product of primitive local choices, modulo local signs."""
    check(all(n >= 3 for n in orders)
          and all(gcd(n, m) == 1 for n, m in combinations(orders, 2)), orders)
    K = prod(orders)
    D = K if K % 2 == 0 else 2*K
    rows = signs(len(orders))
    M = len(rows)
    table = direct_norm_table(H, D)
    direct = direct_orbits(orders)
    size = len(direct)
    shifts = list(product((0, D//2), repeat=2))
    # On the area-one torus Z <= pi/4 iff 4*M*norm <= D^2*sqrt(det H).
    cap = isqrt(D**4*(H[0]*H[2]-H[1]**2))//(4*M)
    ties = 0
    moments = [0]*4
    selected = Counter()
    for points in product(*(representatives(n) for n in orders)):
        raw = [signed_sum(points, orders, v) for v in rows]
        marks, overlaps = orbit(raw, rows, K)
        check(direct.pop(marks) == overlaps, orders, points)
        for t in shifts:
            scores = []
            shifted = []
            for q in raw:
                w = tuple((a*(D//K)+b) % D for a, b in zip(q, t))
                shifted.append(w)
                score = minimum(H, D, w)
                check(score == table[D*w[0]+w[1]], orders, t, q)
                scores.append(score)
            if M > 4:
                selected[first_four(orders, rows, shifted, D, scores)] += 1
            ties += scores.count(min(scores)) > 1
            hits = sum(z <= cap for z in scores)
            for j in range(4):
                moments[j] += perm(hits, j+1)
    check(not direct, orders)
    print(f"orders={orders}, H={H}: {size} orbits x 4 shifts, "
          f"{4*M*size} minima, {ties} tied minima, factorial sums {moments}")
    if selected:
        print("  first four:", dict(sorted(selected.items())))
    if orders == (3, 4, 5, 7) and H == (2, 1, 3):
        check(selected == {"cutoff tie": 552, "exact": 5976,
                           "modular only": 2172, "neither": 18948}, selected)


def gross_shells(H, q, k, p, cap):
    """Direct ternary primitive shell counts in a completed Gross lattice."""
    d, u, e = H
    N = 2*k
    x, y = q
    f, g, h = -d*x-u*y, -u*x-e*y, norm(H, x, y)+4*k*p
    check(f % N == g % N == h % (N*N) == 0, H, q)
    f, g, h = f//N, g//N, h//(N*N)
    det = d*e*h + 2*u*f*g - d*g*g - e*f*f - h*u*u
    check(det == 4*p*p, H, q)
    shells = Counter()
    X, Y, Z = (isqrt(cap*t//det) for t in (e*h-g*g, d*h-f*f, d*e-u*u))
    for i, j, z in product(range(-X, X+1), range(-Y, Y+1), range(-Z, Z+1)):
        if gcd(i, j, z) != 1:
            continue
        n = norm(H, i, j) + 2*z*(f*i+g*j) + h*z*z
        if n <= cap:
            shells[n] += 1
    return shells


def check_gross(primes, p, H):
    """Content one, determinant 4kp. See layer-atoms.md, (2) and (3)."""
    d, u, e = H
    k = prod(primes)
    N = 2*k
    check(len(set(primes)) == len(primes) and p > N, primes)
    for n in (*primes, p):
        check(n > 2 and all(n % j for j in range(2, isqrt(n)+1)), n)
    check(gcd(d, 2*u, e) == 1 and 0 < 2*u < d < e and k*e < p, H)
    check(d*e-u*u == 4*k*p and gcd(d, N) == 1, H)
    # All solutions of (2). The second entry y is necessarily a unit.
    labels = set()
    for y in range(N):
        if (d+y*y) % (4*k):
            continue
        x = (u*pow(y, -1, N)) % N
        if (e+x*x) % (4*k) == 0:
            labels.add(canonical((x, y), N))
    q0 = min(labels)
    t = tuple(a % 2 for a in q0)
    local = [tuple(a*pow(N//n, -1, n) % n for a in q0) for n in primes]
    first = {}
    for row in signs(len(primes)):
        mark = signed_sum([t]+local, [2]+list(primes), (1,)+row)
        q = canonical(mark, N)
        value = minimum(H, N, q) + 4*k*p
        check(value % (N*N) == 0 and q not in first, q)
        first[q] = value//(N*N)
    check(labels == set(first), H)
    cap = max(first.values())
    shells = {q: gross_shells(H, q, k, p, cap) for q in labels}
    for a, b in combinations(sorted(labels), 2):
        check(min(shells[a]-shells[b]) == first[a]
              and min(shells[b]-shells[a]) == first[b], H, a, b)
    print(f"Gross k={k}, p={p}: {comb(len(labels), 2)} pairs, "
          f"first excesses {sorted(first.values())}")


def main():
    for r in range(1, 6):
        cube_sections(r)
    six = [v for v in signs(6) if sum(v) == 0]
    check(rank(six) == 5 and 2*len(six) == 20, six)  # 20/32 = 5/8.
    check_overlap()
    for m in range(3, 7):
        check_four(m)
    for orders, H in [((3, 5), (1, 0, 1)), ((3, 5, 7), (5, 2, 7)),
                      ((4, 9, 5), (3, -1, 4)), ((15, 7), (1, 0, 1)),
                      ((3, 4, 5, 7), (2, 1, 3))]:
        check_grid(orders, H)
    check_gross((3, 5, 7), 18864367, (88199, 29261, 99539))
    check_gross((3, 5, 7, 11), 22026228317, (10672199, 3555861, 10719939))
    check_gross((3, 5, 7, 11, 13), 48199254016217, (1803601799, 601180581, 1805423619))


if __name__ == "__main__":
    main()
