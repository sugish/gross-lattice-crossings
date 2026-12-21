"""Exact finite checks for the fixed-maximum Frobenius tail.

Run python -B -O paper/directional/pairs/check_frobenius_tail.py [--table].
Python >= 3.10, standard library only. No files or network required.

A sample is an ORDERED tuple (a_1,...,a_n,q) with 1 <= a_i <= q
and joint gcd one. Repeated maxima are allowed. With all coefficients
strictly positive, let f be the last missing integer and put
S = Z^n = f^n/(q prod(a_i)). All comparisons below are exact.

The census computes C_n(q) = sup_{s>0} s Pr(S>s) and E[S]. Separate
tests count both witness branches in dyadic boxes, check the divisor
construction in the lower bound and test disjoint short directions,
independent pairs and the exceptional part of the critical moment.
These finite checks give no asymptotic claim.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def jordan(q, n):
    """Number of primitive n-tuples mod q. In particular J_1 is phi."""
    value = q**n
    p = 2
    while p <= q:
        if q % p == 0:
            value -= value // p**n
            while q % p == 0:
                q //= p
        p += 1
    return value


def wedge_gcd(q, a, b):
    return gcd(q, *(a[i]*b[j] - a[j]*b[i]
                    for i, j in combinations(range(len(a)), 2)))


def last_missing(a, q):
    """Positive-coefficient recurrence, independent of a shortest-path solver.

    Start at sum(a)+q. A run of min(a) consecutive hits suffices, since
    we may then add min(a). The safety bound follows by reaching every
    residue mod min(a) in at most min(a)-1 additions (a simple path).
    """
    base = sum(a) + q
    m = min(a)
    coins = set(a) | {q}
    hits = [True]
    run = 1
    for j in range(1, (m-1)*max(coins) + m + 1):
        if run == m:
            return base + j - m - 1
        hits.append(any(x <= j and hits[j-x] for x in coins))
        run = run + 1 if hits[-1] else 0
    raise ArithmeticError(("no complete run", a, q))


def check_direction(a, q, f):
    """Compute D by testing all nonzero multipliers and the zero coset."""
    n = len(a)
    # The smallest nonzero vector of q Z^n has weighted length q/max(a).
    D = Fraction(q, max(a))
    for t in range(1, q):
        offsets = [min(t*x % q, -t*x % q) for x in a]
        check(any(offsets), "zero relation", a, q, t)
        D = min(D, max(Fraction(r, x) for r, x in zip(offsets, a)))
    check(q <= 3*f*D and f*D <= 200*n*(n+2)*q, "fD", a, q, f, D)
    check(q <= prod(f//x for x in a), "positive representatives", a, q)
    check(f <= (n+1)*q*min(a), "cutoff", a, q, f)


def profile(hist):
    """Supremum via left limits. Integrate the strict tail independently."""
    count = left = hist.total()
    best = area = prev = 0
    for s, mult in sorted(hist.items()):
        # On [prev, s), Pr(S > x) is left/count. At s the mass drops.
        best = max(best, s*left)
        area += (s-prev)*left
        left -= mult
        prev = s
    moment = sum(s*mult for s, mult in hist.items())
    check(not left and area == moment and count <= best <= moment,
          "tail integration", count, best, area, moment)
    return best/count, moment/count


def axis_sum(n, q):
    """Parameterize the exceptional tuples again, reducing f by the common h.

    Compute both their exact sum of Z^n and the lower contribution from
    the one-coordinate gap h*z. Check the harmonic sum by inversion.
    """
    r = n-1
    count = exact = lower = 0
    for k in range(1, q+1):
        if k**3 > q or q % k:
            continue
        h = q//k
        zs = [z for z in range(1, q+1) if gcd(z, h) == 1]
        harmonic = 0
        for x in product(range(1, k+1), repeat=r):
            if gcd(*x, k) > 1:
                continue
            harmonic += Fraction(1, prod(x))
            for z in zs:
                f = last_missing(x+(z,), k)
                check(z <= f <= z+n*k*k, "reduced gap", x, z, k, f)
                count += n
                exact += Fraction(n*f**n, k*z*prod(x))
        # Inclusion-exclusion over the distinct primes dividing k.
        divisors = {1: 1}
        for p in range(2, k+1):
            if k % p == 0 and jordan(p, 1) == p-1:
                divisors.update({p*d: -mu for d, mu in divisors.items()})
        inverted = sum(mu*sum(Fraction(1, i) for i in range(d, k+1, d))**r
                       for d, mu in divisors.items())
        check(harmonic == inverted, "primitive harmonic sum", k, r)
        lower += n*harmonic*sum(z**r for z in zs)/k
    check(exact >= lower, "axis lower bound", n, q, exact, lower)
    return count, exact


def census(n, q):
    hist = Counter()
    cache = {}
    exceptions = axis = 0
    # Check the order h of each of three directions modulo Za + qZ^n.
    directions = [(1,) + (0,)*(n-1), (1,)*n, tuple(range(2, n+2))]
    orders = [Counter() for _ in directions]
    for a in product(range(1, q+1), repeat=n):
        if gcd(q, *a) != 1:
            continue
        key = tuple(sorted(a))
        if key not in cache:
            f = last_missing(key, q)
            check_direction(key, q, f)
            cache[key] = Fraction(f**n, q*prod(key))
        hist[cache[key]] += 1
        if n >= 3:
            hs = [gcd(q, *a[:i], *a[i+1:]) for i in range(n)]
            check(sum(h**3 >= q*q for h in hs) <= 1, "axis overlap", q, a)
            if max(hs)**3 >= q*q:
                exceptions += 1
                axis += cache[key]
        for direction, counts in zip(directions, orders):
            counts[q // wedge_gcd(q, a, direction)] += 1
    size = hist.total()
    check(size == jordan(q, n), "primitive count", q, n, size)
    check(orders[0] == orders[1] == orders[2], "direction law", q, n)
    for k in range(1, q+1):
        if q % k == 0:
            expected = k*jordan(q//k, 1)*jordan(k, n-1)
            check(orders[0][k] == expected, "direction multiplicity", q, n, k)
    weighted = sum(Fraction(c, h**n) for h, c in orders[0].items())
    check(weighted*q**(n-1) == size, "order identity", q, n, weighted)
    if n >= 3:
        check((exceptions, axis) == axis_sum(n, q), "exceptional moment", n, q)
    return size, *profile(hist)


def independent_pairs(n, q, S, T):
    """Compare actual triples (a,v,x) with their row-by-row lifts.

    Here v is primitive in M = Za + qZ^n, x in M is independent of v,
    and their maximum norms are at most S,T. Include both signs.
    """
    def box(U):
        return product(range(-U, U+1), repeat=n)

    direct = set()
    for a in product(range(1, q+1), repeat=n):
        if gcd(q, *a) != 1:
            continue
        residues = {tuple(t*y % q for y in a) for t in range(q)}

        def belongs(v):
            return tuple(y % q for y in v) in residues

        f = last_missing(a, q)
        xs = [x for x in box(T) if belongs(x)]
        for v in box(S):
            if not any(v) or not belongs(v):
                continue
            # Direct divisibility in M, without a formula for the order.
            if any(gcd(*v) % d == 0 and belongs(tuple(y//d for y in v))
                   for d in range(2, S+1)):
                continue
            ratios = [Fraction(0)] + [Fraction(y, z) for y, z in zip(v, a)]
            check(f*(max(ratios)-min(ratios)) >= q, "width", a, v, q)
            for x in xs:
                if wedge_gcd(0, v, x):
                    direct.add((a, v, x))

    lifted = set()
    for k in range(1, S+1):
        if q % k:
            continue
        m = q//k
        for u, s in product(range(m), range(q)):
            if gcd(u, m) != 1:
                continue
            d = gcd(s, k)
            rows = [(b, x) for b in range(-(S//k), S//k+1)
                    for x in range(-T, T+1) if (x-s*u*b) % (m*d) == 0]
            if any(b*y != c*x for (b, x), (c, y) in combinations(rows, 2)):
                check(len(rows)*q*d <= 18*S*T, "rectangle", k, u, s, len(rows))
            for choices in product(rows, repeat=n):
                b, x = zip(*choices)
                if gcd(*b) != 1 or not wedge_gcd(0, b, x):
                    continue
                lifts = [[u*y+m*j for j in range(k) if (s*(u*y+m*j)-z) % q == 0]
                         for y, z in choices]
                check(all(len(row) == d for row in lifts), "row lifts", b, x, k, s)
                for row in product(*lifts):
                    a = tuple((y-1) % q + 1 for y in row)
                    if gcd(q, *a) != 1 or wedge_gcd(q, a, b) != m:
                        continue
                    triple = (a, tuple(k*y for y in b), x)
                    check(triple not in lifted, "repeated lift", triple)
                    lifted.add(triple)
    check(lifted == direct, "pair census", n, q, len(direct), len(lifted))
    return len(direct)


def row_counts(q, J, t):
    """Each dyadic row stores counts of ALL (a,b) and of exact zeros.

    Here J = delta q^2. No nearest-integer or unique-witness convention.
    The integer endpoints include all ties, also when delta is large.
    """
    rows = []
    for j in range(q.bit_length()):
        total = zero = 0
        for a in range((q >> (j+1))+1, (q >> j)+1):
            u = t*a
            B = J*a//q
            total += (u+B)//q - (u-B-1)//q
            zero += (u % q == 0)
        rows.append((total, zero))
    return rows


def branches(n, q, J):
    """Count upper-bound witnesses in every ordered dyadic box.

    A_i = q/2^j_i, s = sum j_i, b = max j_i. Pick the first minimal
    row. In the zero branch discard the entirely zero relation, even
    on the larger space of tuples without the joint gcd condition.
    """
    data = [(gcd(t, q), row_counts(q, J, t)) for t in range(1, q)]
    weights = Counter(k for k, _ in data)
    for k, count in weights.items():
        check(count == jordan(q//k, 1), "multipliers", q, k, count)
    totals = Counter()
    for js in product(range(q.bit_length()), repeat=n):
        s = sum(js)
        b = max(js)
        ell = js.index(b)
        other = js[:ell] + js[ell+1:]
        nonzero = 0
        zero = Counter()
        for k, rows in data:
            total, exact = rows[b]
            rest = prod(rows[j][0] for j in other)
            nonzero += (total-exact)*rest
            count = exact*(rest - prod(rows[j][1] for j in other))
            if count:
                check(2**b <= k <= J and k*2**min(other) <= J,
                      "zero-row restrictions", q, J, js, k)
                check(2**s <= J*k**(n-2), "zero-row support", q, J, js, k)
                zero[k] += count
        # Each unrestricted other row contributes <= 10 delta q A_i.
        check(nonzero*2**(s+b) <= 2*10**(n-1)*J**n*q,
              "nonzero row", q, J, js, nonzero)
        for k, count in zero.items():
            check(count*2**s <= weights[k]*k*(10*J)**(n-1),
                  "zero row", q, J, js, k, count)
        totals[0] += nonzero
        totals.update(zero)
    return totals


def raw_branches(n, q, J):
    """Small independent oracle. Enumerate witnesses including b explicitly."""
    totals = Counter()
    for t in range(1, q):
        pairs = [(a, t*a-q*b)
                 for a in range(1, q+1)
                 for b in range(-J, q+J+1)
                 if q*abs(t*a-q*b) <= J*a]
        for rows in product(pairs, repeat=n):
            if any(h for _, h in rows):
                # Largest j satisfying 2^j a <= q, first row on ties.
                _, h = max(rows, key=lambda pair: (q//pair[0]).bit_length())
                totals[gcd(t, q) if h == 0 else 0] += 1
    return totals


def check_upper():
    tested = zero = nonzero = 0
    for n, q in [(2, 6), (3, 4), (3, 6), (3, 12), (3, 29), (4, 8), (4, 24)]:
        for J in sorted({1, 2, q//2, q, 2*q}):
            counts = branches(n, q, J)
            if q <= 6:
                check(counts == raw_branches(n, q, J), "raw counts", n, q, J)
            tested += 1
            nonzero += counts[0]
            zero += counts.total() - counts[0]
    check(zero and nonzero, "both branches")
    print("Witness tests, first row nonzero, first row zero:", tested, nonzero, zero)


def lower_boxes(n, q, W):
    """Check the base-eight lower construction at a single common threshold."""
    seen = set()
    used = Counter()
    r = n-1
    for k in range(1, q+1):
        if q % k or k*k < W**3 or k > W**2:
            continue
        v = q//k
        zs = [z for z in range(q//2+1, q+1) if gcd(z, v) == 1]
        check(len(zs) >= (k//2)*jordan(v, 1), "z count", q, k)
        B = 0
        while k*8**(B+1) <= W**n:
            B += 1
        for es in product(range(1, B+1), repeat=r):
            if sum(es) != B or 8**max(es) >= k:
                continue
            good = 0
            for xs in product(*(range(8**(e-1)+1, 8**e+1) for e in es)):
                if gcd(*xs, k) != 1:
                    continue
                good += 1
                prefix = tuple(v*x for x in xs)
                check(gcd(q, *prefix) == v and k*prod(xs) <= W**n,
                      "divisor recovery", q, k, xs)
                for z in zs:
                    a = prefix + (z,)
                    check(gcd(q, *a) == 1 and max(a) <= q and a not in seen,
                          "primitive or duplicate", q, a)
                    seen.add(a)
                    # A representation of v*z would need 0 < c_z < v.
                    check(all((c*z) % v for c in range(1, v)), "gap", a, v)
                    check((v*z)**n*(2*W)**n > q**n*prod(a), "tail", a, q)
                    used[k] += 1
            check(64*good >= 8**B, "primitive box", q, k, es, good)
    return dict(used)


def short_layers(n, q, scales):
    """Test disjoint octaves, including nonunit multipliers and composite q."""
    check(max(scales)**2 < q, "minor bound", q, scales)
    seen = set()
    layers = Counter()
    mass = sum(Fraction(jordan(q//k, 1)*jordan(k, n-1), k**(n-1))
               for k in range(1, q+1) if q % k == 0)
    check(mass*q**(n-1) == jordan(q, n), "mean lift density", q, n)
    for L in scales:
        for k in range(1, L+1):
            if q % k:
                continue
            g = q//k
            units = [(u, k*pow(u, -1, g)) for u in range(1, g) if gcd(u, g) == 1]
            N = L//k
            boxes = 0
            for b in product(range(1, N+1), repeat=n):
                if gcd(*b) != 1 or 8*k*max(b) <= L:
                    continue
                boxes += 1
                lifts = 0
                for c in product(range(k), repeat=n):
                    if wedge_gcd(k, c, b) != 1:
                        continue
                    lifts += 1
                    for u, t in units:
                        a = tuple((u*x + g*y - 1) % q + 1 for x, y in zip(b, c))
                        check(gcd(q, *a) == 1 and wedge_gcd(q, a, b) == g,
                              "lift recovery", q, L, a, k, b)
                        check(all((t*x-k*y) % q == 0 for x, y in zip(a, b)),
                              "short vector", q, a, t, k, b)
                        check(a not in seen, "overlap", a, q, L, k)
                        seen.add(a)
                        layers[L] += 1
                check(lifts == k*jordan(k, n-1), "lift count", k, b, lifts)
            check(16*boxes >= 3*N**n, "shell count", n, q, L, k, boxes)
    return dict(layers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="print every exact profile")
    table = parser.parse_args().table
    check(last_missing((4, 7), 9) == 30, "normalization")
    print("n q ordered C_n(q) E[Z^n]")
    for n, bound, expected in [(2, 36, 13343), (3, 24, 82583), (4, 12, 58079)]:
        total = 0
        for q in range(2, bound+1):
            size, C, moment = census(n, q)
            total += size
            if (n, q) == (2, 2):
                check((C, moment) == (4, Fraction(25, 6)), "left limit", C, moment)
            if table or q in (2, 6, 12, bound):
                print(n, q, size, C, moment)
        check(total == expected, "census", n, total)
        print(f"n={n}, q=2..{bound}: {total} primitive ordered samples")
    check_upper()
    for args in [(3, 384, 24), (3, 512, 64), (4, 128, 16)]:
        used = lower_boxes(*args)
        check(used, "empty family", args)
        print("Lower family (n,q,W), counts by k:", args, used)
    for n, q in [(2, 90), (3, 72)]:
        print("Critical layers (n,q), counts by L:", (n, q), short_layers(n, q, [1, 8]))
    for args in [(2, 12, 5, 4), (3, 6, 3, 3), (2, 4, 4, 3)]:
        print("Independent pairs (n,q,S,T), triples:", args, independent_pairs(*args))


if __name__ == "__main__":
    main()
