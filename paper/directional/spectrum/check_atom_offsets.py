"""Finite all-residue checks of B(p)-s*p = T^2/d at the five tail families.

Run python -B -O paper/directional/spectrum/check_atom_offsets.py.
Only the standard library is needed. No imports from the other checks,
saved profiles, prime samples or floating point computations are used.

The calculation is conditional on the atom in tail.md (x>20). Its external
signs rule out higher slopes. Here we test every possible axis at the same
slope and every unit class on the surviving axis, including excluded rows.
At fixed d, proof.md orders the first excesses by (m,|T|) for large p.
The final histogram counts residue classes once, even if directions tie.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import gcd, isqrt


# q mod 24, c=d/q, w with x=d/w^2, sample primes q
CASES = (
    (13, 3, 3, (61, 109, 157)),
    (17, 4, 2, (41, 89, 113)),
    (17, 7, 5, (89, 113, 137)),
    (19, 5, 5, (139, 163, 211, 283)),
    (23, 1, 5, (503, 599, 647, 719)),
)


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def possible_axes(d, w):
    """All candidate axes with 4m/D = (d+w^2)/(6d), before local signs."""
    for D in range(3, 300):
        m, rem = divmod(D*(d+w*w), 24*d)
        if not rem and 0 < 8*m < D:
            yield D, m
    for W in range(1, 7):
        D, rem = divmod(d*W*W, w*w)
        if not rem and D >= 300:
            b, rem = divmod(D+W*W, 24)
            if not rem and b >= 6 and gcd(6, b, W) == 1:
                yield D, b


def projections(d, k, w, b):
    """Complete the square 4km = dx^2 + (2ky-wx)^2; take one sign."""
    cap = (d-1)//8
    for x in range(isqrt(4*k*cap//d)+1):
        width = isqrt(4*k*cap-d*x*x)
        for y in range(-((width-w*x)//(2*k)), (width+w*x)//(2*k)+1):
            if x == 0 and y <= 0:
                continue
            m = b*x*x - w*x*y + k*y*y
            require(0 < m <= cap, "projection", d, k, w, b, x, y)
            yield x, y, m, gcd(x, y), isqrt(m*d*d//4)


def support(d, s, t, moves):
    """Explicit primitive lifts within |T| <= d*sqrt(m)/2.

    At layer m the common period in T is d times the largest j with
    j^2 dividing m (proof.md). This box contains a full period of every
    layer, hence also its first missing absolute value in either direction.
    """
    result = set()
    for x, y, m, g, bound in moves:
        offset = s*x+t*y
        for z in range(-((bound+offset)//d), (bound-offset)//d+1):
            if gcd(z, g) == 1:
                result.add((m, abs(offset+d*z)))
    return frozenset(result)


def profiles(d):
    """All reduced blocks and a rectangular transversal for the glue.

    Translation of (v,u) by the columns of [[2k,w],[w,2b]] preserves r
    and changes T by a multiple of d*gcd(x,y). Their first coordinates
    generate h Z. The translations fixing v have step d/h in u, by the
    determinant. Thus the box below covers all d classes exactly once.
    """
    rows = defaultdict(dict)
    for k in range(1, isqrt(d//3)+1):
        for w in range(k+1):
            b, rem = divmod(d+w*w, 4*k)
            if rem or b < k or gcd(k, w, b) != 1:
                continue
            moves = tuple(projections(d, k, w, b))
            h = gcd(2*k, w)
            for v in range(h):
                for u in range(d//h):
                    r = (-k*u*u + w*u*v - b*v*v) % d
                    if gcd(r, d) == 1:
                        key = support(d, w*u-2*b*v, w*v-2*k*u, moves)
                        rows[r].setdefault(key, set()).add((k, w, b))
    return rows


def top_directions(d, r, entries, w, b):
    """Use the first difference of each ordered pair. Keep multiplicities."""
    result = []
    for left, right in combinations(entries, 2):
        forward, reverse = left-right, right-left
        require(forward and reverse, "one-sided profiles", d, r)
        m, t = min(forward)
        n, u = min(reverse)
        if max(m, n) < b:
            continue
        for layer, root, src, other, dst in ((m, t, left, n, right),
                                            (n, u, right, m, left)):
            if layer < b:
                continue
            # At w=2,3 both directions have slope s. At w=5 the reverse
            # has w=1 and loses one layer (long-axis.md).
            back = (6, 1, b-1) if w == 5 else (6, w, b)
            require(layer == b and entries[src] == {(6, w, b)}
                    and other == back[2] and entries[dst] == {back},
                    "competing blocks", d, r, layer, entries[src], other, entries[dst])
            result.append(root)
    return result


def allowed(q, c, r):
    """Restriction to d of p=1 mod 24, e_q=+ and e_c=+ for c=5 or 7."""
    return ((r-1) % gcd(24, c) == 0 and pow(-6*r, (q-1)//2, q) == 1
            and (c not in (5, 7) or pow(-6*r, (c-1)//2, c) == 1))


def expected(q, c):
    """Histogram of maximizing T, each contributing T^2/(c*q)."""
    if c == 1:
        return Counter(range(1, (q+1)//2))
    if c == 4:
        return Counter(range(q+1, 2*q, 2))
    if c == 5:
        return Counter({5*t: 2 for t in range(1, (q+1)//2)})
    # c=3,7. The other centered root has magnitude |T-jq|, where
    # 2T=jq mod c. It loses precisely when 0 < jq < 2T < cq.
    return Counter((j*q+c*a)//2 for j in range(1, c)
                   for a in range(1, (c-j)*q//c+1) if (a-j) % 2 == 0)


def check(q, c, w):
    d = c*q
    b = (d+w*w)//24
    axes = set(possible_axes(d, w))
    require(d > 20*w*w and (d, b) in axes, "missing axis", q, c, w)
    # For x=q/5 an integral layer also occurs at D=q<300 and at
    # D=2q<300. Check that no such axis actually competes, in any class.
    for D, m in axes - {(d, b)}:
        require(D < 300, "extra long axis", q, c, w, D)
        for r, entries in profiles(D).items():
            for left, right in permutations(entries, 2):
                require(min(left-right)[0] < m, "short competitor", D, m, r)
    rows = profiles(d)
    histogram = Counter()
    units = directions = 0
    for r in range(1, d):
        if gcd(r, d) != 1:
            continue
        units += 1
        hits = top_directions(d, r, rows.get(r, {}), w, b)
        require(bool(hits) == allowed(q, c, r), "local class", d, r, hits)
        if hits:
            roots = {t for t in range(1, d//2+1) if (t*t+4*b*r) % d == 0}
            require(set(hits) == roots and len(hits) == (1 if c == 1 else 2)
                    and len(roots) == (1 if c in (1, 5) else 2),
                    "directed roots", d, r, hits, roots)
            directions += len(hits)
            histogram[max(hits)] += 1
    target = expected(q, c)
    require(histogram == target, "histogram", d, histogram-target, target-histogram)
    return (d, units, sum(histogram.values()), directions, len(histogram),
            min(histogram), max(histogram))


def main():
    print("d units admitted directions distinct_T min_T max_T")
    for residue, c, w, primes in CASES:
        for q in primes:
            require(q % 24 == residue and all(q % j for j in range(2, isqrt(q)+1)),
                    "prime class", q, residue)
            print(*check(q, c, w))


if __name__ == "__main__":
    main()
