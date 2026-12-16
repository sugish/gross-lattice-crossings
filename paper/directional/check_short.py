"""Independent short-axis check for the directional bound, using Python 3.9+.

Run with python -O check_short.py. No data files or packages are required.

The finite calculation uses the kernel of the binary polar matrix modulo d.
It does not enumerate pairs of order coefficients or search for all binary
automorphisms. The last check counts actual signed primitive vectors directly
from the ternary Gram matrices at one prime in each admissible class mod 23.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt


P = 4096


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def blocks(d):
    """Reduced primitive (a,b,w), with F(x,y) = b*x^2 - w*x*y + a*y^2."""
    for a in range(1, isqrt(d // 3) + 1):
        for w in range(a + 1):
            b, rem = divmod(d + w*w, 4*a)
            if not rem and b >= a and gcd(a, b, w) == 1:
                yield a, b, w


def layer(block, m):
    # F >= a*(x^2+y^2)/2 by reduction.
    a, b, w = block
    limit = isqrt(2*m // a)
    return {(x, y) for x, y in product(range(-limit, limit + 1), repeat=2)
            if b*x*x - w*x*y + a*y*y == m}


def lifts(d, block):
    """Map each linear term lambda to the required residue of p modulo d.

    A = [[2a,w],[w,2b]], det A = d. A lift is encoded by lambda mod d
    satisfying A*lambda = 0 mod d. Indeed h=(v,u) = -A*lambda/d is integral,
    and -adj(A)*h = lambda. Changing the representative adds an A-translate
    to h. The equation for the remaining diagonal entry is
    p = -lambda^T A lambda/(2d) mod d.
    """
    a, b, w = block
    result = {}
    for i, j in product(range(d), repeat=2):
        if (2*a*i + w*j) % d or (w*i + 2*b*j) % d:
            continue
        q, rem = divmod(a*i*i + w*i*j + b*j*j, d)
        check(rem == 0, "nonintegral discriminant pairing", d, block, i, j)
        result[i, j] = -q % d
    check(len(result) == d, "kernel size", d, block)
    return {key: r for key, r in result.items() if gcd(r, d) == 1}


def orbit(d, block, start):
    """Only use explicit isometries. Distinct orbits are checked below."""
    a, b, w = block
    seen = set()
    todo = [start]
    while todo:
        i, j = todo.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        todo.append((-i % d, -j % d))             # (x,y) -> (-x,-y)
        if a == b:
            todo.append((j, i))                    # swap coordinates
        if w == 0:
            todo.append((-i % d, j))               # negate x
        if w == a:
            todo.append(((i+j) % d, -j % d))       # (x,y) -> (x,x-y)
    return seen


def types():
    """Group by d and p mod d. Distinguish types by their second minimum."""
    groups = defaultdict(dict)
    rows = {}
    for d in range(3, 47):
        for block in blocks(d):
            a, b, w = block
            shortest = layer(block, a)
            check(shortest and all(gcd(x, y) == 1 for x, y in shortest),
                  "primitive shortest projection", d, block)
            # Even the largest centered square cannot offset a missing
            # unit in 23*a - 2*d at p >= P.
            candidate = 23*a >= 2*d
            check(candidate == (23*(4*P*a + (d//2)**2) >= 8*P*d),
                  "threshold rounding", d, block)
            remaining = lifts(d, block)
            if candidate:
                rows[d, block] = sorted(set(remaining.values()))
            while remaining:
                i, j = min(remaining)
                r = remaining[i, j]
                for key in orbit(d, block, (i, j)):
                    check(remaining.pop(key, None) == r, "orbit", d, block, key)
                t = min((i*x + j*y) % d for x, y in shortest)  # both signs
                check(2*t <= d and (4*a*r + t*t) % d == 0, "phase", d, r, t)
                # For fixed d and p >= P, (4pa+t^2)/d distinguishes all
                # surviving orbits because t^2 <= d^2/4 < 4P. Thus the
                # explicit isometries suffice even without a group theorem.
                group = groups[d, r]
                check((a, t) not in group, "unresolved isometry", d, r, a, t)
                group[a, t] = block
    check([d for d, block in rows] == [3, 4, 7, 8, 11, 15, 20, 23, 32],
          "candidate list", rows)
    print("Candidate blocks and admissible unit residues")
    for (d, block), residues in rows.items():
        print(f"  d={d:2} {block}  {residues}")
    return groups


def check_23(groups):
    nonsquares = set(range(1, 23)) - {s*s % 23 for s in range(1, 23)}
    exceptional = {(d, r) for (d, r), group in groups.items()
                   if len(group) > 1 and any(23*a >= 2*d for a, t in group)}
    check(exceptional == {(23, r) for r in nonsquares}, "exceptions", exceptional)
    principal, other = (1, 6, 1), (2, 3, 1)
    axis = {(0, 1), (0, -1)}
    check(layer(principal, 1) == layer(other, 2) == axis
          and not layer(principal, 2) and not layer(other, 1), "layers at 23")
    # At n = (8p+t^2)/23 only F <= 2 is possible. The nonprincipal
    # lifts of (0,+/-1) are primitive. A principal F=1 lift would require
    # s^2-t^2=4p, impossible for 0 <= s,t < p of the same parity.
    # The F=0 line contributes primitive vectors only at n=23.
    for r in range(1, 23):
        group = groups.get((23, r), {})
        if r not in nonsquares:
            check(not group, "split prime", r)
            continue
        expected = {}
        for block in (principal, other):
            a = block[0]
            roots = [t for t in range(1, 12) if (t*t + 4*a*r) % 23 == 0]
            check(len(roots) == 1, "centered roots", r, a, roots)
            expected[a, roots[0]] = block
        check(group == expected, "two types", r, group)
    return sorted(nonsquares)


def direct_counts(p, a, b, stop):
    """Use v=0 and the full adjugate, with no binary-layer counting."""
    u = next(s for s in range(1, 23) if (p + a*s*s) % 23 == 0)
    c = (p + a*u*u) // 23
    m = ((2*a, 1, 0), (1, 2*b, u), (0, u, 2*c))
    g = ((4*b*c-u*u, -2*c, u), (-2*c, 4*a*c, -2*a*u), (u, -2*a*u, 23))
    check(4*a*b-1 == 23 and 23*c-a*u*u == p, "principal minors", p, a)
    for i, j in product(range(3), repeat=2):
        check(sum(m[i][k]*g[k][j] for k in range(3)) == 2*p*(i == j),
              "inverse identity", p, a, i, j)
    # Cauchy--Schwarz for each coordinate gives X_i^2 <= stop*(G^-1)_ii.
    limits = [isqrt(stop*m[i][i] // (2*p)) for i in range(3)]
    counts = Counter()
    for x in product(*(range(-limit, limit+1) for limit in limits)):
        if gcd(*x) != 1:
            continue
        n = sum(x[i]*g[i][j]*x[j] for i, j in product(range(3), repeat=2))
        if n <= stop:
            counts[n] += 1
    return counts


def sample_primes(groups, residues):
    print("One direct ternary check per admissible residue mod 23")
    print("  p mod 23     p    t   target   signed counts (other, principal)")
    for r in residues:
        p = next(n for n in range(P, 2*P) if n % 23 == r
                 and all(n % k for k in range(2, isqrt(n)+1)))
        t = next(t for a, t in groups[23, r] if a == 2)
        stop = (8*p+t*t)//23
        left = direct_counts(p, 2, 3, stop)
        right = direct_counts(p, 1, 6, stop)
        check(min(left) == min(right) == 23 and left[23] == right[23] == 2,
              "first minimum", p)
        check(left - right == Counter({stop: 2}) and right[stop] == 0,
              "first directed difference", p, left, right)
        print(f"  {r:8} {p:5} {t:4} {stop:8}   ({left[stop]}, {right[stop]})")


if __name__ == "__main__":
    data = types()
    sample_primes(data, check_23(data))
    print("PASS: only d=23 survives with multiple types at the threshold.")
