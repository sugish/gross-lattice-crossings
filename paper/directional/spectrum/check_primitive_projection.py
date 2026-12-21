"""Compare the first differing layer for full lifts and primitive projections.

Run with Python 3.10+ from this directory. Only the comparison side imports
the earlier routines. The new calculation enumerates residue labels from
two congruences and uses primitive binary directions with residues mod d.
No claim of equality for the finite correction term T^2 is tested here.
"""
from collections import Counter, defaultdict
from math import gcd

import check_spectrum as old


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def blocks():
    # d >= 3*k*b >= 3*k^2 and d >= 3*b.
    for k in range(1, 10):
        for b in range(k, 100):
            for w in range(k + 1):
                d = 4*k*b-w*w
                if d < 300 and gcd(k, b, w) == 1:
                    yield d, k, b, w


def labels(d, k, b, w):
    # (s,t) = -adj(A)(v,u). Recover integers (v,u) = -A(s,t)/d.
    # For a lift changed by d times an integer vector this changes
    # (v,u) by A times an integer vector and leaves r unchanged.
    size = 0
    for s in range(d):
        for t in range(d):
            if (2*k*s+w*t) % d or (w*s+2*b*t) % d:
                continue
            v = -(2*k*s+w*t)//d
            u = -(w*s+2*b*t)//d
            require(w*u-2*b*v == s and w*v-2*k*u == t, "lift", d, k, b, w, s, t)
            r = (-k*u*u+w*u*v-b*v*v) % d
            size += 1
            if gcd(r, d) == 1:
                yield r, s, t
    require(size == d, "label count", d, k, b, w, size)


def projected(d, k, b, w):
    # d*x^2 <= 4*k*m and d*y^2 <= 4*b*m, with m < d/8.
    # Thus x^2 < k/2 <= 9/2 and y^2 < b/2 <= 99/2.
    for x in range(-2, 3):
        for y in range(-7, 8):
            m = b*x*x-w*x*y+k*y*y
            if 0 < 8*m < d and gcd(x, y) == 1:
                yield m, x, y


def primitive_profiles():
    by_d = defaultdict(dict)
    for d, k, b, w in blocks():
        moves = tuple(projected(d, k, b, w))
        for r, s, t in labels(d, k, b, w):
            by_d[d][k, b, w, r, s, t] = frozenset(
                (m, (s*x+t*y) % d) for m, x, y in moves
            )
    return by_d


def lift_profiles(d):
    result = {}
    for k, w, b in old.blocks(d):
        moves = list(old.projected(d, k, w, b))
        for r, s, t, _, _ in old.labels(d, k, w, b):
            result[k, b, w, r, s, t] = old.profile(s, t, moves)
    return result


def layer(left, right):
    return min((m for m, _ in left-right), default=0)


def compare():
    counts = Counter()
    data = primitive_profiles()
    for d in range(3, 300):
        full, short = lift_profiles(d), data[d]
        require(full.keys() == short.keys(), "model sets", d, full.keys() ^ short.keys())
        rows = defaultdict(list)
        for key in short:
            rows[key[3]].append(key)
        units = [r for r in range(d) if gcd(r, d) == 1]
        scores = {}
        for r in units:
            entries = rows[r]
            slopes = []
            for a in entries:
                for b in entries:
                    if a == b:
                        continue
                    p = layer(full[a], full[b])
                    q = layer(short[a], short[b])
                    require(p == q, "layer", d, a, b, p, q)
                    slopes.append(q)
                    counts["raw_directions"] += 1
                    counts["equal_profiles"] += q == 0
            m = max(slopes, default=0)
            scores[r] = m
            distinct = len({full[a] for a in entries})
            counts["directions"] += distinct*(distinct-1)
            counts["rows"] += 1
            counts["pair_rows"] += bool(m)
            counts["above_sixth"] += 24*m > d
            counts["at_sixth"] += 24*m == d
            counts["models"] += len(entries)
        seen = set()
        for r in units:
            if r in seen:
                continue
            orbit = {r*a*a % d for a in units}
            require(len({scores[u] for u in orbit}) == 1, "square class", d, r)
            seen.update(orbit)
            counts["square_classes"] += 1
            counts["nonempty_classes"] += bool(rows[r])
            counts["model_representatives"] += len(rows[r])
            counts["pair_classes"] += bool(scores[r])
            counts["above_classes"] += 24*scores[r] > d
        require(seen == set(units), "all units", d)
    return counts


if __name__ == "__main__":
    for key, value in sorted(compare().items()):
        print(key, value)
