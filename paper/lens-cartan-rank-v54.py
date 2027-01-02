"""Independent rank test for the full system in lens-axial-v48.md, §§2 and 5.

Run with Python 3.10+ and assertions enabled. Unlike lens-cartan-check-v53.py,
this uses no proposed solution. The unknowns are ordinary monomial coefficients
of F and G of degree k-1 in Z[x,y]/(x^Q,y^Q), in increasing x-exponent order.

For Q=p^A and k>=Q the surviving coefficients of (x+y)^k are divisible by p.
Divide the integral equation by p and reduce modulo p. This loses no information
about solvability: each surviving monomial has a distinct G coefficient that can
absorb its discrepancy by a multiple of p. The Cartan equations only see residues.
The program checks an exact lift for every consistent system. For an inconsistent
system it checks a row combination giving 0=1. No topological inference is used.
"""

from math import comb


def matrix(p, Q, k):
    """Build [B | b] by expanding the two powers of each individual monomial."""
    assert Q <= k < 2 * Q
    w = p - 1
    basis = [(x, k - 1 - x) for x in range(Q) if 0 <= k - 1 - x < Q]
    n = len(basis)
    assert n == 2 * Q - k
    rows = {}

    def add(key, col, value):
        if value % p:
            row = rows.setdefault(key, {})
            row[col] = (row.get(col, 0) + value) % p

    for pos, (x, y) in enumerate(basis):
        # The mixed equation after dividing by p.
        if x + 1 < Q:
            add(("mixed", x + 1, y), pos, 1)
        if y + 1 < Q:
            add(("mixed", x, y + 1), n + pos, 1)
        # All positive operations that fit, for each independent list.
        for a in range(1, (2 * (Q - 1) - x - y) // w + 1):
            for j in range(a + 1):
                X, Y = x + w * j, y + w * (a - j)
                if max(X, Y) < Q:
                    for offset in (0, n):
                        add((offset, a, X, Y), offset + pos, comb(x, j) * comb(y, a - j))
            for j in range(w * a + 1):
                X, Y = x + j, y + w * a - j
                if max(X, Y) < Q:
                    for offset in (0, n):
                        add((offset, a, X, Y), offset + pos, -comb(k, a) * comb(w * a, j))

    for x in range(k - Q + 1, Q):
        value, rem = divmod(comb(k, x), p)
        assert rem == 0
        add(("mixed", x, k - x), 2 * n, value)
    return basis, list(rows.values())


def accumulate(target, factor, source, p):
    for j, value in source.items():
        t = (target.get(j, 0) + factor * value) % p
        if t:
            target[j] = t
        else:
            target.pop(j, None)


def eliminate(rows, cols, p):
    """Return rank(B), rank([B | b]), and one solution if consistent."""
    pivots = {}
    for idx, row in enumerate(rows):
        v = {j: t for j, t in row.items() if t}
        origin = {idx: 1}
        while v:
            j = min(v)
            if j not in pivots:
                inv = pow(v[j], -1, p)
                pivots[j] = ({a: b * inv % p for a, b in v.items()},
                             {a: b * inv % p for a, b in origin.items()})
                break
            old, used = pivots[j]
            factor = -v[j]
            accumulate(v, factor, old, p)
            accumulate(origin, factor, used, p)
    if cols in pivots:
        check = {}
        for i, value in pivots[cols][1].items():
            accumulate(check, value, rows[i], p)
        assert check == {cols: 1}
        return len(pivots) - 1, len(pivots), None

    values = [0] * cols + [-1]
    for j in sorted(pivots, reverse=True):
        values[j] = -sum(c * values[t] for t, c in pivots[j][0].items() if t != j) % p
    assert all(sum(c * values[t] for t, c in row.items()) % p == 0 for row in rows)
    return len(pivots), len(pivots), values[:cols]


def check(p, A, k):
    Q = p**A
    basis, rows = matrix(p, Q, k)
    n = len(basis)
    rank, augmented, values = eliminate(rows, 2 * n, p)
    if values is not None:
        F = {x: c for (x, _), c in zip(basis, values[:n])}
        G = {x: c for (x, _), c in zip(basis, values[n:])}
        for x in range(k - Q + 1, Q):
            exact = comb(k, x) // p - F[x - 1]
            assert (exact - G[x]) % p == 0
            G[x] = exact
        assert all(p * (F[x - 1] + G[x]) == comb(k, x) for x in range(k - Q + 1, Q))
    return rank, augmented


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    small = cubes = 0
    for p in (3, 5, 7):
        for A in (1, 2):
            Q = p**A
            for k in range(Q, 2 * Q):
                r, t = check(p, A, k)
                assert r == t, (p, A, k, r, t)
                small += 1
        Q = p**3
        K = 2 * Q - p**2 - p + 1
        for k in range(K - 1, 2 * Q):
            r, t = check(p, 3, k)
            assert (r == t) == (k > K), (p, 3, k, r, t)
            cubes += 1
            if k in (K, K + 1):
                print(f"p={p} Q={Q} k={k} rank={r} augmented={t}")
    print(f"A=1,2 and Q <= k < 2Q: {small} consistent systems")
    print(f"A=3 and K-1 <= k < 2Q: {cubes} systems checked")


if __name__ == "__main__":
    main()
