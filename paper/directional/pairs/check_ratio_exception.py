"""Check single-axis pairs with ratio 49 by direct signed primitive counts.

Run python -B -O check_ratio_exception.py with Python 3.10+ and the sibling
check_sieve_shells.py. The sample includes every prime p = 41 mod 48
with 576 < p < 65536. This tests the displayed family only.
"""

from check_sieve_shells import adj, det, divide, prime, require, shells


def counts(p, v, u, cap):
    c = divide(p + 7*v*v - 4*v*u + 4*u*u, 96)
    M = ((8, 4, v), (4, 14, u), (v, u, 2*c))
    # The first two leading minors are 8 and 96. The third is 2p.
    require(det(M) == 2*p, ("determinant", p, M))
    G = adj(M)
    require(G[2][2] == 96 and det(G) == 4*p*p, ("Gram matrix", p, G))
    # Enumerate all three coordinates by inverse Gram bounds.
    return shells(G, cap)[0]


def verify(p):
    labels = {41: ((3, 1), (-1, 3)), 89: ((1, 0), (-3, 2))}
    cap = divide(p+49, 6)
    X, Y = [counts(p, v, u, cap) for v, u in labels[p % 96]]
    h, k = min(X-Y), min(Y-X)
    require(6*96 < p and X == {96: 2, h: 2} and Y == {96: 2, k: 2},
            ("signed primitive shells", p, X, Y))
    require((6*h-p, 6*k-p) == (1, 49), ("delays", p, h, k))
    return h, k


def main():
    sample = [p for p in range(617, 65536, 48) if prime(p)]
    print("p h_X h_Y")
    for p in sample:
        h, k = verify(p)
        if p in (617, 761, 4217, 4457):
            print(p, h, k)
    print("pairs with ratio 49", len(sample))


if __name__ == "__main__":
    main()
