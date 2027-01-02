"""Independent finite arithmetic checks for the low-exponent cases.

Run with Python 3.10+ and assertions enabled. Only the standard library is used.
Each row is solved in the original mixed presentation by integral elimination.
No assertion here identifies the presentation with a topological invariant.
"""

from math import comb


def mixed(p, f):
    """First failed pivot (index, modulus, residue), or None for membership.

    The pivot has shape p^k times a column of leading coefficient 1.
    An integral right hand side therefore gives an integral quotient whenever
    the quotient lies in Z_(p). The tail columns have no off-diagonal entries.
    """
    v = f.copy()
    w = p - 1
    d = len(v) - 1
    stop = d + 1 - (d + 1) // (p + 1)
    for i, pivot in enumerate(v):
        order = i // (p * w) if i < stop else (d - i) // w
        modulus = p ** (order + 1)
        if pivot % modulus:
            return i, modulus, pivot % modulus
        if i < stop:
            q = i // w
            chi = q - q // p
            for j in range(1, (d - i) // w + 1):
                v[i + w * j] -= pivot * comb(chi + j - 1, j)
    return None


def differences(p, f):
    """Independent row calculation with finite differences."""
    w = p - 1
    d = len(f) - 1
    for i in range(d + 1):
        a = i // w - 1
        t = a - a // p
        modulus = p ** (1 + min(i // (p * w), (d - i) // w))
        value = sum((-1)**j * comb(t, j) * f[i - w * j] for j in range(t + 1))
        if value % modulus:
            return i, modulus, value % modulus
    return None


def check(p, A, expected):
    """Compare both vectors for every d from 0 through the stated cutoff."""
    Q = p**A
    assert 0 <= expected < Q
    reflected = [comb(2 * Q - 2 - i, Q - 1) for i in range(expected + 1)]
    # Generate successive direct rows by decreasing the upper argument.
    # Initial coefficient is binom(2Q-2, Q-1). The recurrence is exact.
    start = reflected[0]
    for d in range(expected + 1):
        N = 2 * Q - 2 - d
        f = [start]
        for i in range(d):
            k = Q - 1 - i
            q, rem = divmod(f[-1] * k, N - k + 1)
            assert not rem
            f.append(q)
        g = reflected[:d + 1]
        direct, reverse = mixed(p, f), mixed(p, g)
        assert direct == differences(p, f) and reverse == differences(p, g)
        assert (direct is not None) == (d == expected)
        assert (reverse is not None) == (d == expected)
        if d == expected:
            assert f == [comb(N, Q - 1 - i) for i in range(d + 1)]
            if (p, A) == (3, 6):
                print("p=3 A=6 d=32 (index, modulus, residue):", direct, reverse)
        else:
            start, rem = divmod(start * (N - (Q - 1)), N)
            assert not rem
    return expected + 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = 0
    for p in (3, 5, 7, 11, 13):
        for A in range(3):
            count += check(p, A, p**A - 1)
    print("A=0,1,2 including d=Q-1:", count, "rows of both presentations")
    count = 0
    for p, A, expected in ((3, 3, 10), (3, 4, 18), (3, 5, 26), (3, 6, 32),
                           (5, 3, 28), (5, 4, 52), (5, 5, 76),
                           (7, 3, 54), (7, 4, 102)):
        count += check(p, A, expected)
    print("A=3,...,6 through the predicted first hit:", count, "rows of both presentations")


if __name__ == "__main__":
    main()
