"""Direct checks of the small-exponent Cartan solutions at k = Q.

Run under Python 3.10+ with assertions enabled. Uses the standard library.
Coefficients are integers in Z[x,y]/(x^Q,y^Q) before reduction. The checks
concern the equations only, with no implication of geometric realization.
"""

from math import comb


def sign(i):
    return -1 if i % 2 else 1


def prime_lists(p):
    # LensAdvance54.prime_system: the endpoint is floor(1/p) = 0.
    return [0] * p, [sign(i) * (comb(p, p - 1 - i) // p) for i in range(p)]


def square_lists(p):
    Q = p * p
    # The endpoint increments d(0) and d(Q) are zero. To obtain g(Q-1)
    # we need f(Q+p-1), so the last recurrence step uses d(Q).
    f = [0] * (p - 1)
    for i in range(Q + 1):
        d = 0
        if 0 < i < Q:
            q, rem = divmod(comb(Q, i), p)
            assert rem == 0
            d = sign(i - 1) * q
        assert i % p == 0 or d % p == 0
        f.append(f[i] + d)
    g = f[p:p + Q]
    f = f[:Q]
    for h in (f, g):
        assert len(h) == Q
        assert all((h[i + p - 1] - h[i]) % p == 0
                   for i in range(Q - p + 1) if i % p)
    return f, g


def polynomial(h):
    """Recover the actual signed homogeneous polynomial."""
    Q = len(h)
    return {(Q - 1 - i, i): sign(i) * v for i, v in enumerate(h) if v}


def check_lift(p, Q, f, g):
    assert len(f) == len(g) == Q
    for i in range(Q - 1):
        assert p * (g[i] - f[i + 1]) == sign(i) * comb(Q, Q - 1 - i)
    # Independently expand p(xF+yG) in the truncated ring.
    total = {}
    for H, dx, dy in ((polynomial(f), 1, 0), (polynomial(g), 0, 1)):
        for (x, y), c in H.items():
            u, v = x + dx, y + dy
            if u < Q and v < Q:
                total[u, v] = total.get((u, v), 0) + p * c
    assert total == {(j, Q - j): comb(Q, j) for j in range(1, Q)}


def powers(p, Q, H, a):
    """Extract T^a in H(x+x^p T,y+y^p T), and expand (x+y)^((p-1)a) H."""
    w = p - 1
    d = w * a
    z = [comb(d, j) for j in range(d + 1)]
    left, raw = {}, {}
    for (x, y), c in H.items():
        for j in range(a + 1):
            u, v = x + w * j, y + w * (a - j)
            if u < Q and v < Q:
                coefficient = c * comb(x, j) * comb(y, a - j)
                left[u, v] = left.get((u, v), 0) + coefficient
        for j, b in enumerate(z):
            u, v = x + j, y + d - j
            if u < Q and v < Q:
                raw[u, v] = raw.get((u, v), 0) + c * b
    return left, raw, z


def check_cartan(p, Q, h):
    """Compare each polynomial coefficient with its signed list formula."""
    H = polynomial(h)
    w = p - 1
    cases = nonzero = 0
    example = None
    for a in range(1, (Q - 1) // w + 1):
        d = w * a
        left, raw, z = powers(p, Q, H, a)
        multiplier = comb(Q, a)
        assert multiplier % p == 0
        for i in range(Q - d):
            key = Q - 1 - i, i + d
            L = left.get(key, 0)
            R = raw.get(key, 0)
            lhs = sum(h[i + w * j] * comb(Q - 1 - i - w * j, j) * comb(i + w * j, a - j)
                      for j in range(a + 1))
            rhs = sum(sign(j) * h[i + j] * z[j] for j in range(d + 1))
            # For p=2 the alternating signs on the left coincide only mod 2.
            assert (L - sign(i) * lhs) % p == 0
            assert R == sign(i) * rhs
            assert (L - multiplier * R) % p == 0
            assert L % p == 0
            if (p, Q, a) == (3, 9, 1) and i == (3 if h[0] == 0 else 0):
                # In both lists the raw sum is 3 - 2*(-12) + 31.
                assert h[i:i + 3] == [3, -12, 31]
                assert (lhs, rhs, multiplier) == (102 if i else 186, 58, 9)
            cases += 1
            if rhs % p:
                nonzero += 1
                if example is None:
                    example = (a, i, rhs % p)
    return cases, nonzero, example


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = nonzero = lifts = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for Q, lists in ((p, prime_lists(p)), (p*p, square_lists(p))):
            check_lift(p, Q, *lists)
            lifts += 1
            for name, h in zip("fg", lists):
                n, hits, first = check_cartan(p, Q, h)
                total += n
                nonzero += hits
                if p == 3 and Q == 9:
                    assert first == (1, 3 if name == "f" else 0, 1)
                    print(f"p={p} Q=k={Q} list={name}: first nonzero raw (a,i,residue)={first}")
    assert nonzero > 0
    print("Integral lifts:", lifts)
    print("Positive-power coefficients, nonzero raw RHS:", total, nonzero)


if __name__ == "__main__":
    main()
