"""Finite checks of the Cartan coefficient construction and the rank step.

Python 3.10+, standard library only, assertions enabled. Polynomials use
pairs of exponents in Z[x,y]/(x^Q,y^Q), retaining the integer coefficients
until a reduction modulo p is explicitly required. This checks equations,
not the topological input that would produce them.
"""

from math import comb


def width(Q, k):
    assert Q <= k
    return max(2 * Q - k - 1, 0)


def indices(p, D):
    for a in range(1, D // (p - 1) + 1):
        for i in range(D - (p - 1) * a + 1):
            yield a, i


def step(f):
    return [x - y for x, y in zip(f, f[1:])]


def lhs(p, Q, k, f, a, i):
    """The signed left coefficient in LensAdvance54 with b = k-Q."""
    assert i + (p - 1) * a <= width(Q, k)
    total = 0
    for j in range(a + 1):
        r = i + (p - 1) * j
        total += f[r] * comb(Q - 1 - r, j) * comb(k - Q + r, a - j)
    return total


def rhs(p, f, a, i):
    """The unscaled right coefficient, before multiplying by binom(k,a)."""
    d = (p - 1) * a
    return sum((-1)**j * comb(d, j) * f[i + j] for j in range(d + 1))


def polynomial(Q, k, f):
    """Signed list to homogeneous polynomial of degree k-1."""
    return {(Q - 1 - i, k - Q + i): (-1)**i * c
            for i, c in enumerate(f) if c and k - Q + i < Q}


def power_pair(p, Q, F, a):
    """Expand P^a F and (x+y)^((p-1)a) F directly on each monomial."""
    w = p - 1
    left, right = {}, {}
    for (x, y), c in F.items():
        for j in range(a + 1):
            u, v = x + w * j, y + w * (a - j)
            if max(u, v) < Q:
                t = c * comb(x, j) * comb(y, a - j)
                left[u, v] = left.get((u, v), 0) + t
        for j in range(w * a + 1):
            u, v = x + j, y + w * a - j
            if max(u, v) < Q:
                right[u, v] = right.get((u, v), 0) + c * comb(w * a, j)
    return left, right


def check_coefficients(p, Q, k, f, *, vanish=False):
    """Compare each formula with a separate monomial expansion, including a=0."""
    D = width(Q, k)
    assert len(f) == D + 1
    F = polynomial(Q, k, f)
    for a in range(D // (p - 1) + 1):
        left, right = power_pair(p, Q, F, a)
        for i in range(D - (p - 1) * a + 1):
            xy = Q - 1 - i, k - Q + i + (p - 1) * a
            l = left.get(xy, 0)
            r = right.get(xy, 0)
            assert l == (-1)**i * lhs(p, Q, k, f, a, i)
            assert r == (-1)**i * rhs(p, f, a, i)
            if vanish and a:
                assert l % p == r % p == 0
                assert (l - comb(k, a) * r) % p == 0


def check_step(p, Q, k, f):
    """Test both recurrences, and their combination by Pascal's identity."""
    g = step(f)
    cases = strict = 0
    for a, i in indices(p, width(Q, k + 1)):
        assert i + p + (p - 1) * (a - 1) == i + 1 + (p - 1) * a <= width(Q, k)
        l = lhs(p, Q, k + 1, g, a, i)
        r = rhs(p, g, a, i)
        upper = lhs(p, Q, k, f, a, i) - lhs(p, Q, k, f, a, i + 1)
        lower = lhs(p, Q, k, f, a - 1, i) - lhs(p, Q, k, f, a - 1, i + p)
        assert l == upper + lower
        r1 = rhs(p, f, a - 1, i) - rhs(p, f, a - 1, i + p)
        assert (r - r1) % p == 0
        strict += r != r1
        assert r == rhs(p, f, a, i) - rhs(p, f, a, i + 1)
        old_defect = upper - comb(k, a) * r + lower - comb(k, a - 1) * r1
        assert (l - comb(k + 1, a) * r - old_defect) % p == 0
        cases += 1
    return cases, strict


def check_example():
    # At the first power the signed source is -x^7 y for Q=k=9.
    # Multiplication by x+y gives the signed list (-1,1,0,...).
    p, Q, k = 3, 9, 9
    f = [0, 1] + [0] * 7
    g = step(f)
    assert polynomial(Q, k, f) == {(7, 1): -1}
    assert polynomial(Q, k + 1, g) == {(8, 1): -1, (7, 2): -1}
    assert lhs(p, Q, k + 1, g, 1, 0) == -1
    assert rhs(p, g, 1, 0) == -3
    assert rhs(p, f, 0, 0) - rhs(p, f, 0, p) == 0


def check_basis():
    """Every list follows by linearity for these finite choices of p,Q,k."""
    cases = strict = lists = 0
    for p, Q in ((3, 7), (3, 9), (5, 13), (5, 25), (7, 16), (11, 18)):
        for k in range(Q, 2 * Q):
            D = width(Q, k)
            for j in range(D + 1):
                f = [int(i == j) for i in range(D + 1)]
                check_coefficients(p, Q, k, f)
                if D:
                    check_coefficients(p, Q, k + 1, step(f))
                t, s = check_step(p, Q, k, f)
                cases += t
                strict += s
                lists += 1
    assert strict > 0
    print("Basis lists, step coefficients, RHS equal only mod p:", lists, cases, strict)


def seed(p, Q, P, k):
    """Build the two explicit lists, keeping the first fixed during the lift."""
    C, rem = divmod(comb(2 * (Q - P), Q - P), p)
    assert rem == 0 and C % p != 0
    s = k - 2 * (Q - P) - 1
    D = width(Q, k)
    f = [(-1)**i * C * comb(s, P - 1 - i) if i < P else 0 for i in range(D + 1)]
    g = f.copy()
    for i in range(D):
        value, rem = divmod(comb(k, Q - 1 - i), p)
        assert rem == 0
        g[i] = f[i + 1] + (-1)**i * value
        assert (g[i] - f[i]) % p == 0
    return f, g


def check_lift(p, Q, k, f, g):
    """Test the complete integral polynomial identity p(xF+yG)=(x+y)^k."""
    out = {}
    for poly, dx, dy in ((polynomial(Q, k, f), 1, 0), (polynomial(Q, k, g), 0, 1)):
        for (x, y), c in poly.items():
            u, v = x + dx, y + dy
            if max(u, v) < Q:
                out[u, v] = out.get((u, v), 0) + p * c
    expected = {(x, k - x): comb(k, x) for x in range(k - Q + 1, Q)}
    assert {uv: c for uv, c in out.items() if c} == expected


def check_success():
    for p, A in ((3, 3), (3, 4), (5, 3), (7, 3)):
        Q, P = p**A, p**(A - 1)
        K = 2 * Q - P - p + 1
        # A negative control for this explicit construction only.
        f, g = seed(p, Q, P, K)
        check_lift(p, Q, K, f, g)
        defect = (lhs(p, Q, K, f, 1, 0) - K * rhs(p, f, 1, 0)) % p
        assert defect != 0
        rows = 0
        for k in range(K + 1, 2 * Q):
            f, g = seed(p, Q, P, k)
            check_lift(p, Q, k, f, g)
            for h in (f, g):
                check_coefficients(p, Q, k, h, vanish=True)
                check_step(p, Q, k, h)
            if k < 2 * Q - 1:
                check_lift(p, Q, k + 1, step(f), step(g))
            rows += sum(1 for _ in indices(p, width(Q, k)))
        print(f"p={p} A={A} boundary defect={defect}, success k={K+1}..{2*Q-1}, "
              f"positive-power tests per list={rows}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_example()
    check_basis()
    check_success()
