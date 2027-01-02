"""Independence of the two Thom representatives, v48 section 2.

Python 3.10+, standard library only. The finite checks are in two
variables, before setting y=1 as in LensMVBase57 and LensPolySub56.
They concern change of representatives in the polynomial equations.
They do not construct a relative class from a section.
"""

from functools import cache
from math import comb


def monomials(d):
    # Empty for d=-1, as required for the source when k=1.
    for i in range(d + 1):
        yield i, d - i


def inside(Q, x, y):
    return x < Q and y < Q


def absolute(p, Q, F, G):
    """The integral image p(xF+yG), retaining both exponents."""
    out = {}
    for H, dx, dy in ((F, 1, 0), (G, 0, 1)):
        for (x, y), c in H.items():
            u, v = x + dx, y + dy
            if inside(Q, u, v):
                out[u, v] = out.get((u, v), 0) + p * c
    return {key: c for key, c in out.items() if c}


@cache
def substitute(p, Q, x, y):
    """Expand (x+x^p T)^xdeg (y+y^p T)^ydeg by repeated multiplication.

    Dictionary keys are (exponent of x, exponent of y, exponent of T).
    The cached results are only read by the callers.
    """
    if x + y == 0:
        return {(0, 0, 0): 1}
    dx, dy = (1, 0) if x else (0, 1)
    out = {}
    for (i, j, a), c in substitute(p, Q, x - dx, y - dy).items():
        for b, e in ((0, 1), (1, p)):
            u, v = i + dx * e, j + dy * e
            if inside(Q, u, v):
                key = u, v, a + b
                out[key] = out.get(key, 0) + c
    return out


@cache
def multiply(p, Q, k, x, y):
    """Compute all coefficients of (x+y)^((p-1)a) x^xdeg y^ydeg."""
    out = {}
    for a in range(k + 1):
        d = (p - 1) * a
        if x + y + d > 2 * (Q - 1):
            break  # No higher degree can survive the two truncations.
        for j in range(d + 1):
            u, v = x + j, y + d - j
            if inside(Q, u, v):
                out[u, v, a] = comb(d, j)
    return out


def cartan(p, Q, k, H):
    """Return both sides separately, as well as the unscaled right side."""
    left, raw = {}, {}
    for (x, y), c in H.items():
        assert x + y == k - 1
        for key, b in substitute(p, Q, x, y).items():
            left[key] = left.get(key, 0) + c * b
        for key, b in multiply(p, Q, k, x, y).items():
            raw[key] = raw.get(key, 0) + c * b
    right = {key: c * comb(k, key[2]) for key, c in raw.items()}
    for side in (left, right, raw):
        for x, y, a in side:
            assert x + y == k - 1 + (p - 1) * a
            # LensPoly56.Agrees after setting y=1.
            assert x < Q and x + y < x + Q and x <= x + y
    return tuple({key: c % p for key, c in out.items() if c % p}
                 for out in (left, right, raw))


def change(p, F, G, H, out_f, out_g):
    """Add (pyH,-pxH) plus the independent exterior perturbations."""
    A, B = F.copy(), G.copy()
    for (x, y), c in H.items():
        A[x, y + 1] = A.get((x, y + 1), 0) + p * c
        B[x + 1, y] = B.get((x + 1, y), 0) - p * c
    for target, err in ((A, out_f), (B, out_g)):
        for key, c in err.items():
            target[key] = target.get(key, 0) + c
    return A, B


def trial(p, Q, k):
    assert 1 <= Q <= k
    F = {(x, y): 2*x - 3*y + 1 for x, y in monomials(k - 1)}
    G = {(x, y): x*y - 2*x + 5 for x, y in monomials(k - 1)}
    image = absolute(p, Q, F, G)
    first, second = cartan(p, Q, k, F), cartan(p, Q, k, G)
    if k >= 2 * Q:
        assert not image and not any(first + second)

    def check(H, exterior_f, exterior_g):
        A, B = change(p, F, G, H, exterior_f, exterior_g)
        assert absolute(p, Q, A, B) == image
        assert cartan(p, Q, k, A) == first
        assert cartan(p, Q, k, B) == second

    source = {(x, y): x - 2*y + 1 for x, y in monomials(k - 2)}
    exterior = {(x, y): x + 2*y + 1 for x, y in monomials(k - 1)
                if not inside(Q, x, y)}
    for key in source:
        check({key: 1}, {}, {})
    for key in exterior:
        check({}, {key: 1}, {})
        check({}, {}, {key: 1})
    check(source, exterior, {key: -c for key, c in exterior.items()})
    return len(source), 2 * len(exterior)


def controls():
    # p=3, Q=k=5, H=x^3. A wrong sign changes the integral image by
    # 2p^2 x^4 y, although this error is invisible modulo p.
    assert absolute(3, 5, {(3, 1): 3}, {(4, 0): 3}) == {(4, 1): 18}
    # Omitting p still cancels in the absolute image. Both power sides
    # of the first summand change at the positive power a=1.
    assert absolute(3, 5, {(3, 1): 1}, {(4, 0): -1}) == {}
    left, right, _ = cartan(3, 5, 5, {(3, 1): 1})
    assert (left[3, 3, 1], right[3, 3, 1]) == (1, 2)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    controls()
    cases = sources = exterior = empty = 0
    for p in (3, 5, 7, 11, 13):
        for Q in (1, 2, 3, 5, 7, 9, 13, 17, 25):
            for k in range(Q, 2 * Q + 3):
                s, t = trial(p, Q, k)
                sources += s
                exterior += t
                cases += 1
                empty += k >= 2 * Q
    print("Parameter triples, empty input windows:", cases, empty)
    print("Source, exterior, combined changes:", sources, exterior, cases)
    print("Total changes checked:", sources + exterior + cases)


if __name__ == "__main__":
    main()
