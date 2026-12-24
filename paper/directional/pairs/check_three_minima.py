"""Exact rational checks for three-minima.md. Run with Python 3.10+ and -B -O.

The common factor 1/zeta(3) is removed. This checks the
calculus and lattice examples, without simulating Haar lattices or testing
the arithmetic equidistribution theorem.
"""

from fractions import Fraction as Q
from itertools import product
from math import floor, gcd


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"expected {expected}, got {actual}")


def quad(f, lo, hi):
    """Seven equally spaced nodes. Exact through degree seven."""
    weights = (41, 216, 27, 272, 27, 216, 41)
    return (hi - lo) * sum(
        w * f(lo + (hi - lo) * Q(i, 6)) for i, w in enumerate(weights)
    ) / 840


def annuli(limit, b, x=Q(1), u=Q(1)):
    """zeta(3) times the plane intensity for r<=limit, s<=b, r/s<=x, U<=u.

    Integrate the squared outer and inner radii in the orthogonal slice.
    The caller ensures 0 <= limit <= b*x and x>0.
    """
    def slice_at(r):
        def area_over_pi(t):
            outer = b**2 - (r * t)**2
            inner = (r / x)**2 - (r * t)**2
            if not 0 <= inner <= outer:
                raise ArithmeticError("invalid slice")
            return outer - inner
        return r**3 * quad(area_over_pi, -u / 2, u / 2)
    return 6 * quad(slice_at, Q(0), limit)


def curved(x, c, u):
    """Integrate for r/s<=x, r*s^2<=y=x*c^3. Two charts meet at s=c."""
    y = x * c**3
    if not 0 < y <= 1 or not 0 < x <= 1:
        raise ArithmeticError("outside the curved domain")
    # Below c integrate r first. Above c set v=1/s and h=r/v^2.
    low = quad(lambda s: quad(lambda r: 12 * r**3 * s, Q(0), x * s), Q(0), c)
    high = quad(lambda v: quad(lambda h: 12 * v**5 * h**3, Q(0), y), Q(0), 1 / c)
    return (low + high) * u


def integral_checks():
    for j in range(8):
        check(quad(lambda z: z**j, Q(0), Q(1)), Q(1, j+1))
    rectangles = ((Q(1, 2), Q(1)), (Q(3, 5), Q(4, 5)), (Q(1), Q(1)),
                  (Q(1, 5), Q(2)), (Q(1, 4), Q(2)), (Q(1, 2), Q(3, 2)))
    for a, b in rectangles:
        check(annuli(a, b), Q(3, 2) * a**4 * b**2 - a**6)
    check(annuli(Q(1, 2), Q(1)) / annuli(Q(1), Q(1)), Q(5, 32))
    cuts = (Q(1, 3), Q(1, 2), Q(1))
    for b, x, y, u in product(cuts, repeat=4):
        check(annuli(x*b*y, b*y, x, u) / annuli(b, b), x**4 * y**6 * u)
    for (x, c), u in product(((Q(1), Q(1)), (Q(1, 4), Q(1)),
                               (Q(2, 3), Q(1, 2)), (Q(1, 8), Q(2))), cuts):
        check(curved(x, c, u), x**2 * (x*c**3)**2 * u)
    print("quadrature OK: 6 rectangles, 81 length boxes, 12 curved boxes")


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def frame_check(dx, shear, dy, a, b, expected):
    """Enumerate vectors in the basis (dx,0,0),(shear,dy,0),(0,0,dz)."""
    dz = 1 / (dx * dy)
    def symmetric(bound):
        n = floor(bound)
        return range(-n, n+1)
    vectors = []
    for k, j in product(symmetric(b / dz), symmetric(b / dy)):
        for i in symmetric((b + abs(j * shear)) / dx):
            v = (i*dx + j*shear, j*dy, k*dz)
            if 0 < dot(v, v) <= b**2:
                vectors.append(((i, j, k), v))
    planes = set()
    frames = 0
    for ((i, j, k), v), ((l, m, n), w) in product(vectors, repeat=2):
        if dot(v, v) > a**2:
            continue
        cross = (j*n-k*m, k*l-i*n, i*m-j*l)
        index = gcd(*cross)
        if not index:
            continue
        # A primitive normal, in coefficient space, indexes a rational plane.
        orientation = 1 if next(x for x in cross if x) > 0 else -1
        planes.add(tuple(orientation * x // index for x in cross))
        if index == 1 and dot(v, v) <= dot(w, w) and 2*abs(dot(v, w)) <= dot(v, v):
            frames += 1
    check((len(planes), frames), expected)
    print(f"a={a} b={b} ab^2={a*b**2} planes={len(planes)} frames={frames}")


if __name__ == "__main__":
    integral_checks()
    frame_check(Q(1, 2), Q(1, 8), Q(3, 4), Q(1, 2), Q(1), (1, 4))
    frame_check(Q(1, 2), Q(1, 4), Q(3, 4), Q(1, 2), Q(1), (1, 8))
    frame_check(Q(1, 4), Q(0), Q(2), Q(1, 4), Q(2), (2, 8))
    frame_check(Q(49, 100), Q(0), Q(10, 7), Q(1, 2), Q(3, 2), (2, 8))
