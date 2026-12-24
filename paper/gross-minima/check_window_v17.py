"""Independent first-window checks. Run python -B -O check_window_v17.py.

Only the standard library is used. Integer enumeration and coefficient
checks are exact. The quadratures and the angular tests use binary64.
None of the latter certify error bounds or arithmetic equidistribution.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import (
    atan, comb, exp, expm1, factorial, fsum, gamma, gcd, isclose, log,
    log1p, pi, prod, sqrt,
)
from random import Random


def check(value, target):
    if value != target:
        raise ArithmeticError((value, target))


def near(value, target, tol=5e-12):
    if not isclose(value, target, rel_tol=tol, abs_tol=0):
        raise ArithmeticError((value, target, tol))


def line(v):
    """Primitive unoriented line or zero."""
    d = gcd(*v)
    if not d:
        return v
    if next(a for a in v if a) < 0:
        d = -d
    return tuple(a // d for a in v)


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return y*c-z*b, z*a-x*c, x*b-y*a


def geometry():
    # Integer Gram matrices G. Before normalizing, use squared radius 12.
    # Gershgorin gives lambda_min(G) >= 3, so [-2,2]^3 is exhaustive.
    # b^6 = 12^3 / det(G) after rescaling to covolume one.
    vecs = [v for v in product(range(-2, 3), repeat=3) if any(v) and line(v) == v]
    counts = [0] * 4
    for a, b, c in product(range(-6, 7, 2), repeat=3):
        if max(abs(i)+abs(j) for i, j in combinations((a, b, c), 2)) > 9:
            continue
        for d, e, f in product((12, 13), repeat=3):
            det = d*e*f + 2*a*b*c - d*c*c - e*b*b - f*a*a
            if 4*det < 3*12**3:
                continue
            short = [(x, y, z) for x, y, z in vecs if
                     d*x*x + e*y*y + f*z*z + 2*(a*x*y+b*x*z+c*y*z) <= 12]
            planes = {line(cross(u, v)) for u, v in combinations(short, 2)}
            full = any(sum(i*j for i, j in zip(v, w)) != 0
                       for v in short for w in planes)
            if 4*det == 3*12**3:
                # The A2 + Z endpoint includes a fourth direction.
                if (a, b, c, d, e, f) == (6, 0, 0, 12, 12, 12):
                    check((len(short), len(planes), full), (4, 4, True))
                    counts[3] += 1
                continue
            check(len(planes), int(bool(planes)) + 2*full)
            counts[int(bool(planes))+full] += 1
            if full:
                check(len(short), 3)
    check(all(counts), True)
    print("exact 3D counts (rank <= 1, rank 2, rank 3, endpoint witness)", counts)


def coefficients():
    # Remove product zeta(j) and pi^(n*n/2) from both normalizations.
    for n in range(2, 17):
        m = n*(n-1)//2
        shape = n + Q(m, 2)
        alpha = Q((n-1)*(n+4), 4)
        check(sum(Q(i+1, 2) for i in range(1, n+1)), alpha+1)
        check(shape-1, alpha)
        # Boolean-lattice inversion at full rank.
        for j in range(1, n+1):
            check(sum((-1)**(n-i)*comb(n, i) for i in range(j, n+1)),
                  (-1)**(n-j)*comb(n-1, j-1))
        # Log-length deficits have Dirichlet weight 1, squares of scaled
        # angles weight 1/2. Compare the linear density corrections.
        angle = sum((n-i)*Q(2*i+1, 2) for i in range(1, n)) / (2*shape)
        radial = sum(Q(i*i-1, 4) for i in range(1, n+1)) / shape
        check(angle, radial)
        check(radial, Q((n-1)*(2*n+5), 6*(n+3)))
        # Gram coordinates use multivariate gamma and a paraboloid volume.
        multigamma = pi**(m/2)*prod(gamma(j/2) for j in range(1, n+1))
        region = pi**(m/2)/gamma(shape)
        basis_count = 2**(n-1)*factorial(n)
        gram = (2.0**alpha)*region/multigamma/basis_count
        # Unit-ball columns, determinant squared = product of independent
        # beta((n+1-i)/2,(i+1)/2) variables. Use the density at its upper edge.
        volume = 1/gamma(1+n/2)
        beta = prod(gamma(1+n/2)/gamma((n+1-i)/2) for i in range(1, n+1))
        edge = volume**n*beta*(2.0**alpha)/gamma(shape)/basis_count
        near(gram, edge)
        if n == 2:
            near(gram*6, 4*sqrt(2)/pi)
        if n == 3:
            near(gram*6*pi**2.5, 64*sqrt(2)*pi/105)
    print("dimensions 2-16: signs, exponents, leading and linear coefficients OK")


def angles():
    rng = Random(20261224)
    for n in range(2, 10):
        for h in (1e-5, 0.01, 0.14):
            for _ in range(20):
                z = {(i, j): rng.uniform(-1, 1) for j in range(n) for i in range(j)}
                scale = sqrt(sum(x*x for x in z.values()) + rng.random())
                w = {ij: a/scale for ij, a in z.items()}
                cols = []
                for j in range(n):
                    col = []
                    residual = 1.
                    for i in range(j):
                        a = w[i, j]
                        col.append(residual * (1 if a > 0 else -1)
                                   * sqrt(-expm1(-2*h*a*a)))
                        residual *= exp(-h*a*a)
                    col.append(residual)
                    near(sum(x*x for x in col), 1.)
                    cols.append(col)
                # Product of norms = exp(h * sum w^2).
                near(prod(v[-1] for v in cols)*exp(h*sum(x*x for x in w.values())), 1.)
                for (i, j), a in w.items():
                    actual = sum(x*y for x, y in zip(cols[i], cols[j]))/sqrt(2*h)
                    check(abs(actual-a) <= h+sqrt(2*h)/2, True)
    print("scaled angles and determinant constraint: 480 deterministic tests OK")


def nodes(n):
    """Gauss-Legendre on [0,1], for even n."""
    from math import cos

    out = []
    for k in range(n//2):
        x = cos(pi*(k+0.75)/(n+0.5))
        for _ in range(15):
            a, b = 1., x
            for j in range(2, n+1):
                a, b = b, ((2*j-1)*x*b-(j-1)*a)/j
            d = n*(a-x*b)/(1-x*x)
            if abs(b/d) < 2e-16:
                break
            x -= b/d
        weight = 1/((1-x*x)*d*d)
        out.extend([((1-x)/2, weight), ((1+x)/2, weight)])
    near(sum(w for x, w in out), 1.)
    return out


def compare_edges():
    grid = nodes(24)
    for h in (0.001, 0.02, 0.075, log(2/sqrt(3))):
        t = sqrt(expm1(2*h))
        # Dimension two, modular-domain area in the strip |x| <= 1/2.
        modular = 6/pi*(t-atan(t))
        disk = 4*sqrt(2)/pi*h**1.5*fsum(
            w*3*u*u*sqrt(expm1(2*h*u*u)/(2*h*u*u)) for u, w in grid)
        near(modular, disk)
        # Dimension three, multiply probabilities by zeta(3). Integrate
        # the correction from a disk inside the plane Voronoi cell.
        # y = cot(theta_12), L = log(b^3 sin(theta_12)).
        def g(y):
            z = 2*h-log1p(y*y)
            return sum(z**k/factorial(k) for k in range(3, 22))/2
        plane = 2*pi*t*fsum(w*g(t*u) for u, w in grid)
        # Dirichlet(1, 3/2, 2), W2=u^2, W3=(1-u^2)v.
        def phi(z):
            return expm1(z)/z
        radial = 64*sqrt(2)*pi/105*h**3.5*fsum(
            wu*wv*(105/4)*u*u*(1-u*u)**2*v *
            sqrt(phi(2*h*u*u))*phi(2*h*(1-u*u)*v)
            for u, wu in grid for v, wv in grid)
        near(plane, radial)
    print("two- and three-dimensional probabilities: four radii each OK")


def all_angles(n):
    # Integrate the three-cosine law on its entire domain, times zeta(3).
    # c=R*w/2, alpha=R*S*u, beta=S*v. Then G=J^2-S^2*q.
    # Integrating 8*S/G^2 in S from 0 to 1 gives 4/(J^2*(J^2-q)).
    # Reflect (u,v) together, restrict u to [0,1/2], and split at (1-w)/2.
    grid = nodes(n)
    mass = []
    for r, wr in grid:
        for w, ww in grid:
            c = r*w/2
            j2 = 1-c*c
            mid = (1-w)/2
            for lo, hi in ((0., mid), (mid, .5)):
                for a, wa in grid:
                    u = lo+(hi-lo)*a
                    bottom = -.5 + r*r*max(u-mid, 0.)
                    width = .5-bottom
                    total = 0.
                    for b, wb in grid:
                        v = bottom+width*b
                        q = (r*u)**2+v*v-2*c*r*u*v
                        total += wb/(j2-q)
                    mass.append(wr*ww*(hi-lo)*wa*width*4*r*total/j2)
    return fsum(mass)


if __name__ == "__main__":
    geometry()
    coefficients()
    angles()
    compare_edges()
    zeta3 = 2.5*fsum((-1)**(k-1)/(k**3*comb(2*k, k)) for k in range(1, 41))
    for order in (16, 24):
        mass = all_angles(order)/zeta3
        near(mass, 1., tol=1e-9)
        print(f"all-angle mass, order {order}: {mass:.14f}")
