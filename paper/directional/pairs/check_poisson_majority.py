"""Numerical checks for the three-dimensional majority constants.

Run python3 -B -O paper/directional/pairs/check_poisson_majority.py

Use reduced planar shapes and direct disk areas for area thresholds.
For full coverage also integrate in the two frame lengths and their angle.
These are floating-point quadratures. They do not simulate the Haar tail,
prove the limiting argument, or establish a bound below a strict majority.
"""

from math import atan2, cos, fsum, isclose, pi, sin, sqrt


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(*detail)


def near(x, y):
    check(isclose(x, y, rel_tol=2e-10, abs_tol=1e-11), "quadrature", x, y)


def simpson(f, end, n):
    check(n > 0 and n % 2 == 0, "subintervals", n)
    step = end/n
    return step/3 * fsum((1 if i in (0, n) else 4 if i % 2 else 2)*f(i*step)
                         for i in range(n+1))


# The tail after n terms is between 1/(2(n+1)^2) and 1/(2n^2).
n0 = 20000
zeta3 = fsum(k**-3 for k in range(1, n0+1)) + (n0**-2 + (n0+1)**-2)/4


def full_shape(n):
    # Shape (x,y) in the modular domain, x>=0 by reflection.
    # For a unit-area cell R^2=(x^2+y^2)((1-x)^2+y^2)/(4 y^3).
    # Integrate (2/zeta(3)) R^-6 dx dy/y^2 using t=1/y^2.
    def column(x):
        def inner(t):
            return t/((1+x*x*t)*(1+(1-x)**2*t))**3
        return simpson(inner, 1/(1-x*x), n)
    return 128/zeta3 * simpson(column, 0.5, n)


def full_frame(n):
    # x=shorter/longer, t=absolute cosine. The cap on the longer
    # length is 2 sqrt((1-t^2)/(1+x^2-2xt)). Integrate its fifth-power
    # volume element before integrating the shape, keeping both signs.
    def column(x):
        return x*x * simpson(lambda t: ((1-t*t)/(1+x*x-2*x*t))**3, x/2, n)
    return 256/zeta3 * simpson(column, 1, n)


def strip_radius(t, level):
    """Return z=2R sqrt(t), where t=1/y is the squared short length.

    A disk with z<=1 cannot overlap the next horizontal row. For z>=t
    its covered area equals the integral of sqrt(z^2-t^2 x^2) for 0<=x<=1.
    This integral is increasing in z and equals pi*t/4 at z=t.
    """
    def covered(z):
        if t == 0:
            return z
        b = sqrt((z-t)*(z+t))
        return (b+z*z*atan2(t, b)/t)/2

    left, right = t, 1.0
    check(covered(left) <= level+1e-14 and covered(right) >= level-1e-14, "bracket")
    for _ in range(56):
        z = (left+right)/2
        if covered(z) < level:
            left = z
        else:
            right = z
    near(covered(right), level)
    return right


def threshold(level, n):
    # t=1/y changes dy/y^2 to -dt. The modular domain has width one
    # until t=1, then width 1-2 sqrt(1-1/t^2). Use t=sec(angle) there.
    check(0.5 <= level <= pi/4, "threshold", level)
    end = 4*level/pi
    top = simpson(lambda a: (1-2*sin(a))*sin(a)/cos(a)**2, pi/6, n)
    near(1+top, pi/3)
    unwrapped = (1-end+top)*(pi/level)**3

    def inner(v):
        # The substitution t=end*(1-v^2) smooths the first contact.
        t = end*(1-v*v)
        z = strip_radius(t, level)
        return 2*end*v*64*t**3/z**6

    wrapped = simpson(inner, 1, n)
    return 2/zeta3*(unwrapped+wrapped)


def main():
    full = (pi*pi+16)/(2*zeta3)
    for n in (256, 512):
        shape, frame = full_shape(n), full_frame(n)
        near(shape, full)
        near(frame, full)
        print(f"n={n} full by shape={shape:.10f} by frame={frame:.10f}")
    previous = None
    for a in (0.5, 0.55, 0.625, 0.75, pi/4):
        closed = (2*pi**4 - (9*pi**2 + 48)*a)/(3*zeta3*a**3)
        coarse, fine = threshold(a, 512), threshold(a, 1024)
        near(coarse, fine)
        near(fine, closed)
        check(fine > full and (previous is None or fine < previous), "monotonicity")
        previous = fine
        print(f"a={a:.9f} area inversion={fine:.10f} formula={closed:.10f}")
    print(f"perfect / strict majority = {full/threshold(0.5, 1024):.10f}")


if __name__ == "__main__":
    main()
