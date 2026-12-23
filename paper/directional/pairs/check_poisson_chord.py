"""Reproduce the geometric checks in poisson-chord-shape.md.

Run with python -B -O paper/directional/pairs/check_poisson_chord.py.
These are deterministic floating-point diagnostics of geometric constants.
They do not certify error terms or simulate lattices.
"""

from math import fsum, gamma, isclose, log, pi, sqrt


def check_close(name, actual, target, tol):
    if not isclose(actual, target, rel_tol=tol, abs_tol=tol):
        raise ArithmeticError(f"{name} gave {actual:.12g}, expected {target:.12g}")


def square_moment(m, central):
    """E[U^(2m)] from the two independent absolute coordinate differences."""
    # For T = |X-X'| on the unit interval, E[T^(2k)] = 2/((2k+1)(2k+2)).
    # In the binomial expansion of ((T1^2+T2^2)/2)^m start with the
    # central probability, then pair symmetric terms to avoid overflow.
    def coordinate(k):
        return 2 / ((2 * k + 1) * (2 * k + 2))

    def terms():
        k = m // 2
        weight = central[k]  # m is even in these trials
        yield weight * coordinate(k) ** 2
        for j in range(k + 1, m + 1):
            weight *= (m + 1 - j) / j
            yield 2 * weight * coordinate(j) * coordinate(m - j)

    return fsum(terms())


def edge_ratios(m, a):
    """Finite sums for the edge factors divided by their leading equivalents."""
    if m <= 0 or m % 2 or a <= 1:
        raise ValueError("Use positive even m and a > 1")
    r = 2 * m + 3
    # central[j] = binom(2j,j)/4^j. Integrate sin^(2m+4) on [0,pi].
    central = [1.0]
    for j in range(1, m + 3):
        central.append(central[-1] * (1 - 0.5 / j))
    disk = 8 * central[m + 2] / (r - 3)

    # Binomial expansion of (cos^2(phi) + a^(-4)*sin^2(phi))^m.
    angular = fsum(central[j] * central[m - j] * a ** (-4 * j)
                   for j in range(m + 1))
    ellipse = angular * disk
    square = r * (r - 1) / (2 * (r - 3)) * square_moment(m, central)
    return (disk * r ** 1.5 / (8 * sqrt(2 / pi)),
            ellipse * r ** 2 * pi * sqrt(1 - a ** -4) / 16,
            square * r ** 3 / 32)


def pair_volume(p, eps, mesh=200):
    """Lebesgue volume of ordered pairs in E_p with distance > 2(1-eps)."""
    # Reflect the second point and integrate in the average height y
    # and the height difference d, with Jacobian one. The norm bound
    # gives |y_i| <= (4 eps)^(1/p), and the parallelogram law gives
    # |d| <= sqrt(8 eps). Both signs of y and d contribute equally.
    ymax = (4 * eps) ** (1 / p)
    dmax = min(2 * ymax, sqrt(8 * eps))
    if 4 * ((1 - eps) ** 2 - ymax ** 2) <= 1:
        raise ValueError("Use a smaller deficit for the two-corner formula")

    def half_width(y):
        return sqrt(max(0, 1 - y * y - abs(y) ** p))

    def row(i):
        y = ymax * (i + 0.5) / mesh
        threshold = 2 * sqrt((1 - eps) ** 2 - y * y)
        # At these heights the required absolute horizontal sum exceeds
        # one. In the rectangle of horizontal coordinates the admissible
        # area is the sum of two congruent right triangle areas.
        for j in range(mesh):
            delta = dmax * (j + 0.5) / (2 * mesh)
            gap = half_width(y + delta) + half_width(y - delta) - threshold
            yield max(0, gap) ** 2

    return 4 * ymax * dmax / mesh ** 2 * fsum(fsum(row(i)) for i in range(mesh))


def main():
    print("r        disk ratio   ellipse ratio (a=1.35)   square ratio")
    for m in (100, 1000, 10000, 100000):
        ratios = edge_ratios(m, 1.35)
        print(f"{2*m+3:6}   {ratios[0]:.8f}   {ratios[1]:.8f}               {ratios[2]:.8f}")
        for name, ratio in zip(("disk", "ellipse", "square"), ratios):
            check_close(name, ratio, 1, 4 / m)

    # In E_2 put t_+ = (t1+t2)/sqrt(2), t_- = (t1-t2)/sqrt(2).
    # The limiting region has radial simplex area 2(1-rho^2)^2 for
    # rho^2 = (t_+^2 + 2*t_-^2)/4. Integrating over the ellipse gives
    # 4*sqrt(2)*pi/3. Include both poles and divide by squared area.
    area = pi / sqrt(2)
    c2 = 2 * (4 * sqrt(2) * pi / 3) / area ** 2
    a2 = c2 * gamma(4) / 2
    check_close("K_2 ellipse constant", a2, 16 * sqrt(2) / pi, 1e-13)
    print(f"K_2 edge constant from the scaled volume = {a2:.8f}")

    # The unknown area factor cancels from the log slope for each p.
    print("p        measured edge exponent   predicted")
    lo, hi = 2 ** -32, 2 ** -24
    for p in (1, 1.5, 2, 3, 4):
        v_lo, v_hi = pair_volume(p, lo), pair_volume(p, hi)
        slope = log(v_hi / v_lo) / log(hi / lo) - 1
        predicted = 1 + 2 / p if p <= 2 else 1.5 + 1 / p
        print(f"{p:3}      {slope:.6f}                 {predicted:.6f}")
        if not isclose(slope, predicted, rel_tol=0, abs_tol=0.0005):
            raise ArithmeticError(f"unexpected edge exponent {slope} for p={p}")
        if p == 2:
            check_close("K_2 Cartesian integral", v_lo / lo ** 3 / area ** 2,
                        c2, 0.0001)


if __name__ == "__main__":
    main()
