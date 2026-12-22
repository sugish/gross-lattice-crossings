"""Numerical cross-check for poisson-fiber-law.md, sections 5 and 7.

Run python3 -B -O paper/directional/pairs/check_poisson_shape.py.
This compares two integrals and evaluates prime-product main terms.
It does not simulate the sign labels or bound the asymptotic errors.
"""

from math import acos, asin, cos, exp, expm1, fsum, isclose, log, pi, sin, sqrt


def check(x, y, tol=2e-10):
    if not isclose(x, y, rel_tol=0, abs_tol=tol):
        raise ArithmeticError("numerical mismatch", x, y, tol)


def simpson(f, a, b, n):
    h = (b-a)/n
    return h/3 * fsum((1 if i in (0, n) else 4 if i % 2 else 2)*f(a+i*h)
                      for i in range(n+1))


def width_integral(r, a, n):
    """Raw K_r(a). Integrate z^2 min(1,h/z)^r in z first, then y=sin(t)."""
    def section(t):
        h = 2*cos(t)
        area = min(h, a)**3/3
        if h < a:
            area += h**3 * (1 - (h/a)**(r-3))/(r-3)
        return cos(t)*area

    cut = acos(min(1, a/2))
    return 2/pi * (simpson(section, 0, cut, n) + simpson(section, cut, pi/2, n))


def product_cdf(r, a, n):
    """CDF of 2 sqrt(B) W, with B=sin(t)^2 beta(3/2,3/2), W Pareto(r-3)."""
    def density(t):
        if t == 0:
            return 0.0
        return 16/pi * (sin(t)*cos(t))**2 * (-expm1((r-3)*log(2*sin(t)/a)))

    return simpson(density, 0, asin(min(1, a/2)), n) if a else 0.0


def shape_checks():
    errors = []
    for r in (*range(4, 13), 30):
        total = r/(r-3)

        def mass(a):
            fine = width_integral(r, a, 2048)
            check(fine, width_integral(r, a, 1024))
            other = total * product_cdf(r, a, 2048)
            check(other, total * product_cdf(r, a, 1024))
            check(fine, other)
            errors.append(abs(fine-other))
            return fine

        for a in (0, 0.5, 1, 1.8, 1.99, 2.1):
            mass(a)
        k2, k3 = mass(2), mass(3)
        if not total-k2 >= 6/(pi*(r-3)*sqrt(r)):
            raise ArithmeticError("edge lower bound", r)
        for t in (0.25, 1, 2):
            ka = mass(2*exp(t/(r-3)))
            check((total-ka)/(total-k2), exp(-t))
        # At a fixed upper cutoff of three, retain the finite-r correction.
        q = (2/3)**(r-3)
        check((k3-mass(sqrt(6)))/(k3-k2), (sqrt(q)-q)/(1-q))
    print(f"K checks={len(errors)} max absolute difference={max(errors):.2e}")


def example(name, offset, expected, center, predicted):
    """r=12. Interpolate the log excess, and evaluate at its ceiling."""
    top, bottom = 2, 1
    prev = None
    ps = [p for p in range(2, 12000) if all(p % d for d in range(2, int(sqrt(p))+1))]
    for m, p in enumerate(ps[offset:], 1):
        top *= p+2048
        bottom *= 2*(p+1)
        weight = top/bottom
        score = 6/pi**2 * weight
        excess = (12/9)*score
        if excess < 1:
            if m != expected or prev is None or prev <= 1:
                raise ArithmeticError("center", name, m, prev, excess)
            mu = m + log(excess)/(log(prev)-log(excess))
            check(mu, center, 1e-9)
            check(excess, predicted, 1e-9)
            print(f"{name} {mu:.9f} {m} {weight:.9f} {excess:.9f} "
                  f"{excess/(1+excess):.9f} {score/(1+score):.9f}")
            return
        prev = excess
    raise ArithmeticError("prime range too short", name)


def second_center(name, offset):
    """Compare the two interpolated crossings using the exact r=12 tail."""
    r = 12
    # I_j = integral_{-1}^1 (1-v^2)^(j/2) dv satisfies I_j = j I_{j-2}/(j+1).
    area = 2
    for j in range(2, r+1, 2):
        area *= j/(j+1)
    tail = 8*area/(pi*(r-3))
    check(tail, r/(r-3) - width_integral(r, 2, 2048))
    ps = [p for p in range(2, 12000) if all(p % d for d in range(2, int(sqrt(p))+1))]
    log_q = log(12/pi**2)
    targets = [log(tail), log(r/(r-3))]
    roots = []
    for m, p in enumerate(ps[offset:], 1):
        prev = log_q
        log_q += log((p+2**(r-1))/(2*(p+1)))
        if prev+targets[0] > 0 >= log_q+targets[0]:
            roots.append(m + (log_q+targets.pop(0))/(prev-log_q))
            if not targets:
                break
    if len(roots) != 2 or not roots[0] < roots[1]:
        raise ArithmeticError("second crossing", name, roots)
    print(f"{name} outer center={roots[0]:.9f} main center={roots[1]:.9f} "
          f"separation={roots[1]-roots[0]:.9f}")


if __name__ == "__main__":
    shape_checks()
    print("r=12 family mu ceil(mu) T excess_main finite_mix limiting_formula_at_T")
    example("U", 0, 1107, 1106.773251555, 0.895679469)
    example("O", 1, 1094, 1093.740920122, 0.882224869)
    second_center("U", 0)
    second_center("O", 1)
