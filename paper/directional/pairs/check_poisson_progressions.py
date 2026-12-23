"""Check finite product centers on seven lists of effective primes.

Run python3 -B -O paper/directional/pairs/check_poisson_progressions.py

The first center mu solves D=1. The exact second center nu_f solves Q R_r=1.
Both use linear interpolation of the logarithm. In poisson-window-shape.md
nu denotes the asymptotic approximation to nu_f. For relative density alpha
among primes the prediction is w/(mu log mu) -> d_star/alpha and similarly
for nu_f. The predicted gap is independent of alpha.

Outward-rounded calculations enclose each finite center. The limiting
constants and comparisons use ordinary floating point. This tests the
product and geometric kernel only. No lattice moments or transfer errors
are estimated here.
"""

from array import array
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import isqrt, log, log1p, pi, sqrt


DOWN = Context(prec=48, rounding=ROUND_FLOOR)
UP = Context(prec=48, rounding=ROUND_CEILING)
ORDERS = (11, 12, 16, 21)


def no_cube_root(p):
    """For p=1 mod 3 the cube subgroup of F_p^* has index three."""
    return p % 3 == 1 and pow(2, (p-1)//3, p) != 1


def families(ps):
    """Return a name, an effective prime sequence, and its relative density."""
    for p in ps:
        if p >= 500:
            break
        if no_cube_root(p) != all((t**3-2) % p for t in range(p)):
            raise ArithmeticError("cubic test", p)
    # U uses order 4 for p=2.
    yield "U", ps, 1
    for name, modulus, residue, alpha in (
        ("O", 2, 1, 1), ("1mod4", 4, 1, 0.5), ("3mod4", 4, 3, 0.5),
        ("1mod3", 3, 1, 0.5), ("1mod5", 5, 1, 0.25),
    ):
        yield name, array("I", (p for p in ps if p % modulus == residue)), alpha
    yield "cubic", array("I", filter(no_cube_root, ps)), 1/3


def primes(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p)//p)
    return array("I", (i for i, flag in enumerate(flags) if flag))


def machin():
    """Bracket pi with consecutive alternating sums of each arctangent."""
    def atan(n):
        lower = sum(Fraction((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(40))
        return lower, lower + Fraction(1, 81*n**81)

    a, b = atan(5)
    c, d = atan(239)
    return 16*a - 4*d, 16*b - 4*c


def enclose(lo, hi):
    return DOWN.divide(lo.numerator, lo.denominator), UP.divide(hi.numerator, hi.denominator)


def kernel(r, pi_bounds):
    """Compute K_r(2) via I_j = integral from -1 to 1 of (1-v^2)^(j/2).

    I_0=2, I_1=pi/2. Integration by parts gives I_j=j I_{j-2}/(j+1).
    Integrating in the radius at fixed v gives K_r(2)=(r-8 I_r/pi)/(r-3).
    """
    a, b = pi_bounds
    lo, hi = (a/2, b/2) if r % 2 else (Fraction(2), Fraction(2))
    for j in range(2 + r % 2, r + 1, 2):
        lo, hi = j*lo/(j+1), j*hi/(j+1)
    return (r - 8*hi/a)/(r-3), (r - 8*lo/b)/(r-3)


def log_difference(a, b):
    # Decimal.ln is correctly rounded to nearest regardless of rounding mode.
    return (DOWN.subtract(DOWN.next_minus(DOWN.ln(a[0])), UP.next_plus(UP.ln(b[1]))),
            UP.subtract(UP.next_plus(UP.ln(a[1])), DOWN.next_minus(DOWN.ln(b[0]))))


def interpolate(m, previous, current, target):
    """Q(m-1)>target>Q(m). Write the root as m-1+x/(x+y) with x,y>0."""
    x, X = log_difference(previous, target)
    y, Y = log_difference(target, current)
    if min(x, y) <= 0:
        raise ArithmeticError("unresolved crossing", m)
    lo = DOWN.add(m-1, DOWN.divide(x, UP.add(x, Y)))
    hi = UP.add(m-1, UP.divide(X, DOWN.add(X, y)))
    if not 0 <= UP.subtract(hi, lo) < Decimal("1e-32"):
        raise ArithmeticError("wide enclosure", m, lo, hi)
    if f"{lo:.9f}" != f"{hi:.9f}":
        raise ArithmeticError("ambiguous rounding", m)
    return lo


def centers(r, sequence, pi_bounds):
    a, b = pi_bounds
    w = 2**(r-1)
    total = Fraction(r, r-3)
    k_lo, k_hi = kernel(r, pi_bounds)
    if not 1 < k_lo <= k_hi < total:
        raise ArithmeticError("kernel", r)
    # Q first crosses 1/(total-K_r(2)), then 1/total on its decreasing limb.
    targets = (enclose(1/(total-k_lo), 1/(total-k_hi)), enclose(1/total, 1/total))
    q = enclose(12/(b*b), 12/(a*a))
    roots = []
    for m, p in enumerate(sequence, 1):
        previous = q
        q = (DOWN.divide(DOWN.multiply(q[0], p+w), 2*(p+1)),
             UP.divide(UP.multiply(q[1], p+w), 2*(p+1)))
        # The successive ratios decrease. A start above both thresholds
        # therefore gives exactly one downward crossing of each.
        if m == 1 and q[0] <= targets[0][1]:
            raise ArithmeticError("start below threshold", r, p)
        while q[0] <= targets[len(roots)][1]:
            roots.append(interpolate(m, previous, q, targets[len(roots)]))
            if len(roots) == 2:
                outer, main = roots
                if not outer < main:
                    raise ArithmeticError("center order", r)
                return main, outer
    raise ArithmeticError("prime table too short", r)


def constants():
    lo, hi = 0.0, 1.0
    for _ in range(60):
        d = (lo+hi)/2
        if (1+d)*log1p(d) - d*log(d) < log(2):
            lo = d
        else:
            hi = d
    return d, log(2)-log1p(d), 8*sqrt(2/pi)


def main():
    lists = tuple(families(primes(6 * 2**(max(ORDERS)-1))))
    pi_bounds = machin()
    d, theta, a0 = constants()
    print(f"d_star={d:.11f} theta={theta:.11f} A0={a0:.11f}")
    print("r list alpha mu nu_f scaled_mu scaled_nu gap predicted_gap gap_minus_prediction")
    # Independent checkpoints from the existing unfiltered and odd-prime replays.
    reference = {"U": (1106.773252, 1102.791639), "O": (1093.740920, 1089.741571)}
    for r in ORDERS:
        w = 2**(r-1)
        expected = (1.5*log(r) - log(a0))/theta
        for name, seq, alpha in lists:
            mu, nu_f = centers(r, seq, pi_bounds)
            if r == 12 and name in reference:
                if (round(float(mu), 6), round(float(nu_f), 6)) != reference[name]:
                    raise ArithmeticError("r=12 checkpoint", name)
            s, t = (alpha*w/(float(z)*log(float(z))) for z in (mu, nu_f))
            gap = float(mu-nu_f)
            print(f"{r} {name:5} {alpha:.2f} {mu:.9f} {nu_f:.9f} {s:.6f} {t:.6f} "
                  f"{gap:.6f} {expected:.6f} {gap-expected:+.6f}")
    print("scaled_x = alpha*w/(x log x). Finite center enclosure widths < 1e-32.")


if __name__ == "__main__":
    main()
