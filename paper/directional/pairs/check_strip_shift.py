"""Exact finite checks for strip-character-shift.md, Sections 1 and 3.

Run with Python 3 and no third-party packages. We count ordered tuples,
including diagonal pairs. The tests use half-open integer intervals.
They check two intermediate counting inequalities and the exponent
arithmetic. They do not establish Poisson summation, the analytic
estimates, or the general theorem.
"""

from collections import Counter
from fractions import Fraction
from math import gcd


def ceil_div(n, d):
    return (n + d - 1) // d


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def check_block(g, u_size, x_length, t_start, t_length, roots):
    """Count solutions of u t^2 = u' t'^2 mod g in the same u interval."""
    units = [t for t in range(t_start, t_start + t_length) if gcd(t, g) == 1]
    count = 0
    for left in range(u_size, 2 * u_size, x_length):
        right = min(2 * u_size, left + x_length)
        masses = Counter(u * t * t % g
                         for u in range(left, right) if gcd(u, g) == 1
                         for t in units)
        count += sum(value * value for value in masses.values())

    # For a fixed pair t, t', an admissible h = u' - u is divisible
    # by a. There are at most ceil(U a/g) choices of u per h, also
    # when a = g and the reduced congruence imposes no restriction.
    losses = Counter(gcd(g, t*t - s*s) for t in units for s in units)
    bound = sum(weight * (1 + 2 * ((x_length - 1) // a))
                * ceil_div(u_size * a, g) for a, weight in losses.items())
    inputs = (g, u_size, x_length, t_start, t_length)
    if count > bound:
        raise ArithmeticError(("collision bound", inputs, count, bound))

    # Sum the gcd via the divisors of g. For t a unit, the number
    # of solutions of s^2 = t^2 mod m equals that for s^2 = 1.
    gcd_total = sum(a * weight for a, weight in losses.items())
    gcd_bound = len(units) * sum(
        m * root_count * ceil_div(t_length, m)
        for m, root_count in roots.items()
    )
    if gcd_total > gcd_bound:
        raise ArithmeticError(("gcd bound", inputs, gcd_total, gcd_bound))


def check_intervals():
    cases = 0
    for g in (3, 5, 9, 15, 21, 25, 27, 35, 45, 63, 75, 105, 125, 225):
        roots = {m: sum(1 for y in range(m) if (y*y - 1) % m == 0)
                 for m in divisors(g)}
        for m, root_count in roots.items():
            omega = sum(1 for p in divisors(m) if len(divisors(p)) == 2)
            if root_count != 2 ** omega:
                raise ArithmeticError(("unit roots", m, root_count, omega))
        for u_size in (g, 2*g + 1):
            for x_length in (1, 7, 19, g + 2):
                for t_length in (1, 5, g + 4):
                    for start in (-8, 0, g - 4):
                        check_block(g, u_size, x_length, start, t_length, roots)
                        cases += 1
    if cases != 1008:
        raise ArithmeticError(("number of cases", cases))
    return cases


def check_saving():
    # In equation (3) of the note, XY = H^2 and Y is at least a
    # constant times H. The exponents below ignore constant factors.
    h = Fraction("0.249875")
    x_min = Fraction("0.3754") - Fraction("0.250125")
    rounding_cost = Fraction("0.000125")
    if h + x_min != Fraction("0.37515") or 3*h != Fraction("0.749625"):
        raise ArithmeticError("exponents in the two terms")

    def saving(b):
        return -max(b - h - x_min, 2*b - 3*h) / 2 - rounding_cost

    target = Fraction("0.3745")
    endpoint = min(h + x_min - 2*rounding_cost, 3*h/2 - rounding_cost)
    if endpoint != Fraction("0.3746875") or saving(endpoint) != 0:
        raise ArithmeticError(("endpoint", endpoint))
    if saving(target) != Fraction(3, 16000):
        raise ArithmeticError(("saving", saving(target)))
    return saving(target), endpoint


if __name__ == "__main__":
    print("Exact interval tests:", check_intervals())
    gain, cutoff = check_saving()
    print("Saving at b = 0.3745:", gain)
    print("Strict upper endpoint for b:", cutoff)
