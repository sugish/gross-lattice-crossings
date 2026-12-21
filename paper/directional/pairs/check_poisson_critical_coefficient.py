"""Enclose one numerical coefficient only, with rational arithmetic.

Run with python -B -O paper/directional/pairs/check_poisson_critical_coefficient.py.

For x = 1/(1+d), expand 1/(d+t) = sum_{j>=1} x^j (1-t)^(j-1).
Integrating gives L = log(1+1/d). With the factor log(1/t) we get
I = sum H_j x^j/j by nonnegative integration, since
integral_0^1 (1-t)^(j-1) log(1/t) dt
  = (1/j) integral_0^1 (1-(1-u)^j) du/u = H_j/j.
Both tails are bounded by x^(N+1)/(1-x) because H_j <= j.
This does not assert a transition theorem for moments.
"""

from fractions import Fraction as Q


def series(x):
    if not 0 < x < 1:
        raise ArithmeticError("series argument")
    harmonic = log_sum = integral = Q(0)
    power = Q(1)
    for j in range(1, 181):
        power *= x
        harmonic += Q(1, j)
        log_sum += power / j
        integral += harmonic * (power / j)
    return log_sum, integral, power * x / (1 - x)


def enclose(label, lo, hi, left, right):
    if not Q(left) < lo <= hi < Q(right):
        raise ArithmeticError(label)
    print(f"{left} < {label} < {right}")


def verify():
    left, right = "0.29381537334041549", "0.29381537334041550"
    a, b = Q(left), Q(right)
    x, y = 1 / (1 + a), 1 / (1 + b)
    lx, ix, rx = series(x)
    ly, iy, _ = series(y)

    # Independently locate D = d_* by f(d) = -log(x) + d L.
    # Here f'(d) = L > 0 and the log sum at z equals -log(1-z) up to its tail.
    p, _, rp = series(1 - x)
    q, _, _ = series(1 - y)
    h, _, rh = series(Q(1, 2))
    if not p + rp + a * (lx + rx) < h < h + rh < q + b * ly:
        raise ArithmeticError("root bracket")
    print(f"{left} < D < {right}")

    # Both positive series increase with their argument, y < 1/(1+D) < x.
    enclose("L", ly, lx + rx, "1.48239919761509335", "1.48239919761509339")
    enclose("I", iy, ix + rx, "2.12034725202160632", "2.12034725202160638")
    enclose("B", 1 + iy / (lx + rx), 1 + (ix + rx) / ly,
            "2.43034835382591516", "2.43034835382591523")


if __name__ == "__main__":
    verify()
