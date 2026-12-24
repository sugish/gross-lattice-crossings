"""Non-certified binary64 replay. Run python -B -O check_partition_threshold.py.

For f(y)=-log(1-exp(-y)), I(t)=int_0^1 f(tx) dx, termwise integration
gives t I(t)=pi^2/6-Li_2(exp(-t)). At the minimum B=1/2-I'(t), hence
H=2I(t)-f(t). Its derivative in t is -t I''(t)<0, with limits infinity
and zero. The series tail after N terms is at most q^(N+1)/((N+1)^2(1-q))
for q=exp(-t). The bracket avoids small t. Float rounding is not bounded.
"""

from math import exp, fsum, log, log1p, pi


def values(t, terms):
    q = exp(-t)
    integral = (pi**2 / 6 - fsum(q**j / j**2 for j in range(1, terms + 1))) / t
    end = -log1p(-q)
    return 2 * integral - end, 0.5 + (integral - end) / t


def solve(d, terms):
    target = (d - 1) * log(2)
    lo, hi = 0.5, 8.0
    if not values(lo, terms)[0] > target > values(hi, terms)[0]:
        raise ArithmeticError("missing bracket")
    for _ in range(64):
        t = (lo + hi) / 2
        if values(t, terms)[0] > target:
            lo = t
        else:
            hi = t
    t = (lo + hi) / 2
    height, b = values(t, terms)
    if not (b > 0.5 and abs(height - target) < 1e-13):
        raise ArithmeticError("stationarity check failed")
    return t, b


if __name__ == "__main__":
    print("d  t               B  (non-certified)")
    for d in (2, 3, 4):
        t, b = solve(d, 192)
        t0, b0 = solve(d, 96)
        if not max(abs(t - t0), abs(b - b0)) < 1e-13:
            raise ArithmeticError("truncation comparison failed")
        print(f"{d}  {t:.12f}  {b:.12f}")
