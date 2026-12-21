"""Exact certificate for sections 1 and 4 of frobenius-cutoff.md."""

from fractions import Fraction as F
from math import factorial


def check_benchmark():
    z = sum(F(1, j) for j in range(1, 25)) - F(1, 50)
    exp_upper = sum(z**i / factorial(i) for i in range(25)) + 2 * z**25 / factorial(25)
    log_upper = sum(F(2, j * 3**j) for j in range(1, 12, 2)) + F(9, 4 * 13 * 3**13)
    integral = sum(
        F((-1) ** (i + j + 1), i * 2 ** (2 + j))
        * F(2, (1 + i + j) * (2 + i + j) * (3 + i + j))
        for i in range(1, 5)
        for j in range(4)
    )
    if not (exp_upper < F(300, 7) and log_upper < F(69315, 100000)):
        raise ArithmeticError("failed Taylor bounds")
    if integral != F(2033, 138240) or C * (F(15, 4) - F(9, 2) * log_upper + integral) <= F(9, 25):
        raise ArithmeticError("failed Dickman benchmark")


C = F(14, 25)


def integral_piece(t):
    u = max(0, t - 1)
    return (max(0, t) ** 3 - u**3 - 3 * u**2) * F(1, 6)


def psi(y):
    return (integral_piece(F(18, 5) - y) + integral_piece(F(12, 5) - y)) / 2 - integral_piece(2 - y)


def check(h, H, y, Y, depth=0):
    """Cover the closed rectangle [h,H] x [y,Y]."""
    if 4 * h > 3 * Y:
        return 1, depth
    p = u = F(9, 50) / H
    for _ in range(3):
        p = u * (1 - p) / (1 - 2 * p)
    a = min(F(1, 2), 2 * H / (3 * y))
    R = C * max(0, h - 1 - max(F(0), h - 2)**2 / 2 - a / 3 - a**2 / (12 * (h - a)))
    L = C * min(1, 2 * h / 3) * psi(Y) / Y
    if 2 * p + 3 * L > 4 * (1 - p - R) / (3 * y):
        return 1, depth
    if depth >= 30:
        raise ArithmeticError(f"unresolved rectangle {h}, {H}, {y}, {Y}")
    if 5 * (H - h) > Y - y:
        s = (h + H) / 2
        m, i = check(h, s, y, Y, depth + 1)
        n, j = check(s, H, y, Y, depth + 1)
    else:
        s = (y + Y) / 2
        m, i = check(h, H, y, s, depth + 1)
        n, j = check(h, H, s, Y, depth + 1)
    return m + n, max(i, j)


if __name__ == "__main__":
    check_benchmark()
    leaves, depth = check(F(27, 25), F(11, 4), F(36, 25), F(11))
    print(f"Dickman benchmark verified, {leaves} leaves, maximum depth {depth}")
