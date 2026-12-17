'''Integer tests for the divisor congruence in high-count.md.'''

from math import gcd


def square_divisor(g):
    '''The least b such that g divides b**2, using trial division.'''
    b = 1
    p = 2
    while p * p <= g:
        while g % p == 0:
            g //= p
            b *= p
            if g % p == 0:
                g //= p
        p += 1
    return b * g


def check():
    total = shared = repeated = common_quotient = 0
    rows = [(13 * r**4 + 2 * r**2 - 3) // 12 for r in (5, 7, 11, 37, 73)]
    for q in rows + [9, 27, 45, 75, 225, 343]:
        for m in range(1, 150, 2):
            g = gcd(m, q)
            f = m // g
            b = square_divisor(g)
            c = b * b // g
            if gcd(q // g, f) != 1 or c > b:
                raise ArithmeticError(("quotient", q, m))
            for j in range(-24, 25):
                if (j * j % g == 0) != (j % b == 0):
                    raise ArithmeticError(("square condition", q, m, j))
                z = j // b
                target = (3*q*pow(4, -1, f) + b*z
                          - c*pow(q // g, -1, f)*z*z) % f
                for ell in range(1, 18):
                    n = 3*q*q + 4*q*(j-ell) - 4*j*j
                    if n % 4 != 3 or (n % m == 0) != (j % b == 0 and ell % f == target):
                        raise ArithmeticError(("equivalence", q, m, j, ell))
                    total += 1
                    shared += g > 1
                    repeated += c != g
                    common_quotient += gcd(g, f) > 1
    return total, shared, repeated, common_quotient


if __name__ == "__main__":
    print("congruence, g>1, nonsquarefree g, gcd(g,f)>1:", check())
