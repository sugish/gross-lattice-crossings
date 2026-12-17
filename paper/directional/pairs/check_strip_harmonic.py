"""Exact checks for the nonconstant harmonic and its reciprocal phase."""

from itertools import product
from math import gcd


def verify():
    cases = 0
    for r in (5, 7, 11, 13):
        q = (13*r**4 + 2*r*r - 3)//12
        for a0, a1 in [(1, 1), (2, 6), (3, 5), (4, 9), (6, 10),
                       (12, 18), (15, 45), (35, 42), (25, 49), (8, 32)]:
            g = gcd(a0, a1)
            d = 4*a0*a1//g
            if d % r == 0:
                continue
            rr = r*r
            for f in range(3, 320, 2):
                if gcd(f, d*r*q) != 1:
                    continue
                n, u = divmod(f, r)
                mod = d*rr*f
                for sign, k, (b0, b1) in product(
                        (1, -1), (-3, -1, 1, 2), [(0, 1), (2, -3), (-3, -3)]):
                    a, ap, K = sign*a0, sign*a1, 2*k

                    def check_side(alpha, offset):
                        b = K*n + offset
                        c = r*offset-K*u
                        value = q*(4*alpha**2 + 2*alpha*b + b*b)
                        lifted = q*(4*alpha**2*rr + 2*alpha*r*c + c*c)
                        original = value*pow(4*alpha, -1, f)
                        if (lifted*pow(4*alpha*rr, -1, f)-original) % f:
                            raise ArithmeticError(("lift", f, alpha, k, offset))
                        correction = q*(2*alpha*r*K + K*K*f + 2*K*c)
                        if (lifted*pow(f, -1, rr) + correction) % rr:
                            raise ArithmeticError(("r squared", f, alpha, k, offset))
                        return original, lifted, pow(4*alpha, -1, rr)

                    x, h, i = check_side(a, b0)
                    y, hp, ip = check_side(ap, b1)
                    ell = q*K*K*(i-ip)
                    constant = 2*q*r*K*(b0*i - b1*ip)
                    T = pow(rr, -1, d)*((a//g)*hp-(ap//g)*h)
                    direct = (x-y)*d*rr
                    real_part = h*(d//(4*a)) - hp*(d//(4*ap))
                    periodic = T*pow(f, -1, d)*rr*f
                    at_r = (ell*(f-2*u)+constant)*d*f
                    if (direct-real_part-periodic-at_r) % mod:
                        raise ArithmeticError(("pair", r, f, a, ap, k, b0, b1))
                    # CRT character in Poisson summation at frequency one.
                    y0 = (f + 1) % d
                    crt = u + r*((y0-u)*pow(r, -1, d) % d)
                    if (crt - r*pow(r, -1, d)*y0 - d*pow(d, -1, r)*u) % (d*r):
                        raise ArithmeticError(("crt", r, d, u))
                    cases += 1
    return cases


def salie():
    """Verify (4) at prime moduli in the cyclotomic ring."""
    count = degenerate = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        chi = [0] + [1 if pow(x, (p-1)//2, p) == 1 else -1 for x in range(1, p)]
        inv = [0] + [pow(x, -1, p) for x in range(1, p)]
        for b, s, v in product(range(1, p), range(p), range(p)):
            # G * chi(-1/(4b)) * S = p * (sum_{j^2=4bs} e_p(jv) - [v=0]).
            # Each coefficient is that of a power of a primitive p-th root.
            coeff = [0]*p
            for y in range(1, p):
                w = chi[y] * chi[-b]
                off = s*y + b*v*v*inv[y]
                for z in range(p):
                    coeff[(off + z*z) % p] += w
            for j in range(p):
                if (j*j - 4*b*s) % p == 0:
                    coeff[(j*v) % p] -= p
            if v == 0:
                coeff[0] += p
            if len(set(coeff)) != 1:
                raise ArithmeticError(("Salie", p, b, s, v))
            count += 1
            degenerate += s == 0 or v == 0
    return count, degenerate


if __name__ == "__main__":
    print("exact phase and CRT checks:", verify())
    print("Salie tests and degenerate cases:", salie())
