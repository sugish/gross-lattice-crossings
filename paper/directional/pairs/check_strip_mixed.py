"""Small local tests for strip-character-order.md, Section 1, equations (3)–(4).

Run with Python 3 and no third-party packages. The period and exponent
checks are exact. The complete sums use Python complex (binary64)
arithmetic. Their comparison with 2 sqrt(p^k) is a numerical diagnostic
with an absolute tolerance on the normalized sum, without a certified
roundoff bound. The general estimates require the paper argument.

We count test instances, including repeated characters when distinct
sample exponent labels give the same residue modulo phi. Both shift
units and all additive frequencies are included for each sample.
"""

from cmath import exp, pi
from fractions import Fraction
from math import sqrt

PRIMES = (3, 5, 7, 11, 13)
TOLERANCE = 1e-6


def check_exponents():
    """Compute savings in powers of R before the subpower losses."""
    h, a, b = Fraction(1999, 1000), Fraction(148, 100), Fraction(425, 1000)
    c = Fraction(6, 10)
    shift = h - a - b
    holder = (h + a - max(4 - 3 * b, (4 + c) / 2 + b)) / 8
    cubefull = min(Fraction(3, 10), h - Fraction(36, 10) / 2) / 2
    sparse = min(shift, holder, cubefull) - Fraction(18, 100) / 2 - Fraction(1, 1000)
    values = shift, holder, cubefull, sparse
    expected = (Fraction(47, 500), Fraction(377, 4000),
                Fraction(199, 2000), Fraction(3, 1000))
    if values != expected:
        raise ArithmeticError(("parameter savings", values))
    return values


def unit_logs(p, modulus, phi):
    """Find the first generator and its discrete log table by enumeration."""
    # For these primes all prime factors of phi are in this list.
    factors = [ell for ell in (2, *PRIMES) if phi % ell == 0]
    generator = next(t for t in range(2, modulus) if t % p and all(
        pow(t, phi // ell, modulus) != 1 for ell in factors))
    table = {pow(generator, i, modulus): i for i in range(phi)}
    if len(table) != phi:
        raise ArithmeticError(("bad generator", p, modulus))
    return table


def check_local_sums():
    period_cases = 0
    sum_cases = 0
    maximum = 0.0
    for p in PRIMES:
        for a in range(1, 8):
            modulus = p ** a
            if modulus > 20000:
                continue
            phi = modulus - modulus // p
            logs = unit_logs(p, modulus, phi)
            for u in sorted({1, phi - 1, phi // 2 + 2, phi // 2}):
                # Character value exp(2 pi i u log(x) / phi) on units.
                # At p remove the principal character. At p^a, a >= 2,
                # primitivity is equivalent to p not dividing u.
                if (a == 1 and u % phi == 0) or (a >= 2 and u % p == 0):
                    continue
                # For a >= 3 the chosen step D is divisible by p.
                # The case d = a is a separate unit indicator in the paper.
                for d in range(int(a >= 3), a):
                    k = a - d
                    period = p ** k
                    if period > 800:
                        continue
                    roots = [exp(2j * pi * i / period) for i in range(period)]
                    for unit in (1, p - 1):
                        w = unit * p ** d
                        # G(x) = psi(x+w) conjugate(psi(x)). None means
                        # zero, including either argument being a nonunit.
                        phases = [
                            (u * (logs[(x + w) % modulus] - logs[x])) % phi
                            if x % p and (x + w) % p else None
                            for x in range(modulus)
                        ]
                        if any(z != phases[x % period] for x, z in enumerate(phases)):
                            raise ArithmeticError(("period", p, a, d, u, w))
                        period_cases += 1
                        values = [
                            0j if z is None else exp(2j * pi * z / phi)
                            for z in phases[:period]
                        ]
                        for t in range(period):
                            # Positive additive sign, as in (4).
                            total = sum(value * roots[(x * t) % period]
                                        for x, value in enumerate(values))
                            ratio = abs(total) / sqrt(period)
                            if not ratio < 2 + TOLERANCE:
                                raise ArithmeticError(("sum", p, a, d, u, w, t, ratio))
                            maximum = max(maximum, ratio)
                            sum_cases += 1
    if (period_cases, sum_cases) != (370, 30750):
        raise ArithmeticError(("coverage", period_cases, sum_cases))
    return period_cases, sum_cases, maximum


if __name__ == "__main__":
    print("Exact savings (shift, Holder, cubefull, sparse):",
          *(str(s) for s in check_exponents()))
    n_period, n_sum, max_ratio = check_local_sums()
    print("Exact period tests:", n_period)
    print("Numerical complete sums:", n_sum)
    print(f"Largest observed |sum| / sqrt(period): {max_ratio:.9f}")
