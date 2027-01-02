"""Check 100 base-p digits of p * lambda_0 by two independent methods.

Run with Python 3. The bounds include the infinite tails. A successful
finite comparison does not by itself prove the infinite identity.
"""

from fractions import Fraction


DIGITS = 100
BLOCKS = DIGITS + 20


def density(p, delta):
    """Disjoint excluded classes from v60, with the geometric tail."""
    w = p - 1
    kept = []
    upper = Fraction(1)
    for a in range(w * BLOCKS):
        if any((a - b) % modulus == 0 for b, modulus in kept):
            continue
        digit_sum = 0
        x = a
        while x:
            x, digit = divmod(x, p)
            digit_sum += digit
        modulus = p ** (1 + delta + a // w + digit_sum // w)
        kept.append((a, modulus))
        upper -= Fraction(1, modulus)
    return upper - Fraction(1, p ** (BLOCKS + delta)), upper


def record_digits(p):
    """Count strict records of f_t, independently using Legendre's formula."""
    digits = [0] * DIGITS
    for t in range(p - 1):
        best = -1
        # f_t(r) >= r, so no later r can give a digit below DIGITS.
        for r in range(DIGITS):
            x = (p - 1) * r + t
            n = 2 * r  # f_t(r) = 2r - v_p(((p-1)r+t)!)
            while x:
                x //= p
                n -= x
            if n > best:
                best = n
                if n < DIGITS:
                    digits[n] += 1
    return digits


def rounded(bounds):
    """Both endpoints must round to the same ten decimal places."""
    lo, hi = bounds
    scale = 10**10
    value = round(lo * scale)
    assert value == round(hi * scale)
    return f"{value // scale}.{value % scale:010d}"


def check(p):
    lo0, hi0 = density(p, 0)
    lo1, hi1 = density(p, 1)
    assert lo0 + lo1 <= 1 <= hi0 + hi1
    digits = record_digits(p)
    prefix = 0
    for d in digits:
        assert 0 <= d < p
        prefix = p * prefix + d
    # The omitted digits contribute at most p^(-DIGITS).
    # Each scaled density interval lies strictly inside the prefix interval.
    scale = p ** (DIGITS + 1)
    for lo, hi in ((lo0, hi0), (1 - hi1, 1 - lo1)):
        assert prefix < lo * scale <= hi * scale < prefix + 1
    print(f"p={p:2d}  lambda_0={rounded((lo0, hi0))}  lambda_1={rounded((lo1, hi1))}")
    print(f"  d[0:{DIGITS}] =", "".join("0123456789A"[d] for d in digits), "OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print("Strict records by value, in base p (A = 10)")
    for prime in (2, 3, 5, 7, 11):
        check(prime)
