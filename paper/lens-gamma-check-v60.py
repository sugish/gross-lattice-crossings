"""Check both candidate offsets against first hits for 1 <= A <= 100000.

Run with Python 3, using only the standard library. The first-hit scan
uses factorial valuations. The congruence test uses base-p digits.
"""

LIMIT = 100_000


def first_hits(p, n):
    """Return (K(A), gamma(A)) for each A by scanning r in increasing order."""
    hits = [(0, 0)]
    for r in range(n + 1):
        # Legendre's formula gives g(r) = r + e(r) = 2r - v_p(((p-1)r)!).
        quotient = (p - 1) * r
        g = 2 * r
        while quotient:
            quotient //= p
            g -= quotient
        # g can drop. Record only previously unreached exponents.
        for exponent in range(len(hits), min(n, g + 1) + 1):
            hits.append((r, exponent - g))
        if len(hits) == n + 1:
            return hits
    raise AssertionError(f"p={p} did not cover all exponents")


def digit_sum(p, x):
    total = 0
    while x:
        x, digit = divmod(x, p)
        total += digit
    return total


def exclusions(p, n, delta):
    """Flag r with a witness 0 <= a < Z = (p-1)r. Overlaps count once."""
    w = p - 1
    bound = w * n
    flags = bytearray(n + 1)
    a = 0
    # The full exponent can decrease. Only its monotone lower bound can stop us.
    while p ** (1 + delta + a // w) <= bound:
        modulus = p ** (1 + delta + a // w + digit_sum(p, a) // w)
        for z in range(a + modulus, bound + 1, modulus):
            if z % w == 0:
                flags[z // w] = 1
        a += 1
    return flags


def check(p, n):
    w = p - 1
    hits = first_hits(p, n)
    excluded = [exclusions(p, n, delta) for delta in (0, 1)]
    tested = [0, 0]
    accepted = [0, 0]
    for r in range(n + 1):
        g = r + digit_sum(p, w * r) // w
        for delta in (0, 1):
            exponent = g + delta
            if not 1 <= exponent <= n:
                continue
            tested[delta] += 1
            predicted = not excluded[delta][r]
            if predicted != (hits[exponent] == (r, delta)):
                raise AssertionError(
                    f"p={p} A={exponent} candidate={(r, delta)} "
                    f"first={hits[exponent]} predicted={predicted}"
                )
            accepted[delta] += predicted
    if sum(accepted) != n:
        raise AssertionError(f"p={p} expected {n} first hits, got {accepted}")
    print(f"p={p:2d}  candidates={tested}  first_hits={accepted}  OK")


if __name__ == "__main__":
    print(f"1 <= A <= {LIMIT}, counts ordered by delta = 0, 1")
    for prime in (2, 3, 5, 7, 11):
        check(prime, LIMIT)
