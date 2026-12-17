'''Exact finite checks for the character projection in strip-balanced-characters.md.'''

from math import gcd


def divisors(q):
    return [d for d in range(1, q + 1) if q % d == 0]


def check(q):
    ds = divisors(q)
    primes = [d for d in ds if len(divisors(d)) == 2]
    units = [t for t in range(1, q) if gcd(t, q) == 1]
    squares = {p: {pow(x, 2, p) for x in range(1, p)} for p in primes}
    exact = {}
    for d in ds:
        # Squaring the kernel of reduction modulo d, with no use of CRT.
        kernel = {t * t % q for t in units if (t - 1) % d == 0}
        phi = sum(gcd(t, d) == 1 for t in range(1, d + 1))
        missing = [p for p in primes if d % p]
        count = phi * 2 ** len(missing)
        if count * len(kernel) != len(units):
            raise ArithmeticError((q, d, "subgroup index"))
        exact[d] = []
        for i, t in enumerate(units):
            good = (t - 1) % d == 0 and all(t % p in squares[p] for p in missing)
            if good != (t in kernel):
                raise ArithmeticError((q, d, t, "square condition"))
            # Subtract the exact-conductor kernels already counted.
            exact[d].append(count * good - sum(
                exact[e][i] for e in ds if e < d and d % e == 0))
    for i, t in enumerate(units):
        if sum(exact[d][i] for d in ds) != len(units) * (t == 1):
            raise ArithmeticError((q, t, "full orthogonality"))
    if min(exact[d][0] for d in ds) < 0:
        raise ArithmeticError((q, "negative multiplicity"))
    return len(units) * len(ds)


if __name__ == "__main__":
    rows = [(13 * r**4 + 2 * r**2 - 3) // 12 for r in (5, 7, 11)]
    moduli = list(range(3, 256, 2)) + rows
    total = sum(map(check, moduli))
    print(f"projection: {len(moduli)} odd moduli, {total} (q,d,t) checks, rows={rows}")
