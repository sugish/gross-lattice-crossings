"""Intersect possible factor degrees for the two fourth-term families.

Python 3.8+, standard library only. Coefficients are in ascending order.
Any rational splitting gives integral factors by Gauss's lemma. As the
leading coefficient 169 is a unit at every auxiliary prime used here,
the smaller degree survives every reduction. Only degrees 1 to 4 need
be tested. No single irreducible reduction is required.
"""

from functools import lru_cache
from math import isqrt


def polynomial(t, D):
    # From d=G/3, m=T+t and 4P=d(d-D)-(d/2-m)^2.
    # Hence 3*(48P)=4G(G-3D)-(G-6m)^2.
    G = [-3, 0, 2, 0, 13]
    H = [-3 - 6*t, -6, 2, 0, 13]
    f = [0] * 9
    for i, a in enumerate(G):
        f[i] -= 12 * D * a
        for j, b in enumerate(G):
            f[i + j] += 4*a*b - H[i]*H[j]
    if any(x % 3 for x in f):
        raise ArithmeticError("nonintegral polynomial")
    coefficients = [x // 3 for x in f]
    # Nine exact evaluations determine a polynomial of degree at most eight.
    for x in range(-4, 5):
        g = 13*x**4 + 2*x*x - 3
        expected = g*g + 4*(x+t-D)*g - 12*(x+t)**2
        value = 0
        for c in reversed(coefficients):
            value = value*x + c
        if value != expected:
            raise ArithmeticError(f"polynomial mismatch for {t=}, {D=}, {x=}")
    return coefficients


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def divide(f, g, p):
    """Polynomial quotient and remainder in F_p[T]."""
    f = list(f)
    h = [0] * max(0, len(f)-len(g)+1)
    u = pow(g[-1], -1, p)
    while len(f) >= len(g):
        j = len(f) - len(g)
        a = h[j] = f[-1]*u % p
        for i, b in enumerate(g):
            f[i+j] = (f[i+j] - a*b) % p
        trim(f)
    return h, f


def gcd(f, g, p):
    while g:
        f, g = g, divide(f, g, p)[1]
    return f


def multiply(f, g, modulus, p):
    result = [0] * (len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            result[i+j] += a*b
    product = trim([x % p for x in result])
    return divide(product, modulus, p)[1]


def frobenius(f, modulus, p):
    result, n = [1], p
    while n:
        if n & 1:
            result = multiply(result, f, modulus, p)
        n //= 2
        if n:
            f = multiply(f, f, modulus, p)
    return result


def degree_mask(f, p):
    """Bit j marks a possible degree-j divisor over F_p, 1 <= j <= deg(f)/2."""
    modulus = [a % p for a in f]
    if not modulus[-1]:
        raise ArithmeticError("degree drops")
    remaining = modulus
    limit = (len(f)-1)//2
    mask, power = 1, [0, 1]
    for d in range(1, limit+1):
        if len(remaining)-1 < d:
            break
        power = frobenius(power, modulus, p)
        test = power + [0, 0]
        test[1] = (test[1]-1) % p
        trim(test)
        # T^(p^d)-T contains each irreducible of degree dividing d once.
        # All lower degrees have already been removed, including repeats.
        while len(remaining)-1 >= d:
            block = gcd(remaining, test, p)
            if len(block) == 1:
                break
            count, extra = divmod(len(block)-1, d)
            remaining, residue = divide(remaining, block, p)
            if extra or residue:
                raise ArithmeticError("invalid factor degrees")
            for _ in range(count):
                mask |= mask << d
    return mask & ((1 << (limit+1))-2)


def main():
    all_degrees = sum(1 << i for i in range(1, 5))
    pending = {(t, D): all_degrees for t in (-1, 1) for D in range(4, 30001, 4)}
    coefficients = {key: polynomial(*key) for key in pending}
    cached_mask = lru_cache(None)(degree_mask)
    survivors = []
    for p in range(5, 84, 2):
        if p == 13 or any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        pending = {key: b for key, old in pending.items()
                   if (b := old & cached_mask(tuple(a % p for a in coefficients[key]), p))}
        survivors.append(len(pending))
    if pending != {(1, 4): 1 << 1}:
        raise ArithmeticError(f"unexpected survivors: {pending}")
    # Check F_{1,4}=(T-1)H over Z, and rule out degrees 1 to 3 in H.
    h = [-33, 3, 51, 43, 273, 221, 169, 169]
    product = [a - b for a, b in zip([0] + h, h + [0])]
    if product != polynomial(1, 4) or degree_mask(h, 5):
        raise ArithmeticError("exceptional factorization")
    print("survivors, primes 5 through 83 except 13:", *survivors)
    print("14999 irreducible over Q; (t,D)=(1,4): T-1 times a septic irreducible mod 5")


if __name__ == "__main__":
    main()
