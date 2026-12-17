"""Exact finite checks for the two Poisson and Jacobi calculations."""
from math import gcd


def require(ok):
    if not ok:
        raise ArithmeticError("finite phase mismatch")


def divide(a, b):
    """Euclidean division by a monic integer polynomial, increasing powers."""
    a = list(a)
    while len(a) >= len(b):
        m = len(a) - len(b)
        s = a[-1]
        for i, v in enumerate(b):
            a[m + i] -= s * v
        a.pop()
        yield s
    require(not any(a))


def jacobi(a, q):
    s = 1
    for p in range(3, q + 1, 2):
        while q % p == 0:
            z = pow(a, (p - 1) // 2, p)
            s *= -1 if z == p-1 else z
            q //= p
        if q == 1:
            return s
    return s


# Values at primitive q-th roots agree exactly when the difference
# polynomial is divisible by Phi_q. No evaluation at complex roots.
phi = {}
gauss = shift = grids = 0
for q in range(1, 52):
    f = [-1] + [0] * (q - 1) + [1]
    for d in range(1, q):
        if q % d == 0:
            f = list(divide(f, phi[d]))[::-1]
    phi[q] = f
    if q == 1:
        continue
    for a in range(1, q):
        if gcd(a, q) != 1:
            continue
        inv = pow(a, -1, q)
        for h in range(-25, 26):
            c = h % 8
            delta = inv * (h - c) // 8
            # Translate the polynomial in the earlier rational-witness proof.
            require((h - c - 8*a*delta) % q == 0)
            require((4*a*delta**2 - h*delta + inv*((h*h-c*c)//16)) % q == 0)
            shift += 1
        if q % 2 == 0:
            continue
        b = -pow(4*a, -1, q)
        s = jacobi(-a, q)
        for h in range(q):
            coeff = [0] * q
            for j in range(q):
                coeff[(b*j*j + h*j) % q] += 1
                coeff[(j*j + a*h*h) % q] -= s
            list(divide(coeff, f))
            gauss += 1

for q in range(3, 24, 2):
    for d in range(3, 26, 2):
        if gcd(q, d) != 1:
            continue
        s = jacobi(d, q) * jacobi(-q, d)
        seen = set()
        for a in range(q):
            for b in range(d):
                h = (a*d - b*q) % (q*d)
                seen.add(h)
                require(jacobi(a, q) * jacobi(b, d) == s * jacobi(h, q*d))
                grids += 1
        require(len(seen) == q*d)
print("Gauss completions:", gauss, "translations:", shift, "grid pairs:", grids)
