"""An unequal-minima witness within 2e-10 of the sharp asymptotic constant.

See unequal-bdh.md, Section 4. Run with Python 3.10 or later.
All tests use integers and remain active under python -O.
"""

from math import gcd, isqrt, prod


def require(test, message):
    if not test:
        raise ValueError(message)


def trial(n):
    return 2 <= n <= 10**9 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_certificate(p):
    """An element of order n-1 forces n to be prime."""
    q1 = 298070764067
    q2 = 136589222264688120390806467
    q3 = 54712483464309123758249909919941411
    known = set()
    for n, a, factors in (
        (q1, 2, [2, 293, 508653181]),
        (q2, 11, [2, 3, 3, 79, 103, 1019, 3070337, q1]),
        (q3, 2, [2, 5, 151, 265273, q2]),
        (p, 2, [2, 5, 191, 337, q3]),
    ):
        require(prod(factors) == n - 1, "factorization")
        require(pow(a, n - 1, n) == 1, "power")
        for q in set(factors):
            require(q in known or trial(q), "factor primality")
            require(pow(a, (n - 1) // q, n) != 1, "order")
        known.add(n)


def polar(d, u, e, m, x, w, p):
    """Check the even integral matrix realizing a plane of determinant 4mp."""
    require(d > 0 and m > 0 and d * e - u * u == 4 * m * p, "plane")
    require((e + x * x) % (4 * m) == (d + w * w) % (4 * m) == 0, "diagonal")
    require((x * w - u) % (2 * m) == 0, "pairing")
    a, b, c = (e + x * x) // (2 * m), (x * w - u) // (2 * m), (d + w * w) // (2 * m)
    require(2 * m * (a * c - b * b) - c * x * x + 2 * b * x * w - a * w * w == 2 * p,
            "polar determinant")
    require((2 * m * c - w * w, x * w - 2 * m * b, 2 * m * a - x * x) == (d, u, e),
            "adjugate")
    return ((a, b, x), (b, c, w), (x, w, 2 * m))


def main():
    r = 100003
    require(trial(r), "prime index")
    k = r**2
    w = k - 2
    d = 4 * k * ((4 * k + 2) // 3) - w**2
    u, e = (d - 1) // 2, d - 4 * 277
    p = (d * e - u * u) // 4
    prime_certificate(p)
    require(0 < w < k and gcd(w, 2 * k) == 1, "unit root")
    x = (r * u * pow(w, -1, 2 * k)) % (2 * k)
    y_matrix = polar(d, u, e, 1, u, 1, p)
    x_matrix = polar(d, r * u, k * e, k, x, w, p)

    h = k * e
    require(0 < e < d < h < p, "order of norms")
    require(0 < 2 * u < d and 16 * p > d * e, "minimum in Y")
    require(4 * k * p > d * d, "minimum in X")
    require(4 * p > k * h, "outer layers")
    require(p * (d + w**2) > h * k * d, "first layer")

    # Compare fourth powers, using C^4 = 4096/507.
    scale = 10**11
    lower = 168592401558
    require(lower**4 * p**3 < h**4 * scale**4, "normalized delay")
    require(507 * h**4 < 4096 * p**3, "upper comparison")
    require(4096 * scale**4 < 507 * (lower + 14)**4, "gap")
    print("p =", p)
    print("M_X =", x_matrix)
    print("M_Y =", y_matrix)
    print("d_X =", d, "d_Y = h_Y =", e)
    print("h_X =", h)
    print("1.68592401558 < h_X/p^(3/4) < C < 1.68592401572")


if __name__ == "__main__":
    main()
