"""Exact finite examples for unequal-parity-almost.md. Python 3.8+."""

from math import gcd, prod

from check_unequal_parity import check, exact, label, plane_shell, trial_prime


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * c * det([row[:i]+row[i+1:] for row in rows[1:]])
               for i, c in enumerate(rows[0]) if c)


def formulas():
    # Sylvester matrix for 13 T^4 - 22 T^2 - 3 and 39 T^2 + 11 T + 16.
    rows = []
    for coeffs in ([13, 0, -22, 0, -3], [39, 11, 16]):
        n = 6-len(coeffs)
        rows.extend([0]*i+coeffs+[0]*(n-i) for i in range(n+1))
    check(det(rows) == 170570244, "resultant")
    # log 4/log 3 < 32/25, so eta = 15/16 is allowed.
    check(4**25 < 3**32 and 8*16*25 < 15*(250-32), "sieve margin")


def lucas_prime(p, base, factors):
    # Modulo every prime divisor of p the base has order exactly p-1.
    check(p > 1 and prod(factors) == p-1, "factorization of p-1")
    check(all(trial_prime(f) for f in factors), "primes dividing p-1")
    check(pow(base, p-1, p) == 1, "Lucas power")
    for f in set(factors):
        check(gcd(pow(base, (p-1)//f, p)-1, p) == 1, "Lucas order")


def example(m, D, factors, cubic, certificate=None):
    r = 163
    k, W = r*r, r*r-1
    b0 = exact(4*k-7, 3)
    d = 4*k*b0-W*W
    e, u = d-D, exact(d, 2)-m
    N = exact(d*e-u*u, 4)
    check(trial_prime(r) and r % 32 == 3 and b0 % 8 == 7, "index")
    check(N % 4 == 1 and N == prod(factors), "factorization")
    if certificate is None:
        check(all(trial_prime(p) for p in factors), "factor primality")
    else:
        check(factors == [N], "prime discriminant")
        lucas_prime(N, *certificate)
    if cubic:
        check(m == exact((39*r+11)*r, 8)+2 and D**16 <= r**15, "cubic input")
        check(len(factors) <= 9 and min(factors)**40 > r**9, "factor bounds")
    else:
        j, l = exact(m-2, 4), exact(D-1, 4)
        # H = r^(399/200). Check (10) without rounding.
        power = r**399
        check(128**200*power <= (32*j-39*k)**200 < 160**200*power
              and 32*j > 39*k and power < l**200 < 2**200*power, "box")
        residue = 2*j % r
        check(min(residue, r-residue)**200 <= r**199, "rounding condition")
        check(len(factors) == len(set(factors)) <= 3
              and min(factors)**50 > r**37, "squarefree factor bounds")

    A = (exact(r+1, 2)+m) % r
    if A % 2 == 0:
        A += r
    label(d, u, e, 1, 0, 1, N)
    label(d, r*u, k*e, r*A, W, k, N)
    check(0 < 2*u < e < d and 16*N > d*d and 4*k*N > d*d, "minima")
    # For z=1, y=0 the closest x gives the minimum. Other y cost at
    # least 4N/d > d/4 extra, and |z| >= 2 costs at least 4N/k.
    shift = r*(A*d+u*W)
    x = (shift+k*d)//(2*k*d)
    error = shift-2*k*d*x
    check(abs(error) < k*d, "unique closest integer")
    L = exact(4*k*N*(d+W*W)+error**2, 4*k*k*d)
    check(d < min(L, k*e) and max(L, k*e) < N and 4*N > k*L, "heights")
    if cubic:
        check(768*(k*e-L) == 48*r**3+2947*k+1566*r+8699+256*(k-7)*(D-1),
              "exterior formula")
        check(L < k*e, "first exterior")
    else:
        check(L > k*e, "first in plane")
    # Below h, every primitive vector is in the plane and stays
    # primitive under (a,b) -> (a,rb), since r is prime and h <= ke.
    h = min(L, k*e)
    counts = (plane_shell(d, r*u, k*e, h)+2*(h == L), plane_shell(d, u, e, h))
    check(counts == (2, 0), "primitive shell counts")
    kind = "prime" if len(factors) == 1 else "composite"
    print(f"r={r}, m={m}, D={D}, N={N} ({kind}), L={L}, ke={k*e}, h={h}, counts={counts}")


if __name__ == "__main__":
    formulas()
    example(129750, 25, [1754347137470937733], True,
            (5, [2, 2, 3, 1637, 3137, 28468926319]))
    example(129750, 97, [11, 647, 4409, 11261, 4964797], True)
    example(543982, 104385, [1754584023420013309], False,
            (6, [2, 2, 3, 83, 101, 107, 241, 15661, 43189]))
    example(543982, 104281, [6197, 16921, 16732724809], False)
