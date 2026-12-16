"""Exact checks for four progressions r = a + 576t. Python 3.8+, no dependencies."""

from math import comb, gcd, isqrt


# Ascending coefficients of F = 768 P, where p = P(r).
F = [-816, -120, -3979, -410, -4099, 104, -5096, 0, 2704]

# a: (n mod 8, m mod 24, q = d/4 mod 24, p mod 24).
RESIDUES = {
    233: (0, 18, 23, 1),
    73: (4, 22, 23, 5),
    521: (4, 6, 23, 13),
    41: (0, 18, 7, 17),
}


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def exact(a, b):
    q, rem = divmod(a, b)
    check(rem == 0, f"{a} not divisible by {b}")
    return q


def value(coeffs, r):
    return sum(c * r**i for i, c in enumerate(coeffs))


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % i for i in range(3, isqrt(n) + 1, 2)))


def parameters(r):
    k = r*r
    b = exact(4*k - 7, 3)
    W = k - 1
    q = exact(13*k*k - 22*k - 3, 12)
    d, e = 4*q, 4*q - 1
    n = exact(39*r + 1, 8)
    m = n*r + 2
    u = 2*q - m
    A = exact(r + 1, 2) + 2
    p = 3*q*q + (m-1)*q - exact(m, 2)**2
    check(d == 4*k*b - W*W and d*e - u*u == 4*p, "plane identities")
    check(r % 4 == 1 and n % 4 == 0, "shift parity")
    check((n % 8, m % 24, q % 24, p % 24) == RESIDUES[r % 576], "progression")
    check(A % 2 == 1 and (A*W-u) % (2*r) == 0, "label")
    # theta = (r+1)/4 + (2-mW/d)/(2r), after clearing 4kd.
    check(2*r*(A*d + u*W) == k*d*(r+1) + 2*r*(2*d-m*W), "shift")
    check(768*p == value(F, r), "prime polynomial")
    return k, d, e, u, A, W, p


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def rem(a, b):
    """Polynomial remainder over F_7."""
    a = trim([c % 7 for c in a])
    inv = pow(b[-1], -1, 7)
    while len(a) >= len(b):
        v = a[-1] * inv % 7
        for i, c in enumerate(reversed(b)):
            a[-1-i] = (a[-1-i] - v*c) % 7
        trim(a)
    return a


def multiply(a, b):
    product = [0] * (len(a) + len(b))
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            product[i+j] += c*d
    return rem(product, F)


def power(n):
    a, b = [0, 1], [1]
    while n:
        if n % 2:
            b = multiply(a, b)
        a = multiply(a, a)
        n //= 2
    return b


def polynomials():
    progressions = {}
    for a, (_, _, _, residue) in RESIDUES.items():
        # Increasing r by 576 changes n by 2808, a multiple of 24,
        # and k by a multiple of 1152, preserving q modulo 24.
        check(a % 32 == 9 and gcd(a, 576) == 1, "index progression")
        # Nine arguments suffice for the identities of degree at most eight.
        for t in range(9):
            parameters(a + 576*t)
        # Check P(a + 576t) coefficient by coefficient over the integers.
        coeffs = [exact(sum(F[j]*comb(j, i)*a**(j-i)*576**i
                            for j in range(i, 9)), 768) for i in range(9)]
        check([v % 24 for v in coeffs] == [residue] + [0]*8, "P modulo 24")
        progressions[a] = coeffs
    # Degree eight has only one prime divisor, so test Frobenius at 8 and 4.
    check(F[8] % 7 != 0 and power(7**8) == [0, 1], "Frobenius at 8")
    b = power(7**4)
    check(b == [5, 5, 5, 1, 4, 4, 2, 4], "Frobenius at 4")
    b[1] -= 1
    a = F
    while b:
        a, b = b, rem(a, b)
    check(len(a) == 1, "degree-eight irreducibility")
    print("P(a + 576t) integral, a = 233,73,521,41 gives 1,5,13,17 mod 24")
    print("degree 8 irreducible mod 7")
    return progressions


def local_signs(progressions):
    # F_7 = 0 here means the coefficient of r^7 is zero. If F were
    # a scalar times a square, comparison would give 2 F_8 F_3 = F_6 F_5.
    check(F[7] == 0 and F[8] == 52**2, "leading terms")
    check(2*F[8]*F[3] - F[6]*F[5] == -2**8 * 3 * 13**3, "square obstruction")
    # If all nonzero inputs with nonzero output had one sign, there
    # would be >= ell-9 such inputs. At zero the opposite sign can cost 1.
    # For ell >= 73 the Weil bound 7 sqrt(ell) is below ell-10.
    check((73-10)**2 > 49*73, "Weil cutoff")
    primes = [l for l in range(5, 72) if trial_prime(l)]
    for l in primes:
        signs = set()
        for r in range(1, l):
            p = value(F, r)*pow(768, -1, l) % l
            for a, coeffs in progressions.items():
                t = (r-a)*pow(576, -1, l) % l
                check(value(coeffs, t) % l == p, "progression modulo prime")
            if p:
                signs.add(pow(p, (l-1)//2, l))
        check(signs == {1, l-1}, f"missing sign at {l}")
    print(f"both Legendre signs for nonzero inputs at all {len(primes)} primes 5 to 71")


def pocklington(N, q):
    # Given q prime, every prime divisor of N must be 1 modulo q.
    check(q*q > N and pow(2, N-1, N) == 1, "Pocklington size or power")
    check(gcd(pow(2, exact(N-1, q), N)-1, N) == 1, "Pocklington gcd")


def label(d, t, e, a, w, k, p):
    check(d*e-t*t == 4*k*p and d > 0, "determinant")
    check((a*a+e) % (4*k) == (w*w+d) % (4*k) == (a*w-t) % (2*k) == 0,
          "even integral completion")


def plane_shell(d, t, e, L):
    """Primitive vectors at L via (dx+ty)^2 + det*y^2 = dL."""
    det = d*e-t*t
    bound = isqrt(d*L//det)
    count = 0
    for y in range(-bound, bound+1):
        s = d*L-det*y*y
        root = isqrt(s)
        if root*root == s:
            for v in {root, -root}:
                x, error = divmod(v-t*y, d)
                if not error and gcd(x, y) == 1:
                    count += 1
    return count


def example():
    r = 16361
    k, d, e, u, A, W, p = parameters(r)
    check(r % 576 == 233 and trial_prime(r), "index prime")
    q, Q = 5025187186003, 52087433109225745620643
    check(trial_prime(q), "bottom prime")
    pocklington(Q, q)
    pocklington(p, Q)
    label(d, u, e, 1, 0, 1, p)
    label(d, r*u, k*e, r*A, W, k, p)

    # In Y, |y|=1 is minimized at x=0, and |y|>=2 costs >=16p/d.
    # In X every nonzero y in the plane costs >=4kp/d.
    check(0 < 2*u < d and 0 < e < d and 16*p > d*d and p > e, "Y minimum")
    check(4*k*p > d*d and p > k*d, "X minimum")

    # For z=1 in X check the two closest x for y=0 and y=1.
    candidates = []
    for y in (0, 1):
        Y = 2*k*y-W
        floor_x = (r*A*d-r*u*Y)//(2*k*d)
        for x in (floor_x, floor_x+1):
            X = 2*k*x-r*A
            norm = exact(d*X*X+2*r*u*X*Y+k*e*Y*Y+4*k*p, 4*k*k)
            candidates.append((norm, x, y))
    candidates.sort()
    L, x, y = candidates[0]
    check((x, y) == (4091, 0) and candidates[1][0] > L, "unique z=1 lift")
    # Other y have |Y| >= 2k+W. The height for |z|>=2 is >=4p/k.
    check(p*(d+(2*k+W)**2) > k*d*L and 4*p > k*L, "other exterior vectors")
    # Below L all primitive X vectors are in the plane. The injection
    # (x,y) -> (x,ry) can lose primitivity only if r divides x, in
    # which case the norm is >= r^2 times the minimum e of Y.
    check(d < L < k*e and L < p, "before the first possible loss")
    # At L both signs of the minimizing lift contribute, and Y has z=0.
    counts = 2 + plane_shell(d, r*u, k*e, L), plane_shell(d, u, e, L)
    check(counts == (2, 0), "primitive counts at the first X excess")
    print(f"r = {r}, p = {p}, minima = {d}, {e}")
    print(f"first X excess = {L} (2 versus 0), plane obstruction = {k*e}")


if __name__ == "__main__":
    local_signs(polynomials())
    example()
