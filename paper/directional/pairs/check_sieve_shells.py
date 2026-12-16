"""Full signed primitive shells at six reduced discriminants. Python 3.8+."""

from collections import Counter
from math import gcd, isqrt, prod


R = 163
# N mod 4, m, D, type certificate, expected first exterior norm and excess.
# A nonzero base supplies a Lucas certificate using the factors of N-1.
# Base zero supplies a nontrivial prime factorization of N itself.
CASES = (
    (1, 129750, 25, 5, (2, 2, 3, 1637, 3137, 28468926319),
     81268090208868, 81268090208868),
    (1, 129750, 97, 0, (11, 647, 4409, 11261, 4964797),
     81268087658412, 81268087658412),
    (1, 543982, 104385, 6, (2, 2, 3, 83, 101, 107, 241, 15661, 43189),
     81278368684468, 81265318053491),
    (1, 543982, 104281, 0, (6197, 16921, 16732724809),
     81278372368460, 81265320816667),
    (3, 423964, 104224, 2, (2, 47, 79, 1861, 126972749713),
     81285038499219, 81270969625188),
    (3, 423964, 104204, 0, (18211, 324161, 297246869),
     81285039207719, 81270970156568),
)


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def divide(x, y):
    q, rem = divmod(x, y)
    require(rem == 0, "nonintegral entry")
    return q


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def certify(n, a, factors):
    require(n > 1 and all(prime(f) for f in factors), "factor primality")
    if not a:
        require(len(factors) >= 2 and prod(factors) == n, "factorization")
        return "composite"
    require(prod(factors) == n-1 and pow(a, n-1, n) == 1, "Lucas product")
    for f in set(factors):
        require(gcd(pow(a, (n-1)//f, n)-1, n) == 1, "Lucas order")
    return "prime"


def minor(M, i, j):
    a, b = [row for row in range(3) if row != i]
    c, d = [col for col in range(3) if col != j]
    return M[a][c]*M[b][d] - M[a][d]*M[b][c]


def adj(M):
    return [[(-1)**(i+j)*minor(M, j, i) for j in range(3)] for i in range(3)]


def det(M):
    return sum((-1)**j*M[0][j]*minor(M, 0, j) for j in range(3))


def gram(d, u, e, a, v, w, N):
    M = [[divide(e+v*v, 2*a), divide(v*w-u, 2*a), v],
         [divide(v*w-u, 2*a), divide(d+w*w, 2*a), w],
         [v, w, 2*a]]
    require(all(M[i][i] % 2 == 0 for i in range(3)), "even diagonal")
    require(M[0][0] > 0 and minor(M, 2, 2) > 0 and det(M) == 2*N,
            "positive completion")
    G = adj(M)
    require((G[0][0], G[0][1], G[1][1]) == (d, u, e), "plane")
    require(det(G) == 4*N*N, "Gram determinant")
    return G


def shells(G, cutoff):
    # Cauchy-Schwarz gives v_i^2 <= cutoff * (G^{-1})_ii.
    bounds = [isqrt(cutoff*minor(G, i, i)//det(G)) for i in range(3)]
    xs, ys, zs = [range(-b, b+1) for b in bounds]
    (d, u, v), (_, e, w), (_, _, f) = G
    count = Counter()
    exterior = None
    for z in zs:
        for y in ys:
            for x in xs:
                if gcd(gcd(x, y), z) != 1:
                    continue
                norm = d*x*x + e*y*y + f*z*z + 2*(u*x*y + v*x*z + w*y*z)
                if norm <= cutoff:
                    count[norm] += 1
                    if z and (exterior is None or norm < exterior):
                        exterior = norm
    return count, exterior


def in_box(residue, m, D):
    if residue == 1 and 8*(m-2) == (39*R+11)*R:
        require(0 < D and D % 4 == 1 and D**16 <= R**15, "cubic interval")
        return
    j = divide(m-(2 if residue == 1 else 0), 4)
    l = divide(D-(1 if residue == 1 else 0), 4)
    shift = 39*R*R if residue == 1 else 0
    t = 32*j-shift
    require(t > 0 and 128**200*R**399 <= t**200 < 160**200*R**399,
            "horizontal interval")
    require(l > 0 and R**399 < l**200 < 2**200*R**399, "vertical interval")
    delta = (4*j-(R if residue == 3 else 0)) % (2*R)
    require(min(delta, 2*R-delta)**200 <= 2**200*R**199, "rounding")


def run(residue, m, D, base, factors, expected_L, expected_h):
    in_box(residue, m, D)
    k = R*R
    d = divide(13*k*k + (-22 if residue == 1 else 2)*k - 3, 3)
    u, e = divide(d, 2)-m, d-D
    N = divide(d*e-u*u, 4)
    require(N % 4 == residue and 0 < e < d, "parameters")
    kind = certify(N, base, factors)
    # Solve the two congruences by exhaustive search modulo 2R.
    labels = [A for A in range(2*R)
              if (A*A+e) % 4 == 0 and (A*(k-1)-u) % (2*R) == 0]
    require(len(labels) == 1, "completion label")
    X = gram(d, R*u, k*e, k, R*labels[0], k-1, N)
    Y = gram(d, u, e, 1, D % 2, 0, N)
    left, L = shells(X, 2*k*e)
    right, _ = shells(Y, 2*k*e)
    require((min(left), min(right)) == (d, e), "minima")
    h = min(s for s in left if left[s] > right[s])
    require((L, h) == (expected_L, expected_h), "exterior and first excess")
    require((left[h], right[h]) == (2, 0), "signed primitive counts")
    totals = tuple(sum(c for s, c in row.items() if s <= h)
                   for row in (left, right))
    require(totals == (328, 58588), "cumulative counts")
    print(f"{kind} N={N} L={L} ke={k*e} h={h}")


if __name__ == "__main__":
    require(prime(R) and R % 32 == 3 and len(CASES) == 6, "index or case count")
    for case in CASES:
        run(*case)
    print("All six: counts at h = (2, 0), totals through h = (328, 58588)")
