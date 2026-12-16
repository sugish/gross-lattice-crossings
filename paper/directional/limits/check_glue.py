"""Concrete pairs agreeing through p/6. Run python -B -O check_glue.py.

Each selected prime admits the indicated strict reduced primitive plane.
The sample covers all eight unit classes modulo 24. No assertion is made
that every prime or every sufficiently large prime occurs in this search.
The integer matrix checks use the even Clifford correspondence to interpret
adjugates as Gross lattices. All arithmetic below is exact.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt


PRIMES = (20011, 25013, 35023, 40009, 70001, 100003, 200003, 1000003,
          1900079, 1999957)


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def plane(p):
    """Find [m,2u,C] and columns (i,j),(r,s) taking it to [n,2t,e].

    This small list of bases suffices for these examples. Strict reduction
    singles out each of the first two directions up to sign, and u != 0
    forces the two signs to agree. Thus the plane has only +/-I as isometries.
    """
    bases = ((1, 0, 0, 1), (0, 1, -1, 0), (1, 1, 0, 1),
             (1, -1, 0, 1), (1, 2, 0, 1), (2, 1, -1, 0))
    for m in range(201, isqrt(32*p) + 1):
        for u in range(1, (m+1)//2):
            C, rem = divmod(24*p + u*u, m)
            if rem or m >= C or 6*C >= p or gcd(m, 2*u, C) != 1:
                continue
            for i, j, r, s in bases:
                n = m*i*i + 2*u*i*j + C*j*j
                if n % 24 != 23:
                    continue
                t = m*i*r + u*(i*s + j*r) + C*j*s
                e = m*r*r + 2*u*r*s + C*s*s
                require(i*s-j*r == 1 and n*e-t*t == m*C-u*u == 24*p,
                        (p, "plane change"))
                require(0 < 2*u < m < C and m > 200 and 6*C < p,
                        (p, "strict reduction"))
                return (m, u, C), (n, t, e)
    raise ArithmeticError((p, "no witness in the selected search"))


def lift(p, H, y):
    """Return the even polar matrix M and its Gross Gram G = adj(M)."""
    n, t, e = H
    x = (t * pow(y, -1, 12)) % 12
    require((n+y*y) % 24 == (e+x*x) % 24 == (x*y-t) % 12 == 0,
            (p, y, "integral glue"))
    a, b, c = (e+x*x)//12, (x*y-t)//12, (n+y*y)//12
    M = ((a, b, x), (b, c, y), (x, y, 12))
    det = 12*(a*c-b*b) - a*y*y + 2*b*x*y - c*x*x
    require(a > 0 and a*c > b*b and det == 2*p and a % 2 == c % 2 == 0,
            (p, M, "positive even determinant-2p matrix"))
    G = ((12*c-y*y, x*y-12*b, b*y-c*x),
         (x*y-12*b, 12*a-x*x, b*x-a*y),
         (b*y-c*x, b*x-a*y, a*c-b*b))
    require((G[0][0], G[0][1], G[1][1]) == H, (p, "marked Gram"))
    for i, j in product(range(3), repeat=2):
        require(sum(M[i][k]*G[k][j] for k in range(3)) == (2*p if i == j else 0),
                (p, "adjugate", i, j))
    return M, G


def shells(p, M, G):
    """Count both signs. Cauchy gives v_i^2 <= N(v) M_ii/(2p).

    In particular v_3 != 0 costs at least p/6. The larger cap p/4
    also tests the first differences outside the common plane.
    """
    cap = p//4
    radii = [isqrt(cap*M[i][i]//(2*p)) for i in range(3)]
    counts = Counter()
    for x, y, z in product(*(range(-r, r+1) for r in radii)):
        if gcd(x, y, z) != 1:
            continue
        norm = (G[0][0]*x*x + G[1][1]*y*y + G[2][2]*z*z
                + 2*(G[0][1]*x*y + G[0][2]*x*z + G[1][2]*y*z))
        require(norm > 0 and 6*norm >= p*z*z, (p, x, y, z, norm))
        if norm <= cap:
            counts[norm] += 1
    return counts


def check(p):
    require(p > 3 and all(p % a for a in range(2, isqrt(p)+1)), ("prime", p))
    reduced, H = plane(p)
    # Both reduced basis vectors are shorter than p/6. Any isometry
    # preserves their span, acts by +/-I there, and thus preserves y
    # modulo 12 up to sign. Direct shell counts also prove inequivalence.
    left, right = (lift(p, H, y) for y in (1, 5))
    y0, y1 = left[0][1][2], right[0][1][2]
    require(all((y0-sign*y1) % 12 for sign in (-1, 1)),
            (p, "distinct glue classes"))
    L, R = shells(p, *left), shells(p, *right)
    short = Counter({n: k for n, k in L.items() if 6*n <= p})
    require(short == Counter({n: k for n, k in R.items() if 6*n <= p}),
            (p, "disagreement at or below p/6"))
    require(min(short) == reduced[0] and reduced[2] in short, (p, "short basis"))
    require(L-R and R-L, (p, "both signs not found through p/4"))
    a, b = min(L-R), min(R-L)
    require((L[a], R[a], L[b], R[b]) == (2, 0, 0, 2), (p, a, b))
    print(p, *reduced, *H, sum(short.values()), a, b)


if __name__ == "__main__":
    require({p % 24 for p in PRIMES} == {i for i in range(24) if gcd(i, 24) == 1},
            "unit classes modulo 24")
    print("p m u C n t e signed_vectors_through_p/6 first_left first_right")
    for prime in PRIMES:
        check(prime)
    print("PASS:", len(PRIMES), "pairs in all eight unit classes modulo 24")
