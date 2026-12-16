"""Two consecutive terms in the cubic progression. Python 3.9+."""

from math import gcd, prod

from check_sieve_shells import divide, gram, prime, require, shells
from check_unequal_third import primitive_counts


def example(j, factors, expected_L):
    r, t = 17, -1
    require(prime(r) and (r+t) % 4 == 0, "index")
    require(1 <= j and j**100 <= r**99, "progression range")
    k, m, D = r*r, r+t, 4*j
    d = divide(13*k*k+2*k-3, 3)
    q = divide(d, 4)
    u, e = 2*q-m, d-D
    Xr = 3*q*q+m*q-divide(m, 2)**2
    require(Xr == 24587947923 and gcd(Xr, d) == 1, "reduced progression")
    N = Xr-d*j
    require(4*N == d*e-u*u and N % 4 == 3, "discriminant")
    require(prod(factors) == N and all(prime(p) for p in factors),
            "trial division")
    require(len(set(factors)) == len(factors) <= 2, "squarefree examples")

    # Enumerate through the plane obstruction, without using L as a cutoff.
    H = k*e
    A, W = divide(r-1, 2), k-1
    X = gram(d, r*u, H, k, r*A, W, N)
    Y = gram(d, u, e, 1, 0, 0, N)
    left, L = shells(X, H)
    right, _ = shells(Y, H)
    require(left == primitive_counts(N, k, d, r*u, H, r*A, W, H),
            "left count by completing squares")
    require(right == primitive_counts(N, 1, d, u, e, 0, 0, H),
            "right count by completing squares")
    require((min(left), min(right)) == (d, e), "minima")
    require(L == expected_L and L < H, "first exterior norm")
    require(12*L == 12*k*d-10*r**3+(22*t-16*D+13)*k
            -(2+6*t)*r+4*D-10*t-7, "exterior polynomial")
    require(16*X[0][0]+8*X[0][2]+X[2][2] == L, "vector (4,0,1)")
    # Counter subtraction retains exactly the positive differences.
    require(dict(left-right) == {L: 2, H: 2}, "all positive differences")
    require((left[L], right[L]) == (2, 0), "counts at L")
    totals = tuple(sum(c for n, c in row.items() if n <= L)
                   for row in (left, right))
    require(totals == (36, 648), "primitive vectors through L")
    kind = "prime" if len(factors) == 1 else "composite"
    print(f"r={r} j={j} {kind} N={N} d={d} e={e} L={L} ke={H}")


if __name__ == "__main__":
    example(4, (24586499459,), 104641059)
    example(5, (90533, 271571), 104639519)
    print("Both: first excess at L, counts (2, 0), totals through L (36, 648)")
