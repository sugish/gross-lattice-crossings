"""Dimension checks in frobenius-reversal.md. Standard library only."""

from fractions import Fraction
from math import comb, factorial


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def dickman_grid(N, limit):
    """Enclose 10^50 rho(i/N) by the right and left rectangle sums."""
    scale = 10**50
    lo = [scale] * (N + 1)
    hi = lo.copy()
    sl = su = N * scale
    for i in range(N + 1, limit * N + 1):
        lo.append((sl - lo[i - N]) // (i - 1))
        hi.append((su + i - 1) // i)
        require(0 <= lo[i] <= hi[i], "invalid delay bounds")
        sl += lo[i] - lo[i - N]
        su += hi[i] - hi[i - N]
    return lo, hi


def cells(n, N):
    """Return cell weights for K_1 times n! N^(n-1)."""
    coeff = [(-1)**(j - 1) * comb(n, j) for j in range(1, n + 1)]

    def tail(i):
        return sum(coeff[j - 1] * (n*N - j*i)**(n - 1)
                   for j in range(1, (n*N - 1) // i + 1))

    p = tail(N)
    for i in range(N, n*N):
        q = tail(i + 1)
        require(p >= q, "negative cell")
        yield i, p - q
        p = q
    require(p == 0, "tail outside support")


def check_small(n, N, lo, hi, left, right):
    """Enclose b in [left,right]/1000 and test endpoint signs."""
    dl = dr = mlo = mhi = d0hi = d1lo = d1hi = 0
    for i, weight in cells(n, N):
        # b*y over the scale interval and cell [i/N,(i+1)/N].
        a = i * left // 1000
        z = ((i + 1) * right + 999) // 1000
        require(N <= a <= z < len(lo), "support bounds")
        # At each fixed endpoint the cell is tighter.
        az = ((i + 1) * left + 999) // 1000
        za = i * right // 1000
        dl += weight * ((n-1)*lo[az] - hi[a-N])
        dr += weight * ((n-1)*hi[za] - lo[z-N])
        mlo += weight * lo[z]
        mhi += weight * hi[a]
        d0hi += weight * ((hi[a-N]*N + a-1) // a)
        # At shift 1 the density jumps at b*y = 2.
        if z > 2*N:
            k = max(2*N, a)
            d1hi += weight * ((hi[k-2*N]*N + k-N-1) // (k-N))
            if a >= 2*N:
                d1lo += weight * (lo[z-2*N]*N // (z-N))

    require(dl > 0 > dr, f"unresolved scale for n={n}")
    require(d0hi < (n-2)*mlo, f"left endpoint for n={n}")
    if n == 4:
        require(d1hi < (n-2)*mlo, "right endpoint for n=4")
    else:
        require(d1lo > (n-2)*mhi, f"right endpoint for n={n}")


def verify():
    N = 8192
    lo, hi = dickman_grid(N, 20)
    for n, center in enumerate((1135, 1285, 1433, 1577, 1715, 1851, 1983), start=4):
        check_small(n, N, lo, hi, center - 5, center + 5)
    print("n=4..10: scale intervals and both endpoint tests verified")

    N = 256
    lo, hi = dickman_grid(N, 98)
    for n in range(11, 50):
        lower = sum(w*((n-1)*lo[2*i+2] - hi[2*i-N]) for i, w in cells(n, N))
        require(lower > 0, f"nonpositive derivative bound for n={n}")
    print("n=11..49: positive derivative at b=2 verified")

    moments = [Fraction(1)]
    for j in range(1, 51):
        moments.append(sum(comb(j, k)*moments[k] for k in range(j)) / j)
    require(2*moments[49]*factorial(48) > 51**2 * 100**48, "height comparison")
    require(moments[50] > 8*moments[49], "moment ratio")
    print("n=50: height and moment-ratio comparisons verified")


if __name__ == "__main__":
    verify()
