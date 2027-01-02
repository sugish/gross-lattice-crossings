"""Arithmetic checks for minowa-ideas-v45.md. Python 3.10+, standard library.
The topology of axial maps and motion planners is not tested by this script.
"""
from math import comb, inf


def vp(n, p):
    if n == 0:
        return inf
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def log_floor(n, p):
    assert n > 0
    j = 0
    while n >= p:
        n //= p
        j += 1
    return j


def coeff(w, t, power, k):
    """[z^k] (1-z^w)^t / (1-z)^power, via the binomial theorem."""
    return sum((-1)**j * comb(t, j) * comb(power+k-w*j-1, k-w*j)
               for j in range(min(t, k//w)+1))


def original(p, m):
    """Minowa, Theorem 1.1, maximizing over every permissible k."""
    w = p-1
    best = -1
    for k in range(p-1, m+1):
        r = vp(comb(2*k, k), p)
        a = b = 0
        if r:
            u = next(u for u in range(k+1)
                     if vp(coeff(w, w*r, k+2*p-3+w*r, k-u), p) <= r)
            period = w*(p-2)
            a = w*r + (u+1)//w + (u+1)//period - int((u+1)%period == 0)
            b = (a-w*r+2)*(p-2)-u
            assert a >= w*r and 2 <= b <= 2*p-4
        if k+a+b <= m:
            best = max(best, 4*k - 2*w*a + 2*(b-b//p)+1)
    return best


def chi(p, i):
    q = i//(p-1)
    return q-1-(q-1)//p if q else 0


def excess(p, i):
    """Count powers p^j with one extra solution, using modular inverses."""
    w = p-1
    t = chi(p, i)
    s, e = p, 0
    while s <= i+1:
        e += ((i+1)*pow(w, -1, s)) % s <= t % s
        s *= p
    return e


def first_index(p, A):
    c = p*(p-1)
    L = log_floor(1+c*A, p)
    assert A >= 2*L+1
    return next(i for i in range(c*(A-L), c*A+1) if i//c + excess(p, i) >= A)


def direct_rows(p, A, last):
    """Exact integer coefficients, computed before evaluating any formula."""
    Q = p**A
    # B[R] = binom(2Q-R-1,Q-R). Consecutive ratios avoid huge factorials.
    assert last+1 < Q
    B = [comb(2*Q-1, Q)]
    for R in range(last+1):
        v, r = divmod(B[-1]*(Q-R), 2*Q-R-1)
        assert r == 0
        B.append(v)
    for i in range(last+1):
        t = chi(p, i)
        val = sum((-1)**j * comb(t, j) * B[i+1-(p-1)*(t-j)]
                  for j in range(t+1))
        yield vp(val, p)


def check():
    for p, reference in [(3, [905,905,905,905,905,905,905,917,973,977]),
                         (5, [881,885,885,885,897,897,903,907,907,907])]:
        assert [original(p,m) for m in range(235,245)] == reference
    print("Minowa Table 1: 20/20")
    print("p h m D i d valuation threshold 2N 2N+1")
    for p,h in [(3,2),(5,2),(7,2),(3,3)]:
        H = p**(h-1)
        s = (H-1)//(p-1)
        A = s+h
        m = p**A-1
        D = original(p, m)
        rows = list(direct_rows(p,A,p*H-1))
        i = next(j for j,r in enumerate(rows) if r <= j//(p*(p-1)))
        assert i == p*H-1 and rows[i] == s
        d = i+i//p
        N = 2*m-d
        assert d == (p+1)*H-2 and d <= m-1
        assert (D < 2*N if H > 3 else D == 2*N+1)
        print(p,h,m,D,i,d,rows[i],s+1,2*N,2*N+1)
    n = 0
    for p,A in [(3,7),(3,8),(5,5),(5,6),(7,5)]:
        c = p*(p-1)
        assert A >= 2*log_floor(c*A+1,p)+1
        rows = list(direct_rows(p,A,c*A))
        assert all(r == A-excess(p,i) for i,r in enumerate(rows))
        assert first_index(p,A) == next(i for i,r in enumerate(rows) if r <= i//c)
        n += len(rows)
    print("Exact coefficient valuations matched:", n)
    n = 0
    for p in [3,5,7,11]:
        for v in [12,24,40]:
            for l in [v//3,v//2,2*v//3,v-1]:
                S = (p**(l-1)-1)//(p-1)
                A = p**v + S+l+1
                if S+l+1 <= v+1:
                    continue
                i = first_index(p,A)
                assert i == p*(p-1)*p**v + p**l-1
                assert i+i//p == (p*p-1)*(p**v+S)+p-1
                n += 1
    print("Shifted thresholds checked with the valuation formula:", n)


if __name__ == "__main__":
    check()
