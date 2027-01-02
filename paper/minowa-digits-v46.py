"""Checks for the arithmetic arguments in minowa-digits-v46.md.
Run under Python 3.10+ without -O. No external dependencies or files.
"""
from math import comb


def valuation(n, p):
    assert n > 0
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def e(p, k):
    s, n = 0, (p-1)*k
    while n:
        n, r = divmod(n, p)
        s += r
    assert s % (p-1) == 0
    return s//(p-1)


def block(p, i):
    w = p-1
    k, b = divmod(i, p*w)
    r, s = divmod(b, w)
    u = s+1
    a = e(p,k)
    if r == 0:
        return a
    a += 1 if r >= u else -valuation(w*k+u, p)
    return a-sum(valuation(w*k+j,p) for j in range(1,r))


def levels(p, i):
    w = p-1
    q = i//w
    t = q-1-((q-1)//p)
    n, total = p, 0
    while n <= i+1:
        total += ((i+1)*pow(w,-1,n))%n <= t%n
        n *= p
    return total


def threshold(p,A):
    w = p-1
    # The predicate can decrease, so binary search would not be justified.
    k = next(k for k in range(A+1) if k+e(p,k)+1 >= A)
    g = A-k-e(p,k)
    assert g in {0,1}
    return (p*p-1)*k+w*g


def relation_test(p,A,d):
    """Use the original relations, retaining their different tail shape.
    The binomial input is the limiting residue in the duality calculation.
    """
    w = p-1
    Q = p**A
    assert 0 <= d <= Q-2
    J = d+1-(d+1)//(p+1)
    M = p**(1+d//(p*w))
    b = comb(2*Q-2,Q-1)
    f = []
    for i in range(d+1):
        f.append((-1)**(Q-1-i)*b % M)
        b = b*(Q-1-i)//(2*Q-2-i)
    for i in range(d+1):
        if i >= J:
            if f[i] % (p**(1+(d-i)//w)):
                return True
        else:
            if f[i] % (p**(1+i//(p*w))):
                return True
            q = i//w
            chi = q-q//p
            for j in range(1,1+(d-i)//w):
                f[i+w*j] = (f[i+w*j]-f[i]*comb(chi+j-1,j)) % M
    return False


def check():
    n = 0
    for p in [3,5,7,11,13]:
        for i in range(1000*p*(p-1)):
            assert block(p,i) == levels(p,i)
            n += 1
    print("Digit formula vs. residue counts:", n)
    n = 0
    for p in [3,5,7,11]:
        w = p-1
        P,W = p*w,p*p-1
        for A in range(2,161):
            L = 0
            while p**(L+1) <= 1+W*A:
                L += 1
            if A < 2*L+1 or W*A > p**A-2:
                continue
            vals = [(i,A-levels(p,i)) for i in range(P*(A-L),W*A+1)]
            full = min(i+w*r for i,r in vals if i>=P*r)
            first = min(i+i//p for i,r in vals if i>=P*r)
            assert first == full == threshold(p,A)
            n += 1
    print("All indices vs. initial segment vs. digit threshold:", n)
    for p,A in [(3,3),(3,7),(3,8),(5,3),(5,5),(5,6),(7,3),(7,5)]:
        d = threshold(p,A)
        hit = [relation_test(p,A,d-1), relation_test(p,A,d)]
        assert hit == [False, True]
        print("p, A, d, nonzero at d-1 and d:", p,A,d,hit)


if __name__ == "__main__":
    check()
