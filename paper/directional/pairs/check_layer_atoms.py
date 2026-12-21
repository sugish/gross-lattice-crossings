"""Check common planes at k=2*l with l an odd prime, by two enumerations.

Python 3.10+, standard library. Strictly reduced planes of determinant 4*k*p
with second diagonal entry < p/k, up to both orientations. Other layers
can also agree below p/k. See fixed-planes.md (4)-(5) and layer-atoms.md.
Only the limiting probabilities at the end are evaluated in floating point.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import count, islice, product
from math import asin, gcd, isqrt, pi, sqrt


def require(cond, *info):
    if not cond:
        raise ArithmeticError(info)


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p)+1))


def planes(p,k):
    N = 2*k
    D = 4*k*p

    @cache
    def roots(d):
        if d == 1:
            return [0]
        f = next((i for i in range(2, isqrt(d)+1) if d % i == 0), d)
        m = d//f
        return [r for b in roots(m) for r in range(b, d, m) if (D+r*r) % d == 0]

    # A strictly reduced matrix has d <= sqrt(4D/3). The other
    # cutoff k*e < p forces d>4*k^2. Identify opposite orientations.
    neg = [[i for i in range(N) if (i*i+t) % (4*k) == 0] for t in range(4*k)]
    for d in range(4*k*k+1, isqrt(4*D//3)+1):
        if not neg[d % (4*k)]:
            continue
        for r in roots(d):
            e = (D+r*r)//d
            if not (0 < 2*r < d < e and k*e < p):
                continue
            labels = sorted((x, y) for x in neg[e % (4*k)] for y in neg[d % (4*k)]
                            if (x*y-r) % N == 0 and (x,y) < (-x % N, -y % N))
            if labels:
                require(len(labels) == 2 and d*e-r*r == D, p,d,r,e,labels)
                require(any(tuple(a*j % N for j in labels[0]) == labels[1]
                            for a in (k-1,k+1)), labels)
                yield (d,r,e), labels


def minimum(H,q,k):
    N = 2*k
    d,r,e = H
    def norm(i,j):
        return d*i*i + 2*r*i*j + e*j*j
    cap = norm(*((h+k) % N-k for h in q))
    def coords(a,b):
        return range((a+b) % N-b, b+1, N)
    D = d*e-r*r
    # Diagonal entries of H inverse give exhaustive coordinate bounds.
    return min((norm(i,j),i,j) for i,j in product(
        coords(q[0],isqrt(e*cap//D)), coords(q[1],isqrt(d*cap//D))))


def primitive(p,H,q,cap,k):
    N = 2*k
    # Independent 3D calculation. M is even with determinant 2p.
    # Enumerate signed primitive vectors for G=adj(M), using G^-1=M/(2p).
    d,r,e = H
    x,y = (h if h < k else h-N for h in q)
    A,B,C = (e+x*x)//N, (x*y-r)//N, (d+y*y)//N
    require(A % 2 == C % 2 == 0 and N*(A*C-B*B)-C*x*x-A*y*y+2*B*x*y == 2*p, H,q)
    require((N*C-y*y, x*y-N*B, N*A-x*x) == H, H,q)
    def coords(h):
        hi = isqrt(cap*h//(2*p))
        return range(-hi, hi+1)
    shells = Counter()
    for i,j,t in product(coords(A),coords(C),coords(N)):
        if gcd(i,j,t) != 1:
            continue
        n = (d*i*i+2*r*i*j+e*j*j + 2*(B*y-C*x)*i*t
             + 2*(B*x-A*y)*j*t+(A*C-B*B)*t*t)
        if n <= cap:
            require(n>0, H,q)
            shells[n] += 1
    return shells


def run(p, ell, direct):
    k = 2*ell
    targets = ratios(ell)
    require(prime(p),p)
    totals = Counter()
    for H,qs in planes(p,k):
        (S,x,y),(L,i,j) = sorted(minimum(H,q,k) for q in qs)
        require(0<S<L and (S+4*k*p) % (4*k*k) == (L+4*k*p) % (4*k*k) == 0,H,qs)
        ratio = Fraction(L,S)
        # This coincidence is checked in the sample only.
        if x*j == y*i:
            require(ratio in targets and gcd(x,y)+gcd(i,j)==k,H,qs,ratio)
        elif ratio in targets:
            totals['nonparallel hits'] += 1
        hs = [(S+4*k*p)//(4*k*k),(L+4*k*p)//(4*k*k)]
        if direct:
            cap = (4*p+k*(H[0]+H[2]))//(4*k)
            X,Y = [primitive(p,H,q,cap,k) for q in qs]
            require(hs == sorted((min(X-Y),min(Y-X))),H,qs,hs)
        totals['planes'] += 1
        if ratio in targets:
            if ratio not in examples:
                examples[ratio] = (p,H,qs,hs)
            totals[ratio] += 1
    return totals


def ratios(ell):
    return [Fraction(2*ell-t,t)**2 for t in range(1,ell,2)]


examples = {}
if __name__ == '__main__':
    small = (65537,100003,131071)
    large = list(islice((n for n in count(10**7+1,2) if prime(n)),10))
    expected = {
        6: ([145,25],[7448,1038]),
        10: ([144,4,11],[11529,526,600]),
        14: ([261,4,6,8],[9784,210,247,255]),
        22: ([100,3,0,2,1,1],[13118,136,123,119,151,162]),
    }
    for ell in (3,5,7,11):
        targets = ratios(ell)
        print('k',2*ell,'R',*(str(z) for z in targets))
        for direct,ps in [(True,small),(False,large)]:
            total = sum((run(p,ell,direct) for p in ps),Counter())
            row = [total['planes']]+[total[z] for z in targets]
            print('3D and 2D' if direct else '2D',row,'nonparallel hits',total['nonparallel hits'])
            require(row == expected[2*ell][0 if direct else 1],row)
        print('limit',*(f'{4*asin(sqrt(ell/(2*ell-t)))/(pi*(ell*ell-1)):.8f}'
                        for t in range(1,ell,2)))
    for key in ratios(5):
        print(str(key),'example (p, Gram, labels, firsts)',examples[key])
