"""Reproduce the finite part of the proposed 3D classification. Python 3.10+, stdlib.
No input files. Run without -O. The integrals are numerical diagnostics only.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations as choose, permutations, product
from math import cos, exp, expm1, fsum, gamma, pi, prod, sqrt

if not __debug__:
    raise SystemExit("Run without -O")

B = ((1,0,0), (0,1,0), (0,0,1))
U, V, W = (1,-1,0), (1,0,-1), (0,1,-1)
# Name, primitive lines, weights, threshold squared, positive stabilizer, K*zeta(3).
models = [
    ("B",B, [1]*3, F(1), 24, 64*sqrt(2)*pi/105),
    ("T",B+(U,), [F(2,3),F(2,3),1,F(2,3)], F(4,3), 12, sqrt(3)*pi),
    ("Q",B+((1,1,1),), [F(3,4)]*4, F(27,16), 24, 4*pi/(3*sqrt(3))),
    ("D",B+(U,V), [F(1,3)]+[F(2,3)]*4, F(16,9), 8, 256*sqrt(2)/35),
    ("K",B+(U,V,W), [F(1,2)]*6, F(2), 24, F(64,15)),
]
def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-h*f)-b*(d*i-f*g)+c*(d*h-g*e)

def detq(M):
    if not M:
        return F(1)
    return sum((-1)**i * x * detq([row[:i]+row[i+1:] for row in M[1:]])
               for i,x in enumerate(M[0]) if x)

def pos(v):
    return v if next(x for x in v if x)>0 else tuple(-x for x in v)

def orbit(S):
    # GL and SL have the same action on unoriented lines in dimension three.
    c=Counter()
    for a,b,d in permutations(S,3):
        if abs(det(a,b,d)) != 1:
            continue
        for s,t in product((-1,1),repeat=2):
            u=s*t*det(a,b,d)
            c[frozenset(pos((s*det(v,b,d),t*det(a,v,d),u*det(a,b,v))) for v in S)] += 1
    return c

def check_geometry():
    extras=sorted({pos(v) for v in product(range(-1,2),repeat=3) if any(v)}-set(B))
    assert len(extras)==10
    valid=set()
    for mask in range(2**len(extras)):
        S=frozenset(B+tuple(v for i,v in enumerate(extras) if mask>>i&1))
        if all(abs(det(*T))<=1 for T in choose(S,3)):
            valid.add(S)
    table={}
    for name,S,weights,t2,stab,lead in models:
        o=orbit(S)
        assert set(o.values())=={stab} and not table.keys() & o.keys()
        table.update(dict.fromkeys(o, name))
        M=[[sum(F(w)*v[i]*v[j] for v,w in zip(S,weights)) for j in range(3)] for i in range(3)]
        assert sum(weights)==3 and det(*M)==t2
        # Invert symmetric M via cofactors.
        G=[[(-1)**(i+j)*detq([r[:j]+r[j+1:] for k,r in enumerate(M) if k!=i])/t2
            for j in range(3)] for i in range(3)]
        def dot(a,b):
            return sum(a[i]*G[i][j]*b[j] for i in range(3) for j in range(3))
        assert all(dot(v,v)==1 for v in S)
        C=[[dot(v,w)**2 for w in S] for v in S]
        assert detq(C)>0
        r=len(S)
        exponent=(6+r)/2-1
        # Apply the proposed formula to check simplification, not its analytic proof.
        constant=(2**exponent * 3*sqrt(2)/stab * (2*pi)**((6-r)/2)
                  / (sqrt(detq(C))*float(prod(weights))*gamma(exponent+1)))
        assert abs(constant-float(lead))<1e-12
        print(name,"masks",len(o),"threshold^2",t2,"stabilizer",stab,
              "exponent",exponent,"K*zeta(3)",f"{constant:.10f}")
    assert valid==set(table) and len(valid)==51

    for S in valid:
        counts=Counter()
        for L in range(3,len(S)+1):
            for sub in choose(S,L):
                if any(det(*tri) for tri in choose(sub,3)):
                    counts[table[next(iter(orbit(sub)))]]+=1
        c=tuple(counts[x] for x in "BTQDK")
        planes={frozenset(x for x in S if not det(a,b,x)) for a,b in choose(S,2)}
        # Top-rank corrections: exact short-line count, all plane counts, full span.
        expected=(1-len(S)+sum(len(P)-1 for P in planes),1-len(planes),1)
        for row,goal in zip(((1,-1,-1,1,-1),(-2,3,3,-4,5),(1,-2,-3,4,-6)),expected):
            assert sum(x*y for x,y in zip(row,c))==goal
        if S==frozenset(next(model[1] for model in models if model[0]==table[S])):
            print("subsets",table[S],c)
    print("1024 masks, 51 admissible, 5 orbits, all three identities OK")

def nodes(n):
    # Legendre nodes and weights on [0,1].
    result=[]
    for i in range(1,n+1):
        x=cos(pi*(i-.25)/(n+.5))
        for _ in range(20):
            a,b=1,x
            for j in range(2,n+1):
                a,b=b,((2*j-1)*x*b-(j-1)*a)/j
            deriv=n*(a-x*b)/(1-x*x)
            if abs(b/deriv)<1e-15:
                break
            x-=b/deriv
        result.append(((1+x)/2,1/((1-x*x)*deriv**2)))
    assert abs(fsum(w for _,w in result)-1)<1e-13
    return result

def triangle(t,n):
    # Return zeta(3) H / (sqrt(3) pi t^4), t=log(sqrt(3) b^3/2).
    # Squared-length deficits are u*(x,(1-x)y,(1-x)(1-y)).
    grid=nodes(n)
    a=-.75*expm1(-2*t)
    def term(x,y,z):
        q=(x,(1-x)*y,(1-x)*(1-y))
        k=(1-2*sum(v*v for v in q))/4
        top=4*a/(1+sqrt(1-16*k*a))
        assert 0<top<1
        u=top*z
        gap=a-u/2+k*u*u
        return (1-x)*top*u**2*gap/(.75-u/2+k*u*u)**1.5
    val=fsum(wx*wy*wz*term(x,y,z) for (x,wx),(y,wy),(z,wz) in product(grid,repeat=3))
    return (4/3)*exp(2*t)*val/(2*sqrt(3)*t**4)

def exception():
    for m in (3,4):
        n=m+1
        e=[[int(i==j) for j in range(n)] for i in range(n)]
        lines=e[1:]+[[a-b for a,b in zip(e[0],v)] for v in e[1:]]
        w=F(m+1,2*m)
        M=[[w*sum(v[i]*v[j] for v in lines) for j in range(n)] for i in range(n)]
        def norm(v):
            return detq([[M[i][j]+v[i]*v[j] for j in range(n)] for i in range(n)])/detq(M)-1
        assert all(norm(v)==1 for v in lines)
        assert norm(e[0])==F(4,m+1)
        assert detq(M)==F((m+1)**(m+1),4*m**m)<4
        print("K(2,%d)"%m,"threshold^2",detq(M),"extra norm^2",norm(e[0]))

if __name__=="__main__":
    check_geometry()
    exception()
    for t in (1e-2,1e-3,1e-4,1e-5):
        a,b=triangle(t,10),triangle(t,18)
        assert abs(a-b)<1e-10
        print("t",t,"ratio",f"{b:.10f}","(ratio-1)/t",f"{(b-1)/t:.8f}")
