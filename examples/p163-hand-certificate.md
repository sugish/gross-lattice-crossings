# A tie at 39 with no pair of squared area $4p$

At $p=163$, two Gross lattices have different minima $s=36$ and $t=39$.
Each has exactly two primitive vectors of norm 39, counting both signs.
In the shorter lattice **every** pair of vectors of norms 36 and 39 has Gram
determinant $1304=8p$. Thus a tie at the larger minimum can occur without
attaining $4p$ in the band $8p\le st<12p$.

## Two maximal orders in the same algebra

Use the ternary form $q=aX^2+bY^2+cZ^2+uYZ+vZX+wXY$. Take
$(a,b,c,u,v,w)=(2,5,5,-2,2,1)$ on the left and $(2,5,5,-4,1,0)$
on the right. Their doubled Gram matrices are

$$
M_s=\begin{pmatrix}4&1&2\\1&10&-2\\2&-2&10\end{pmatrix},\qquad
M_t=\begin{pmatrix}4&0&1\\0&10&-4\\1&-4&10\end{pmatrix}.
$$

Their leading principal minors are respectively $(4,39,326)$ and
$(4,40,326)$, so both forms are positive definite. In each case the even
Clifford order $C^0(q)$ has reduced discriminant $\det(M)/2=163$.
The rational quaternion algebra is definite. Its finite discriminant divides
163 and parity of the number of ramified places forces a finite ramified
prime. Thus in each case the algebra is $B_{163,\infty}$. Equality of the
order and algebra discriminants implies that the order is maximal. [Clifford
order convention and Gross basis](README.md#certificates-for-the-orders) ·
[Voight, Chapter 22, formula (22.1.2)](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_22)

Put $\tau(z)=2z-\operatorname{trd}(z)$. In the Gross basis
$\tau(e_2e_3),\tau(e_3e_1),\tau(e_1e_2)$, the two Gram matrices
$G=\operatorname{adj}(M)$ are

$$
G_s=\begin{pmatrix}96&-14&-22\\-14&36&10\\-22&10&39\end{pmatrix},\qquad
G_t=\begin{pmatrix}84&-4&-10\\-4&39&16\\-10&16&40\end{pmatrix}.
$$

## Nine points per lattice suffice

For a coordinate vector $z$ with $z^\mathsf T Gz\le40$, Cauchy–Schwarz
gives $z_i^2\le40(G^{-1})_{ii}$. In both lattices the diagonal of
$G^{-1}=M/326$ is $(2,5,5)/163$. Thus $z_1=0$ and
$|z_2|,|z_3|\le1$. Apart from the origin these nine points come in four
sign pairs, all primitive. Write $e_i$ for the coordinate unit vectors in
the indicated Gross basis.

| Coordinate pair | Left norm | Right norm |
|---|---:|---:|
| $\pm e_2$ | 36 | 39 |
| $\pm e_3$ | 39 | 40 |
| $\pm(e_2+e_3)$ | 95 | 111 |
| $\pm(e_2-e_3)$ | 55 | 47 |

The minima are 36 and 39, so conjugation cannot identify the two orders.
At 36 the first left-minus-right primitive difference is $+2$. The
counts tie at 39 and the first negative difference is $-2$ at 40.
On the left, $x=e_2,\ y=e_3$ have inner product 10. The **full signed
product** $\{\pm e_2\}\times\{\pm e_3\}$ gives inner product $+10$
twice and $-10$ twice. All four determinants are
$36\cdot39-10^2=1304=8p$. None equals $652=4p$. In particular
$1304<st=1404<1956=12p$, with $t\le p$. The arithmetic check gives
$st-8p=10^2$ and $27^2<st-4p=752<28^2$. [Square criterion at a tie](minimum_ties.md#a-square-test-for-the-next-range)

**The lower endpoint.** For any such pair of Gross lattices with
$s<t\le p$, the equality $st=8p$ is impossible. It would force
$p\mid t$ since $s<p$, hence $t=p$ and $s=8<p$. But the minimum
bound $t\le 2p^{2/3}$ applied to the longer lattice would then give
$p\le8$. The example realizes the strict interior of the band. Whether
such ties with no determinant-$4p$ pair occur for infinitely many primes
remains open here. [Minimum bound and its hypotheses](https://github.com/sugish/gross-lattice-crossings/blob/18826a3a26745c5e6a2fe7bf78f018fe7f9a77a4/paper/geometry.tex#L13-L23)

## Reproduce the fixed witness

From the repository root, run the following with Python 3.9 or later.
The first command executes the transcript below. It computes each norm
directly from the two ternary forms by the determinant identity
$\det(M+zz^\mathsf T)-\det(M)=z^\mathsf T\operatorname{adj}(M)z$.
The second checks the earlier 59 pairs against their stored table.

~~~sh
python -m doctest examples/p163-hand-certificate.md
python examples/minimum_ties.py --check
~~~

The fixed-witness check exits silently on success. The regression reports
2 pairs with both conditions true, 55 with both false, no disagreements,
and 2 equal-minimum pairs counted separately. All 57 unequal-minimum pairs
in that regression have $st<8p$. This fixed-witness check asserts no
completeness of type lists at 163 or minimality of the prime. [Earlier
sample and type certification](extended_slow_pairs.md)

~~~pycon
>>> from itertools import product
>>> from math import gcd, isqrt
>>> from collections import Counter
>>> left = ((4,1,2), (1,10,-2), (2,-2,10))
>>> right = ((4,0,1), (0,10,-4), (1,-4,10))
>>> def det(m):
...     (a,b,c), (d,e,f), (g,h,i) = m
...     return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
>>> def norm(m, z):
...     return det([[m[i][j]+z[i]*z[j] for j in range(3)] for i in range(3)]) - det(m)
>>> def shells(m):
...     assert m[0][0] > 0 and m[0][0]*m[1][1] > m[0][1]**2 and det(m) == 326
...     bounds = [isqrt(40*m[i][i]//det(m)) for i in range(3)]
...     assert bounds == [0,1,1]
...     out = {}
...     for z in product(*(range(-r, r+1) for r in bounds)):
...         if any(z):
...             assert gcd(*z) == 1
...             n = norm(m, z)
...             if n <= 40:
...                 out.setdefault(n, []).append(z)
...     return out
>>> ls, rs = shells(left), shells(right)
>>> [sorted((n,len(z)) for n,z in side.items()) for side in (ls,rs)]
[[(36, 2), (39, 2)], [(39, 2), (40, 2)]]
>>> def inner(x, y):
...     both = tuple(a+b for a,b in zip(x,y))
...     value, remainder = divmod(norm(left,both)-norm(left,x)-norm(left,y), 2)
...     assert remainder == 0
...     return value
>>> dots = [inner(x,y) for x,y in product(ls[36],ls[39])]
>>> sorted(dots), sorted(Counter(36*39-a*a for a in dots).items())
([-10, -10, 10, 10], [(1304, 4)])

~~~
