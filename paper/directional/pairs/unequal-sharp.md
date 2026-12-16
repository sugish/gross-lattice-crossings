# The upper endpoint for unequal minima

For distinct types $X,Y$, let $d_X$ be the least positive squared norm
in the Gross lattice of $X$ and $h_X$ the first norm at which $X$
has strictly more primitive representations than $Y$. Count both signs.
Write $U(p)$ for the largest $h_X$ over **ordered pairs with unequal
minima**, with value zero for an empty set. Put

$$
 c_0=\frac4{\sqrt6},\qquad M=\frac4{\sqrt3},\qquad
 C=\sqrt{\frac{64}{13\sqrt3}},\qquad z_*=\frac{C}{M}.
$$

**Theorem.** Along the primes,

$$
 \limsup \frac{U(p)}{p^{3/4}}\le C,\qquad
 \liminf \frac{C p^{3/4}-U(p)}{\sqrt p}\ \ge\ \frac4{13\sqrt3}.
 \tag{1}
$$

For any fixed $c_0<c<C$, the number of ordered pairs with unequal
minima and $h_X>c p^{3/4}$ is

$$
 \ll_c h(\mathbb Q(\sqrt{-p}))\,\frac{p^{1/8}}{\log p}.
 \tag{2}
$$

Here $h$ on a field denotes its class number. Every such pair, for large
$p$, comes from a plane of Gram determinant $4p$ in $Y$ and a sublattice
of **prime** index $r\asymp p^{1/8}$ in that plane. This conclusion
uses the primitive counts. A vector becoming divisible can force an
excess before the first vector outside the plane.

The gap $\Delta(p)=Cp^{3/4}-U(p)$ also satisfies, uniformly for $V>0$,

$$
 \#\{P<p\le2P:\ p\text{ prime},\ \Delta(p)\le V\}
 \ \ll\ \frac{\min(VP^{3/8},\, V^4 P^{-11/8})}{(\log P)^2}.
 \tag{3}
$$

Thus a gap $O(\sqrt p)$ is possible at most $O(P^{5/8}/(\log P)^2)$
times in this interval, with the implied constant depending on the
one in the gap. For every positive $\eta(p)\to0$ the inequality
$\Delta(p)>\eta(p)p^{5/8}\log p$ holds on a set of relative density one
among the primes. [A polynomial family](unequal-second.md) attains
the constant in the second bound of (1) under a simultaneous
prime-values hypothesis. The rates in (3) may admit improvement.

See also [stability in the continuous optimization](delay-stability.md)
and [the effect of long gaps between prime indices](delay-prime-gaps.md).

## 1. A common plane with different primitive vectors

Use the [matrix and transfer lemmas](../limits/README.md) and
[the projection argument](typical-pairs.md#3-a-uniform-tail-bound).
Fix $c_0<c<C$ and suppose $h=h_X>c p^{3/4}$, $d_X\ne d_Y$. All
subsequent steps concern sufficiently large $p$, depending only on $c$.
Since both minima are at most $(9/4)p^{2/3}$, necessarily
$e=d_Y<d=d_X<h$ and $Y$ represents $d$ primitively. Its primitive
vectors of norms $e,d$ are independent, hence

$$
 d^2>de\ge4p.
$$

Take a shortest vector $x$ of $X$ and center a lift $y$ of a shortest
nonzero vector of the lattice projected perpendicular to $x$.
Write $g=\|y\|^2$, $t=\langle x,y\rangle$. They span a saturated plane
$L$ since the projected vector is primitive in the quotient. Its
determinant is $dg-t^2=4pk$ with $k$ a positive integer. Binary
reduction of the projection gives

$$
 2|t|\le d,\qquad 3k^2\le d,\qquad
 g=\frac{4pk+t^2}{d}\le\frac{4p}{\sqrt{3d}}+\frac d4
 < c_0 p^{3/4}+\frac d4<h.
 \tag{4}
$$

Indeed the projection has Gram determinant $4p^2/d$, and its shortest
squared length $4pk/d$ is at most $4p/\sqrt{3d}$. This choice uses
the shortest **projection**. We do not need to identify the second
successive minimum in $X$.

It follows that $Y$ represents both $d$ and $g$ primitively.
These norms are distinct by uniqueness up to sign below $p$ in $X$.
The transferred primitive vectors are independent, and $dg<p^2$
gives equality of the absolute pairings. Choose signs to obtain a
copy of $L$ in $Y$. Write $L'$ for its saturation, $r=[L':L]$ and
$\det L'=4jp$, so $k=jr^2$. The letter $x$ also denotes the
transferred primitive vector of norm $d$.

In $X$, use the [completion formula (4)](fixed-planes.md#1-completion-labels)
with plane basis $x,y$ and second coordinate $W$ of the label, reduced
to $|W|\le k$. It gives $W^2\equiv-d\bmod 4k$. A completing vector can
be chosen with squared norm

$$
 l\le\frac pk+\left(\frac Wk\right)^2\frac{kp}{d}+\frac d4
 \ \le\ \frac{4p}{3k}+\frac d4.
 \tag{5}
$$

In fact its squared height is $p/k$, the transverse component within
the plane costs $(W/(2k))^2(4pk/d)$, and the first coordinate can
be centered. If $l<\min(h,p)$ then the three basis norms $d,g,l$
all occur in $Y$, contrary to three-norm rigidity. Hence
$l\ge\min(h,p)>c p^{3/4}$, giving $k=O(p^{1/4})$ by (5).
The height bound $p/j\ge p/k\gg p^{3/4}$ outside $L'$ puts a
shortest vector $w$ of $Y$ inside $L'$. Since $e<d$ we have
$w\notin L$, so $r>1$, $k\ge4$, $l<p$ by (5), and $h\le l$.

Let $m$ be the order of $w$ modulo $L$. Then $mw$ is primitive in
$L$ by primitivity of $w$ in $Y$ and minimality of $m$. It is
primitive in $X$ by saturation. In $Y$ it is divisible by $m>1$.
If its norm is below $p$, uniqueness up to sign even among all
vectors in $Y$ precludes any other primitive vector at that norm.
If its norm is at least $p$, use $h<p$. In either case,

$$
 h\le m^2 e\le r^2e,\qquad e\le4\sqrt{jp/3}.
 \tag{6}
$$

The last estimate is binary reduction in $L'$.

## 2. Optimizing the two obstructions

Write

$$
 a=\frac e{\sqrt{jp}},\qquad b=\frac d{\sqrt{jp}},\qquad
 z=\frac{k}{p^{1/4}},\qquad A=\frac a{\sqrt j},\qquad
 B=b\sqrt j,\qquad H=\frac{h-d/4}{p^{3/4}} .
$$

We have $a<b$, $a\le M$, $ab\ge4$ since $w,x$ are independent in $L'$,
and $3z^2\le B$. Equations (5) and (6) give

$$
 0<H\le\min\left(Az,\frac1z+\frac zB\right).
$$

The function $f(v)=1/v+v/B$ decreases for $0<v\le z$.
Thus $H\le f(z)\le f(H/A)$, or

$$
 H^2\sqrt j\le\frac{a^2}{a-1/b}\le
 \begin{cases}
 4a/3& (a\le2),\\
 a^3/(a^2-1)& (a\ge2).
 \end{cases}
 \tag{7}
$$

The first branch uses $ab\ge4$ and is bounded by $c_0^2$.
The second uses $b\ge a$ and is strictly increasing on $[2,M]$,
with value $C^2$ at $M$. This gives the first assertion of (1)
since $d=O(p^{2/3})$ and the threshold $c$ is strictly below $C$.

For the pairs being considered, $H\ge c-o(1)>c_0$. Hence $j=1$
since $C^2/\sqrt2<c_0^2$. We record the uniform restrictions

$$
 2<3H^2/4\le a\le M,\qquad
 a<b\le\frac1{a-a^2/H^2}\le\frac1{M-2}<3.3,\qquad
 0.7<z<0.82.
 \tag{8}
$$

Indeed $H^2\le 4a/3$ always, $a-a^2/H^2\ge a-3a^2/8\ge M-2$,
and $H/M\le z\le4/(3H)$. In particular $d=O(\sqrt p)$.
The pair $x,w$ forms a basis of $L'$ since $de\le 3.3M p<16p$
excludes index at least two. Thus

$$
 L'=\mathbb Z x+\mathbb Z w,\qquad
 L=\mathbb Z x+\mathbb Z rw,\qquad k=r^2 .
 \tag{9}
$$

Here the middle equality follows by projecting modulo the first basis
vector and using the index. In particular $r\asymp p^{1/8}$.

## 3. The index is prime

If $r$ is composite take a prime $\ell\mid r$ with $\ell^2\le r$.
Choose the integer $n$ to center $rw+\ell n x$ along $x$.
This vector is primitive in $L$, hence in $X$, by its coefficient
one on $rw$. In $Y$ it is divisible by $\ell$. Its squared norm is
at most

$$
 \frac{4kp}{d}+\frac{\ell^2d}{4}
 \le c_0 p^{3/4}+O(p^{5/8})<h
$$

by (4), (8) and (9). The same uniqueness argument as in (6) is a
contradiction. Thus $r$ is prime. Also $r\nmid d$, since otherwise
every pairing in $L$ would be divisible by $r$ by (9), impossible
in its saturated completion in $X$. Indeed (5) of
[the completion calculation](fixed-planes.md#1-completion-labels)
would force both label coordinates to be multiples of $r$, and then
$r\mid p$ by the polar determinant. In particular $r\nmid W$, so
$|W|\le k-1$.

For (2), the possible $L'$ have discriminant $-16p$, or discriminant
$-p$ after removing content four. This is the calculation for
$k=1$ in [fixed planes](fixed-planes.md#1-completion-labels).
Indeed (4) and (5) there apply also at $k=1$. The label is fixed
modulo two by the two diagonal entries. No odd prime divides the
content, since its square would divide $4p$. If both diagonal entries
are even they must be multiples of four by the square congruences,
and the off-diagonal entry is twice an odd integer by the determinant.
Their number is $O(h(\mathbb Q(\sqrt{-p})))$ by the order class
number formula, since each conductor is at most four. Each $L'$ has
at most one saturated completion $Y$ up to isometry. There are
boundedly many possibilities for $x$ in $L'$ by (8), for example
by packing disjoint disks of radius $\sqrt e/2$ around vectors of
length at most $\sqrt d$. For each of the $O(p^{1/8}/\log p)$
primes $r$ in (9), $L$ is determined, and its saturated completion
has at most one type. Here $k=r^2$ is a prime power, so the label
is unique up to sign. This proves (2).

## 4. Loss from the integer lift

Write $u=h/p^{3/4}$. Along any sequence with $u\to C$, (7) and (8)
force $a,b\to M$ and $z\to z_*$. We will use the quantitative form

$$
 (M-a)+(b-a)+|z-z_*|=O(C-H).
 \tag{10}
$$

In fact the derivative of $a^3/(a^2-1)$ is bounded below by a
positive constant on $[2,M]$, and $a^2/(a-1/b)$ decreases in $b$
with derivative bounded away from zero in absolute value on (8).
Together with (7) this controls the first two terms. Now
$H/a\le z$, and

$$
 0\le f(H/a)-f(z)\le f(H/a)-H
 =\frac{a^2-H^2(a-1/b)}{aH}=O(C-H).
$$

Since $-f'(v)\ge 1/(0.82)^2-1/2>0$ on $0<v\le z$, this proves (10).

The exclusion of $|W|=k$ in Section 3 now matters. By (5) and (6),

$$
 \frac{u}{a}\le z,\qquad
 u\le f(z)-D p^{-1/4}\le f(u/a)-D p^{-1/4},\qquad
 D=\frac{2-1/k}{b}-\frac b4 .
$$

It follows that

$$
 u^2+\frac{uD}{1-1/(ab)}p^{-1/4}
 \le\frac{a^2}{a-1/b}\le C^2.
$$

If the second assertion of (1) could fail, an offending subsequence of
maximizing pairs would have $u\to C$ by the first assertion.
But on every such subsequence $D\to 2/M-M/4=1/(2\sqrt3)$, so

$$
 \liminf (C-u)p^{1/4}\ge
 \frac{1}{4\sqrt3(1-1/M^2)}=\frac4{13\sqrt3}.
$$

This proves (1). Also, returning to (5),

$$
 \frac zb\left(1-\frac{W^2}{k^2}\right)
 \le f(z)-H\le f(H/a)-H=O(C-H).
 \tag{11}
$$

Thus approaching the endpoint forces both an almost hexagonal
saturated plane and a label close to the boundary of its interval.

## 5. How often can the gap be small?

We give two counts for (3). We may take $V\gg\sqrt P$ by (1).
If $V\gg P^{3/4}$ the result is immediate by the prime number theorem.
Otherwise take $\delta=V/P^{3/4}$ smaller than a sufficiently small
constant so every relevant maximizing pair satisfies (8). Then
$C-H\ll\delta$ since $d=O(\sqrt P)$. By (10),

$$
 r^2=(z_*+O(\delta))p^{1/4}.
$$

There are $O(P^{1/8}/\log P)$ choices of the prime $r$. For each,
$p$ is in an interval of length $O(\delta P)$, which we may take to
have length $\asymp\delta P\gg P^{3/4}$. By the
[Brun–Titchmarsh inequality, Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
at modulus one the count is $O(\delta P/\log P)$ per $r$. This gives
the first bound in (3).

For the second count keep $r$ fixed and set $k=r^2$.
By (10) and (11),

$$
 |W|=k+O(\delta k),\qquad
 d=(M/z_*^2+O(\delta))k^2,\qquad d\equiv-W^2\bmod 4k .
$$

There are $O(\delta k)$ choices for $W$ and then $O(\delta k)$ for
$d$, since $\delta k\gg1$. By (9), with $v=|\langle x,w\rangle|$,

$$
 de-v^2=4p,\qquad e=d+O(\delta d),\qquad v=d/2+O(\delta d).
$$

The estimate for $v$ follows from $v/d=\sqrt{ab-4}/b$ and (10).
Let $m=d/\gcd(d,4)$. By (5) of the completion calculation, $d$
is odd or divisible by four. Use the following two cases.

* If $d$ is odd, put $w_0=v$. Then $p\equiv-4^{-1}w_0^2\bmod m$.
* If $4\mid d$, put $w_0=v/2$. Then $p\equiv-w_0^2\bmod m$.

In both cases $(w_0,m)=1$, since $p>m$. The number of possible
$w_0$ in the indicated interval is
$O(\delta d\,\varphi(m)/m+2^{\omega(m)})$ by inclusion-exclusion.
The first term absorbs the second as $\delta d\gg P^{1/4}$ and
$m\asymp P^{1/2}$. For a fixed $w_0$, varying $e$ places $p$ in one
reduced progression modulo $m$ in an interval of length $O(\delta d^2)$.
Taking the interval length $\asymp\delta d^2$, the ratio of length
to modulus is $\gg P^{1/4}$. Brun–Titchmarsh therefore gives
$O(\delta d^2/(\varphi(m)\log P))$ primes for each $w_0$.
Multiplying and summing gives

$$
 \ll \frac{P^{1/8}}{\log P}
       (\delta P^{1/4})^2
       \frac{\delta^2 P}{\log P}
 = \frac{V^4 P^{-11/8}}{(\log P)^2}.
$$

The density assertion follows from the first bound in (3) by taking
$V=\sup_{P<p\le2P}\eta(p)\,(2P)^{5/8}\log(2P)$ and summing dyadically.
