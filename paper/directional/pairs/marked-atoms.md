# Atoms of the ratio of two marked minima

The [factor 25](ratio25.md) has a planar source. On a random flat
two-torus, take a point of order $N$ and its multiple by a unit $a$
modulo $N$. The squared distances from the origin have a ratio with
an explicit list of atoms. The weights for all $N,a$ are values of
a **single area function**. A shortest lift need not be primitive.

## The law

Fix $N\ge3$. Take a unimodular Euclidean lattice $\Lambda$ in the
plane with Haar probability, ignoring rotations. Given $\Lambda$,
choose $q\in\Lambda/N\Lambda$ of exact order $N$ uniformly up to
sign. The torus point is $q/N$ modulo $\Lambda$. Write

$$
 m(q)=\min_{w\in\Lambda,\ w\bmod N=q}\|w\|^2,\qquad
 F=\frac{m(aq)}{m(q)},\qquad R=\max(F,F^{-1}).
$$

Either sign gives the same minimum. The factor $N^{-2}$ converting
$m$ to squared torus distance cancels. We average over shapes as
well as the mark. At a fixed shape the distribution is finite.

Let $|j|_N=\min_{n\in\mathbb Z}|j+nN|$ and put

$$
 K_N=\{k\in\mathbb Z:0<k<N/2,\ (k,N)=1\},\quad
 l_k=|ak|_N,\quad M_k=\max(k,l_k),\quad
 J_2(N)=N^2\prod_{p\mid N,\ p\ {\rm prime}}(1-p^{-2}),
 \quad V_N=\pi J_2(N)/6.
$$

For $0<r<1/2$, write $A(r)$ for the hyperbolic area, with element
$dx\,dy/y^2$, of the region

$$
 -1/2\le x<1/2,\quad y>0,\qquad
 (r+m+nx)^2+n^2y^2\ge r^2
 \quad\text{for all }m,n\in\mathbb Z.
 \tag{1}
$$

The inequalities are periodic in $x$. The [Farey formula](marked-farey.md)
evaluates this area by a finite sum. For $1/4\le r<1/2$ one has

$$
 A(r)=4\arcsin\sqrt{\frac1{4r}}.
 \tag{2}
$$

**Theorem.** The atomic part of the probability law of $R$ is exactly

$$
 \boxed{\displaystyle
 \frac1{V_N}\sum_{k\in K_N} A(M_k/N)\,
 \delta_{\left(M_k/\min(k,l_k)\right)^2}.}
 \tag{3}
$$

For $F$ use the same weights at $(l_k/k)^2$. Add weights at repeated
values. Every summand is positive. If $a\equiv\pm1\bmod N$, both laws
are the unit mass at 1. Otherwise their remainders are absolutely
continuous. Writing $A_+=|a|_N$ and $A_-=|a^{-1}|_N$, their supports are

$$
 \operatorname{supp}(F)=[A_-^{-2},A_+^2],\qquad
 \operatorname{supp}(R)=[1,\max(A_+,A_-)^2].
$$

On each such interval of positive length the absolutely continuous
part has density bounded below almost everywhere by a positive
constant depending on $N,a$.

**Exact hits under equidistribution.** If measures on the marked
shape space converge weakly to Haar probability, the probabilities
of $R=b$ converge to the mass in (3) at $b$, for **every fixed**
$b$. The same holds on any finite group quotient to which $R$ descends,
with Haar probability pushed forward. The hypothesis concerns the
marked shapes. Weak convergence of the scalar ratios alone would
not suffice.

For $N=12,a=5$, $k=1,5$ give the same ratio, with $V_{12}=16\pi$.
This recovers $\arcsin\sqrt{3/5}/(2\pi)$ at 25. The mark can be
reduced to its cyclic subgroup here since its two generator classes
up to sign are exchanged by 5. For $N=20,a=9$, $V_{20}=48\pi$ and
there are two distinct atoms.

| $k$ | $l_k$ in the same order | $R$ | Total probability at this value |
|---|---|---|---|
| $1,9$ | $9,1$ | $81$ | $\arcsin\sqrt{5/9}/(6\pi)$ |
| $3,7$ | $7,3$ | $49/9$ | $\arcsin\sqrt{5/7}/(6\pi)$ |

In the second case the cyclic subgroup alone does not determine the
ratio. Replacing $q$ by $3q$ can change it even arbitrarily high in
the cusp with $q=(1,0)$ in the basis used below.

## 1. The space and its area

An oriented basis gives coordinates $x+iy\in\mathbb H$ in which the
unimodular quadratic form is

$$
 Q_{x,y}(i,j)=\frac{(i-jx)^2+j^2y^2}{y}.
$$

A basis change acts on this coordinate by the inverse fractional
linear transformation and on the mark by the inverse matrix.
The exact-order columns are the primitive columns modulo $N$, numbering
$J_2(N)$ by the Chinese remainder theorem. Each extends to a
determinant-one matrix modulo $N$ by Bézout. Such a matrix lifts to
$\mathrm{SL}_2(\mathbb Z)$ since elementary matrices generate over
each prime-power ring and their parameters lift simultaneously.
Hence the marked surface is connected. It is the quotient by the
stabilizer of $\pm(1,0)^t$ modulo $N$. In the projective modular
group the index is $J_2(N)/2$, since none of these columns equals
its negative. The usual region $|x|\le1/2,\ x^2+y^2\ge1$ has
hyperbolic area $\pi/3$, giving total area $V_N$. The normalized area
measure realizes exactly the sampling rule in the theorem.

On compact subsets of $\mathbb H$ the forms are uniformly positive
definite. Bounding each minimum by one fixed representative leaves
finitely many candidates on the compact set. Thus $F,R$ are locally
Lipschitz. A tie between two distinct lifts of a fixed signed mark
has measure zero. Indeed equality of the two quadratic values is a
nontrivial polynomial equation after multiplication by $y$, unless
the lifts are equal up to sign. Opposite lifts of the same signed
mark would imply $N\le2$. There are only countably many ties to exclude.
Away from them, each of the two minimizers is locally constant in
integer coordinates.

## 2. Parallel minimizers

Suppose the two minimizing lifts are parallel. Their common line meets
$\Lambda$ in $\mathbb Zu$ for a primitive vector $u$ unique up to sign.
Choose signs so that the first lift is $ku$ with $k>0$. Its order
modulo $N$ forces $(k,N)=1$, and adding multiples of $Nu$ shows
$k<N/2$. Equality with $N/2$ is excluded by coprimality. The second
lift, up to sign, must then be $l_k u$. In particular, the ratio on
this event is exactly the displayed ratio in (3).

Complete $u$ to a positive basis $(u,v)$ and shear $v$ by multiples
of $u$ to center $x=-\langle u,v\rangle/\|u\|^2$ in $[-1/2,1/2)$.
Then $y=1/\|u\|^2$. A positive multiple $ju$ minimizes its class
precisely when (1) holds at $r=j/N$, by writing all lifts as
$(j+Nm)u-Nnv$. For each fixed shift, subtracting $r^2$ leaves

$$
 (m+nx)^2+n^2y^2+2r(m+nx).
$$

This affine function is strictly positive at zero for every nonzero
shift. Hence both minima occur on this line precisely when (1) holds
for $r=M_k/N$. If the larger multiple minimizes, the smaller one
minimizes strictly when the multiples differ.

Conversely each point of (1) at $M_k/N$ with mark $\pm(k,0)^t$
gives this event. Outside the null sets of ties and strip edges,
the first minimizing line determines $u$ up to sign and then $k$
uniquely. The centered completion is unique up to simultaneous
negation. Thus the charts for different $k$ have disjoint images
up to null sets, and each chart counts once. In particular one must
keep both $k$ and $l_k$ when they are exchanged by the multiplier.
The maps preserve hyperbolic area locally, so the mass is
$A(M_k/N)/V_N$. This also proves finiteness. The region contains
$y>r$ throughout the strip, giving positive area. Applying the argument
to $a=1$ gives $\sum_{k\in K_N} A(k/N)=V_N$.

### The single-arc range

Put $t=|x|$ and $1/4\le r<1/2$. Taking $m=0$ and $n=\pm1$ shows
$y^2\ge t(2r-t)$. Conversely it suffices to test this lower boundary,
using symmetry to take $x=t$. On the boundary, the left side of
(1) minus $r^2$ is affine in $t$. At zero it is nonnegative since
$|r+m|\ge r$. At $1/2$ and $n\ne0$ it is at least

$$
 (1/2-r)^2+(r-1/4)-r^2=0,
$$

since $|r+(2m+n)/2|\ge1/2-r$ for $r\in[1/4,1/2)$. For $n=0$ the inequality is constant. Affine
interpolation proves sufficiency. Vertical integration now gives

$$
 A(r)=2\int_0^{1/2}\frac{dt}{\sqrt{t(2r-t)}}
     =4\arcsin\sqrt{1/(4r)},
$$

by $t=2r\sin^2\theta$, including the integrable endpoints at $r=1/4$.

## 3. Independent minimizers and exact hits

Use a positive integral basis in which the first lift is $(k,0)$
as before. When the other lift is $(i,j)$ with $j\ne0$,

$$
 F=\frac{(i-jx)^2+j^2y^2}{k^2}.
$$

For fixed $x$ the derivative in $y$ is strictly positive on $y>0$.
One-dimensional change of variables and Fubini show that the inverse
image of a Lebesgue-null set has area zero on such a chart. The
countable union over bases and lifts still has area zero. The same
holds after folding by $s\mapsto\max(s,s^{-1})$, which on each side
of 1 has locally Lipschitz inverse. This proves absolute continuity
on the independent part and completes the list of atoms.

At a parallel pair with unique minimizing lifts the ratio is locally
constant. At an independent pair the exact level $R=b$ has area
zero, by the preceding argument. Since $R$ is continuous, the boundary
of any level set is contained in the union of the ties and this
null part of the level. Therefore every exact level is a continuity
set. Under a quotient by a finite group preserving $R$, its preimage
is invariant and the quotient map is open, so the same boundary
argument applies. Weak convergence of marked measures now proves
the exact-hit assertion.

## 4. Full support

Multiplying a lift by a centered representative of $a$ or $a^{-1}$
gives $A_-^{-2}\le F\le A_+^2$. The parallel charts at $k=A_-$ and
$k=1$ attain the two endpoints on open sets. Continuity and
connectedness already give the stated supports.

For the lower bound on the density suppose $a\not\equiv\pm1\bmod N$.
Lift two open sets of endpoint values to the upper half-plane
with the same fixed mark, using transitivity. Join small line segments
in these two sets by a strip of parallel straight segments of positive
width, all inside a compact rectangle in $\mathbb H$. On the rectangle
$F$ has a finite Lipschitz constant $L>0$. For every Borel subset
$E$ of its range, the preimage along **each** joining segment has
length at least $\operatorname{Leb}(E)/L$, since its image is $E$.
Integrating across the strip gives the same lower bound up to a
positive factor for hyperbolic area. The covering has bounded
multiplicity on this compact rectangle by proper discontinuity.
Thus the law of $F$ dominates a positive multiple of Lebesgue measure
on its range. Removing finitely many atoms preserves this bound.
Folding the interval gives the same conclusion for $R$, since
inversion has derivative bounded away from zero on the relevant
compact interval.

## 5. A finite calculation for the whole distribution

There is also an elementary finite formula for the cumulative
distribution, including its continuous part. Work in the usual
level-one region $\mathcal F$ from Section 1. For a chosen column
$q$ define

$$
 S_q=\{(i,j)\in\mathbb Z^2:(i,j)\equiv q\bmod N,\ |i|,|j|<N\}.
$$

This set has at most four elements and contains every minimizing lift.
Indeed, take $|j_0|\le N/2$ congruent to the second coordinate and
$|i_0-j_0x|\le N/2$ with the required first residue. Any minimizing
lift then has
$|j|\le(N/2)\sqrt{1+y^{-2}}\le N\sqrt{7/12}<N$.
For that $j$, horizontal minimization forces
$|i|\le N/2+|j|/2<N$.

For $b\ge1$, each $u\in S_q$ and $v\in S_{aq}$, take the subset
$D_{q,u,v}(b)$ of $\mathcal F$ where $u,v$ minimize over their
respective sets and

$$
 Q_{x,y}(u)\le bQ_{x,y}(v),\qquad Q_{x,y}(v)\le bQ_{x,y}(u).
$$

Using one sign for each exact-order column pair gives

$$
 \Pr(R\le b)=\frac1{V_N}
 \sum_{\{q,-q\}}\ \sum_{u\in S_q,\ v\in S_{aq}}
 \operatorname{area}_{\rm hyp} D_{q,u,v}(b).
$$

Ties between competing lifts cost no area. In contrast, equality in
the two ratio tests must be allowed. Each comparison after clearing
$y$ has the form $A(x^2+y^2)+Bx+C\le0$. Split the $x$-interval at
vertical cutoffs, zeros of circle heights and intersections of the
finitely many distinct boundary arcs. Each nonempty vertical range
then has a fixed lower and upper arc, allowing $+\infty$ as upper
endpoint. Its integral is the difference of the reciprocals of the
heights, integrated in $x$. Each finite height has the form
$\sqrt{c^2-(x-d)^2}$, with reciprocal primitive
$\arcsin((x-d)/c)$. Constant comparisons are decided directly.
This gives a finite evaluation at every $b$.

## Scope and comparison

[Marklof and Strömbergsson, Theorem 2.1, (2.13)](https://arxiv.org/pdf/0706.4395#page=7)
express cone counts with a rational shift through Haar measure on
a congruence cover. [Han and Lee, Theorems 1.2–1.3](https://arxiv.org/pdf/2507.05905#page=3)
compute moments of Siegel transforms with congruence conditions on
primitive planar vectors. Here the statistic compares minima in two
linked classes, allowing imprimitive lifts. Formula (3) resolves the
positive-probability ratios into individual areas.

The fixed-order theorem is geometric. Its use for arithmetic samples
requires the correct marking and an equidistribution input. For
example, the growing-order hypothesis (H2) in
[Di, Wang and Yang, Theorem 1.1](https://arxiv.org/pdf/2612.11052#page=3)
does not hold for a fixed torsion order. No priority claim or
uniform rate in $N$ is assumed here.
