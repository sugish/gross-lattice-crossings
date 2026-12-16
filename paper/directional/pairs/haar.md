# The shortest squared length of a Haar random three-dimensional lattice

Let $L$ be a random lattice of covolume one in Euclidean three-space, with
Haar probability on $\mathrm{SL}_3(\mathbb Z)\backslash\mathrm{SL}_3(\mathbb R)$.
Write $T=\min_{0\ne v\in L}|v|^2$, $F(t)=\Pr(T\le t)$ and $\gamma=2^{1/3}$.

**Proposition.** The law is absolutely continuous, supported on $[0,\gamma]$.
On the first part of the support it has the closed form

$$
 \boxed{F(t)=\frac{1}{\zeta(3)}
 \left(\frac{2\pi}{3}t^{3/2}-\frac{11}{12}t^3\right)}
 \qquad (0\le t\le1). \tag{1}
$$

Equation (4) below gives an elementary definite integral on the whole support.
At the opposite endpoint,

$$
 \boxed{1-F(\gamma-h)\sim\frac{81\gamma}{10\zeta(3)}h^5}
 \qquad (h\downarrow0). \tag{2}
$$

For context, [Forrester, §4.4](https://arxiv.org/pdf/1604.07462#page=20)
presents three-dimensional histograms and asks for an analytic description
of the distributions of short basis lengths and angles.
[Forrester and Zhang, (1.2)](https://arxiv.org/pdf/1709.08960#page=2)
give the leading small-length density. We treat just the first minimum.
The quadratic term in $t^{3/2}$ in (1) accounts for the possibility of
more than one short primitive line even below squared length one.
For a Euclidean ball in dimension three,
[Kleinbock and Margulis, §7.1](https://arxiv.org/pdf/math/9812088#page=19)
and [Björklund and Gorodnik, Lemma 5.3](https://arxiv.org/pdf/2201.05116#page=20)
give a leading term with remainder $O(t^3)$. Here (1) evaluates
that remainder on the full interval $[0,1]$.

**Gross lattice scale.** In [Pham, (1.9)–(1.10) and Theorem B](https://arxiv.org/pdf/2611.18167#page=4)
the Gross lattice is $\Lambda_E=(\mathbb Z+2\operatorname{End}(E))^0$,
with the reduced norm as its quadratic form. Its Gram determinant is
$4p^2$, so the covolume is $2p$. The first minimum in Pham's convention
is a length. A least positive represented **norm** $m$ therefore enters
$F$ at $m/(2p)^{2/3}$. The statements below about two independent samples
are probability identities. Transferring them to two first excesses
requires the separate argument controlling shared represented norms.

## 1. Unfolding a shortest vector

Almost surely the shortest vectors are exactly one opposite pair. For
two integer vectors distinct up to sign the equality of squared lengths
after applying a variable basis is a proper algebraic condition, of Haar
measure zero. Take a countable union. A shortest vector is primitive.

We use [Strömbergsson, §5.1, (5.1)–(5.3) and Proposition 5.1](https://arxiv.org/pdf/1008.3805#page=30).
The disintegration there applies to joint nonnegative Borel functions
of a lattice and a marked nonzero vector by extension from rectangles.
Mark a vector $v$ of length $r$ and test whether $v$ is shortest.
Only the primitive component $k=1$ of (5.1) can contribute.
After a rotation sending $v$ to $(r,0,0)$ its measure over $dv$ is

$$
 \frac{1}{\zeta(3)}\,d\mu_2(A)\,ds_1\,ds_2,
 \qquad
 \begin{pmatrix}1&0\\ s&A\end{pmatrix}
 \operatorname{diag}(r,r^{-1/2},r^{-1/2}),
 \qquad s=(s_1,s_2)^{\mathsf T}.
$$

Here the displayed matrix gives a row basis, $\mu_2$ is Haar probability
on planar unimodular lattices, and $s$ is uniform modulo $\mathbb Z^2$.
Indeed (5.2) gives this product measure before reducing the planar basis.
An integral change of planar basis preserves uniform measure on the shift
torus, and adding the first row allows reduction of the shifts modulo one.

Up to isometry a reduced planar basis is
$(1,0)/\sqrt y,(x,y)/\sqrt y$, with

$$
 0\le x\le1/2,\qquad y\ge\sqrt{1-x^2},
 \qquad d\mu_2=\frac6\pi\,\frac{dx\,dy}{y^2}.
$$

This is the usual modular fundamental domain folded along $x=0$
by reflection. Compare [Shlosman and Tsfasman, §2](https://arxiv.org/pdf/math-ph/0011040#page=5).
The invariant area of the folded region is
$\int_0^{1/2}dx/\sqrt{1-x^2}=\pi/6$.
Put $w=r^3$. For planar coordinates $(m,n)$, the smallest squared
length of a lift, multiplied by $r$, is

$$
 a(m,n)+w\|m s_1+n s_2\|_{\mathbb R/\mathbb Z}^2,
 \qquad a(m,n)=\frac{(m+nx)^2+n^2y^2}{y}.
$$

A shortest marked vector requires this expression to be at least
$w$ for all $(m,n)\ne(0,0)$. Write

$$
 a_1=\frac1y,\qquad a_2=\frac{x^2+y^2}{y},\qquad
 a_3=\frac{(1-x)^2+y^2}{y},\qquad
 h_i=\sqrt{(1-a_i/w)_+}, \qquad z_+=\max(z,0).
$$

Since $a_1\le a_2\le a_3$, a necessary condition is
$a_1\ge3w/4$, or $y\le4/(3w)$. The three corresponding shift conditions are

$$
 \|s_1\|\ge h_1,\qquad \|s_2\|\ge h_2,\qquad
 \|s_2-s_1\|\ge h_3. \tag{3}
$$

For $0<w\le\sqrt2$ these suffice. For $|n|\ge2$ the planar term alone
is at least $4y\ge2\sqrt3$. For $n=0$, $|m|\ge2$, it is at least $3w$.
For $n=1$ and $m\notin\{0,-1\}$ it is at least
$y+(1+x)^2/y\ge2$. Simultaneous change of signs covers $n=-1$.

## 2. The endpoint constraint

The following calculation also rules out $w>\sqrt2$ using only the
necessary conditions. Write

$$
 D(a)=a_1a_2-\frac14(a_1+a_2-a_3)^2=1.
$$

This quadratic polynomial is symmetric, and its partial derivatives are
nonnegative on the cone where each coordinate is at most the sum of
the other two. The point $a$ belongs to this cone, since
$a_1\le a_2\le a_3\le a_1+a_2$.

Three points $0,s_1,s_2$ on the unit circle have sum of pairwise
circular distances at most one, by comparison with the three consecutive
arcs. Thus (3) implies $\sum_i h_i\le1$. Increase the $h_i$ if needed
to numbers $k_i\in[0,1/2]$ with $\sum_i k_i=1$. Set $b_i=1-k_i^2$.
Then $a_i\ge w b_i$, and $b$ lies in the interior of the cone since
$3/4\le b_i\le1$. On the segment from $wb$ to $a$ the partial
derivatives of $D$ are nonnegative and initially positive. Hence

$$
 1=D(a)\ge w^2D(b),\qquad
 4D(b)=3-2\sum_i k_i^2+\prod_i(1-2k_i)\ge2.
$$

The identity follows by expansion using $\sum_i k_i=1$. The inequality
uses $k_i^2\le k_i/2$. Thus $w\le\sqrt2$. Equality forces $a=wb$ and
$(k_1,k_2,k_3)=(1/2,1/2,0)$ in the indicated order. It occurs only at

$$
 (a_1,a_2,a_3)=(3w/4,3w/4,w),\qquad (x,y)=(1/3,2\sqrt2/3).
$$

Both shifts equal to $1/2$ give equality there. In particular the endpoint
is attained and $T\le\gamma$. Every value in $(0,\gamma]$ is in the
support, since the lattice space is connected, the minimum is continuous,
diagonal deformations make it arbitrarily small, and Haar measure has
full support.

## 3. An integral over the whole support

Put $A=1/2-h_1$, $B=1/2-h_2$ on the allowed region and define

$$
 \Phi(c)=(A+B-c)_+^2-(A-B-c)_+^2-(B-A-c)_+^2,
 \qquad P=\Phi(h_3)-\Phi(1-h_3).
$$

Indeed after subtracting $1/2$ from both shifts the first two conditions
in (3) give the rectangle $[-A,A]\times[-B,B]$. For $c\ge0$, its area
where the absolute difference of coordinates is at least $c$ equals
$\Phi(c)$. This follows by cutting off the two equal corner triangles,
subtracting the overhangs beyond the short sides if necessary. The last
condition in (3) requires that difference to lie in $[h_3,1-h_3]$.
Thus $P$ is the required probability over the shift torus.

Integrate $dv=4\pi r^2dr$, divide by two for the opposite pair, and
use $dw=3r^2dr$. For $0\le t\le\gamma$ this gives

$$
 \boxed{F(t)=\frac4{\zeta(3)}
 \int_0^{t^{3/2}}\!\int_0^{1/2}\!
 \int_{\sqrt{1-x^2}}^{4/(3w)}
 P\,\frac{dy}{y^2}\,dx\,dw.} \tag{4}
$$

An empty $y$-interval contributes zero. The value of the integrand at
$w=0$ is immaterial. This proves absolute continuity, since $0\le P\le1$
and the folded hyperbolic area is finite.

When $w\le1$, $a_3\ge a_2\ge\sqrt{x^2+y^2}\ge1$, so $P=1-2h_1$.
At fixed $x$ the inner integral is

$$
 \frac1{\sqrt{1-x^2}}-\frac{3w}{4}
 -2w\int_{3/4}^1\sqrt{1-u}\,du
 =\frac1{\sqrt{1-x^2}}-\frac{11w}{12}.
$$

Here $u=1/(wy)$ in the part with $y>1/w$. Integration in $x$ and
$w$ proves (1).

[HaarSupport](../../../lean/GrossCrossings/Directional/HaarSupport.lean)
checks the endpoint inequalities from the three feasible shifts and the
identity for the area. For $1\le w\le\sqrt2$ it gives the quantitative
bound $u+v\le10(\sqrt2-w)$ in the next coordinates. The disintegration
of Haar measure and the integral evaluations are on paper.

## 4. The upper tail

Let $d=\sqrt2-w$ tend to zero from above. By Section 2 and compactness
of the allowed $(x,y)$ region for $w$ near $\sqrt2$, all points with
$P>0$ approach $(1/3,2\sqrt2/3)$. Use coordinates

$$
 u=a_1-3w/4,\qquad v=a_2-3w/4,\qquad 0\le u\le v.
$$

The order $u\le v$ retains only half the local quadrant and affects the
leading constant. Near the endpoint the other domain constraints on $x$
are inactive, and

$$
 \frac{dx\,dy}{y^2}=\frac{du\,dv}{2\sqrt{a_1a_2-1}},
 \qquad a_3=a_1+a_2-2\sqrt{a_1a_2-1}.
$$

The density tends to $\sqrt2$. The partial derivatives of $a_3$ in
$a_1,a_2$ both tend to $-2$. Thus

$$
 a_3-w=4d-2(u+v)+O((d+u+v)^2),\qquad
 A=u/w+O(u^2),\qquad B=v/w+O(v^2).
$$

If $P>0$, then $h_3\le A+B$, whence $a_3-w\ge-w(A+B)^2$.
Combining the estimates and using $d+u+v=o(1)$ gives $u+v=O(d)$
uniformly. Set $u=dU,\ v=dV$. The region of integration with $P>0$
is now bounded independently of $d$. For fixed $0\le U\le V$ with
$U+V<2$, eventually $a_3>w$, so $P=4AB$ and $P/d^2\to 2UV$.
For $U+V>2$ the bound $h_3\le A+B$ fails eventually.
The separating line has measure zero. Since $P\le4AB$, dominated
convergence and the Jacobian give

$$
 \int_0^{1/2}\!\int_{\sqrt{1-x^2}}^{4/(3w)}
 P\,\frac{dy}{y^2}\,dx
 \sim 2\sqrt2\,d^4
 \int_{\substack{0\le U\le V\\U+V\le2}} UV\,dU\,dV
 =\frac{2\sqrt2}{3}d^4.
$$

Using (4) and $F(\gamma)=1$ yields

$$
 1-F(t)\sim\frac{8\sqrt2}{15\zeta(3)}
       (\sqrt2-t^{3/2})^5.
$$

Since $\sqrt2-(\gamma-h)^{3/2}\sim(3/2)\sqrt\gamma\,h$, this proves
(2). Equivalently, $1-F(\gamma(1-\epsilon))\sim162\epsilon^5/(5\zeta(3))$.

## 5. Two independent samples

For independent copies $T_1,T_2$, put $T_{(1)}=\min(T_1,T_2)$ and
$T_{(2)}=\max(T_1,T_2)$. Then

$$
 \Pr(T_{(1)}\le t)=2F(t)-F(t)^2,\qquad
 \Pr(T_{(2)}\le t)=F(t)^2.
$$

For $s\le t$, the joint distribution is
$\Pr(T_{(1)}\le s,T_{(2)}\le t)=2F(s)F(t)-F(s)^2$.
At $t=\gamma-h$ the upper tails of $T_{(1)},T_{(2)}$ are asymptotic respectively
to $c^2h^{10}$ and $2ch^5$, where $c=81\gamma/(10\zeta(3))$.
For an ordered pair of first excesses with the independent limit law,
$T_{(1)}$ describes the first disagreement and $T_{(2)}$ the first norm by which
both directions have occurred. These tail statements concern the limit
law, with the lattice-size limit taken first.
