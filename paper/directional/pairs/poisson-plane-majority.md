# A strict majority of signed sums in a three-dimensional Haar lattice

A strict majority of hits forces all input points into one short subtorus.
In dimension three the leading contribution comes from a plane. Among
majorities, perfect scores have limiting probability strictly between zero
and one. Weighting by a growing falling factorial makes this probability
tend to one.

This is a three-dimensional variant of the [planar experiment](poisson-window-shape.md).
It uses **zero translation**. No arithmetic sampling theorem for Gross lattices
is assumed or proved here. The estimates concern a strict majority only.

## Statement

Let $L$ have Haar probability on the space of unimodular lattices in
$\mathbb R^3$. Given $L$, sample independent uniform points $x_i$ of
exact order $p_i$ in $\mathbb R^3/L$, for the first $m$ odd primes.
Count a sign label up to simultaneous reversal when its sum
$\sum_i\sigma_i x_i$, with $\sigma_i\in\{-1,1\}$, has a representative
of Euclidean norm at most $u$. Write $Y$ for the number of these hits.
Take $m\to\infty$ with
$$
 M=2^{m-1},\qquad (4\pi/3)u^3=x/M,\qquad 0<x<\infty\ \text{fixed}.
$$
Define the scale and a constant
$$
 A_m=u^6\prod_{i=1}^m\frac{p_i^2-1}{p_i^3-1},\qquad
 C=\frac{\pi^2+16}{2\zeta(3)}.
$$

**Proposition.** For every integer sequence $r\to\infty$, $r\le M$,
with $(a)_r=a(a-1)\cdots(a-r+1)$,
$$
 \Pr(Y=M)\sim
 \frac{\mathbb E[(Y)_r\,;\ Y>M/2]}{(M)_r}
 \sim C A_m,\qquad
 \Pr(Y>M/2)\sim C_{1/2} A_m. \tag{1}
$$
The finite constant $C_{1/2}>C$ is
$(16\pi^4-36\pi^2-192)/(3\zeta(3))$ by (5) and (6).
Thus $\Pr(Y=M\mid Y>M/2)\to C/C_{1/2}\approx 0.0383731$. Under the probability on
majorities proportional to $(Y)_r$, the corresponding limit is one.

## 1. A finite obstruction

Use all $2^m$ sign choices for this step. If $Y>M/2$, the successful
set $S$ has size $2Y>2^{m-1}$. For every $i$, the image of $S$ under the
flip of coordinate $i$ intersects $S$. Subtract the two successful
representatives, choosing the order of subtraction. This gives a lift
$w_i$ of $2x_i$ with $|w_i|\le 2u$. Consequently
$$
 p_iw_i\in L,\qquad R=2p_m u,\qquad
 V=\operatorname{span}_{\mathbb R}(L\cap\overline B_R),\qquad
 x_i\in (V+L)/L. \tag{2}
$$
Indeed $w_i\in V$, and for $p_i=2n_i+1$ the vector $-n_iw_i$
represents $x_i$. The pairs realizing the differences may depend on $i$.

Eventually $R<1$ since $p_m=O(m\log m)$. Three independent vectors of
length at most $R$ would have absolute determinant less than one, which
is impossible for a unimodular lattice. Thus $V$ is a line or plane on
this event. For fixed $L$ and $k=\dim V$, the lattice $L\cap V$ is
primitive, so a basis extends to one of $L$. In those coordinates the
probability that all points belong to this subtorus is
$$
 B_k=\prod_{i=1}^m \frac{p_i^k-1}{p_i^3-1}.
$$
The numerator counts nonzero vectors in $\mathbb F_{p_i}^k$.
Conditional on membership, the inputs remain independent and uniform
on those nonzero vectors.

## 2. Removing lines and large planes

The only lattice averaging theorem we need is the primitive-frame
formula in [Strömbergsson and Södergren, Theorem 2.5 (2022 preprint)](https://arxiv.org/pdf/2211.05454#page=7),
which cites [Macbeath and Rogers (1958)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/siegels-mean-value-theorem-in-the-geometry-of-numbers/99629CC1167820C5C875DA8B4947CB4F),
Theorem 1 and formula (13). For $k=1,2$ and nonnegative Borel $f$,
$$
 \mathbb E_L\sum_{(v_1,\ldots,v_k)\ \mathrm{primitive\ in}\ L}
 f(v_1,\ldots,v_k)
 =
 \frac{\int_{(\mathbb R^3)^k} f}{\prod_{j=4-k}^{3}\zeta(j)}. \tag{3}
$$
These are **ordered** frames extendible to a lattice basis, a stronger
requirement than primitivity of the individual vectors. See also
[Xing, Definition 2.16 and Theorem 2.17 (2022)](https://arxiv.org/pdf/2212.14373#page=19).
We apply (3) only to bounded functions of bounded support. Its dimension
restriction $k<3$ is independent of the growing moment order $r$.

If $V$ is a line, (3) bounds its probability by $O(R^3)$ using a shortest
primitive vector. Its majority contribution is at most
$$
 O(R^3 B_1)=o(A_m),\qquad B_1/B_2=\prod_i(p_i+1)^{-1},
$$
because $u^{-3}=O(M)$ and the product beats every fixed exponential in $m$.

If $V$ is a plane, take a shortest vector $v$ of $L\cap V$, extend to a
basis $v,w$ there, and reduce $w$ modulo $v$ to
$2|v\cdot w|\le |v|^2$. With $a=|v|$, $b=|w|$, the height $h$ of
$w$ over the first line satisfies $h\ge\sqrt3\,b/2$. Any vector
independent of $v$ with $w$-coefficient of absolute value at least two
has length at least $2h>b$. For coefficient $\pm1$, reduction already
minimizes the length. Hence $b$ is the second minimum, so $b\le R$.
By (3) with both vectors in $\overline B_R$ the probability of this
plane event is $O(R^6)$.

Suppose $b>20u$. Given all inputs in the plane, write their second
coordinates as $d_i/p_i$ modulo one in the reduced basis. The short
representatives $w_i$ in (2) belong to $V$, so
$\|2d_i/p_i\|_{\mathbb R/\mathbb Z}\le 2u/h<1/8$. Multiplication by
two permutes the residues. Of the $p_i^2-1$ nonzero pairs, at most
$p_i(p_i/4+1)$ meet this restriction. Their proportion is at most
$2/3$ for every odd prime. Independence bounds the contribution by
$$
 O\big(R^6 B_2(2/3)^m\big)=o(A_m).
$$
The same omissions cost $o(A_m)$ in the normalized weighted statistic
since $0\le (Y)_r/(M)_r\le1$.

## 3. Scaling the small plane

Use the following fixed domain of scaled bases:
$$
 D=\{(v,w)\in(\mathbb R^3)^2:0<|v|\le|w|\le20,\quad
         2|v\cdot w|\le |v|^2,\ \dim\langle v,w\rangle=2\}.
$$
Here $(uv,uw)$ is a primitive pair in $L$. Eventually $20u<R<1$.
Any such pair spans $V$ by the determinant argument. Conversely every
plane of Section 2 with $b\le20u$ supplies such a pair.
For a reduced pair the height argument above also shows the first vector
is shortest. Away from the equalities $|v|=|w|$ and
$2|v\cdot w|=|v|^2$, the shortest direction is unique and, up to sign,
there is just one reduced second basis vector. Thus there are exactly
four ordered bases, from the two individual signs. These equalities
have measure zero in the frame integral, hence also occur with
probability zero by (3).

The height of the next lattice layer over the plane is the reciprocal
of its covolume, at least $1/(400u^2)>u$. For inputs in the subtorus
the disk test therefore uses only the plane lattice. Write
$A(t_1,t_2)=t_1v+t_2w$ for its scaled basis map and define
$$
 E_A=\{t\in\mathbb R^2/\mathbb Z^2:
   \min_{n\in\mathbb Z^2}|A(t-n)|\le1\},\qquad H(A)=\operatorname{area}(E_A)
$$
using probability area on the coordinate torus. Given this basis,
the $m$ inputs are independent $y_i/p_i$ for uniform nonzero
$y_i\in\mathbb F_{p_i}^2$. Let $\nu_m$ be the empirical probability of the
$2^m$ signed sums on the coordinate torus. Then $Y/M=\nu_m(E_A)$ by
reversal symmetry. Each statistic is invariant under changes between
the four bases because the conditional uniform laws are preserved.

For each of the three statistics in (1), let $F_m(A)$ denote its
conditional expectation on this coordinate torus. In the second case we
include the indicator and divide by $(M)_r$. The previous estimates
and (3), applied after averaging the independent inputs, give
$$
 \frac{\text{statistic}}{A_m}
  =\frac{1}{4\zeta(3)\zeta(2)}\int_D F_m(A)\,dv\,dw+o(1). \tag{4}
$$
Indeed the input probability is $B_2$, the rescaling Jacobian is $u^6$,
and the multiplicity is four. Measurability follows by testing all
integer translates and averaging over finite sets.

### Conditional equidistribution

At each fixed nonzero frequency $k\in\mathbb Z^2$,
$$
 \widehat\nu_m(k)=\prod_{i=1}^m\cos(2\pi k\cdot y_i/p_i).
$$
For a prime that does not divide both coordinates of $k$, the mean
square of its factor is $(1-1/(p_i^2-1))/2$. This follows by expanding
the cosine square and omitting the zero vector in the character sum
at $2k$. There are only finitely many exceptional primes for this $k$.
Independence gives $\mathbb E|\widehat\nu_m(k)|^2=O_k(2^{-m})$.

Couple all $m$ by using a single independent sequence. Summability and
countability give simultaneous almost sure convergence to zero at every
nonzero frequency. Trigonometric polynomial approximation gives weak
convergence to Haar probability. For every fixed $A$ the boundary of
$E_A$ has measure zero, being contained in a countable union of ellipse
boundaries in a fundamental square. Hence $Y/M\to H(A)$ almost surely.

If $H(A)=1$, closedness implies $E_A$ is the entire torus and $Y=M$
exactly. If $H(A)<1$, the perfect-score indicator eventually vanishes
and $(Y)_r/(M)_r\le(Y/M)^r\to0$. For the majority indicator we need
to discard $H(A)=1/2$. Along each ray $aA$ with $a>0$, $H(aA)$ is the
probability that the distance function of $A$ is at most $1/a$. This
continuous function on the connected torus takes every value between
zero and its maximum. Every open interval in that range has preimage
of positive area. Thus the level $1/2$ occurs at most once per ray
and is null by polar coordinates.

Bounded convergence in (4) now gives the three limits with
$$
 C=\frac{\int_D \mathbf1_{\{H(A)=1\}}\,dv\,dw}{4\zeta(3)\zeta(2)},
 \qquad
 C_{1/2}=\frac{\int_D\mathbf1_{\{H(A)>1/2\}}\,dv\,dw}{4\zeta(3)\zeta(2)}.
 \tag{5}
$$
The strict inequality follows near a square of side $3/2$. Its cell
contains the inscribed disk of radius $3/4$, covering proportion
$\pi/4>1/2$, while its corners have distance $3\sqrt2/4>1$.
Both strict inequalities persist into the interior of $D$ by continuity
of $H$, obtained by dominated convergence off the ellipse boundaries.
Locally the linear maps have a common positive lower singular-value
bound, so only finitely many translates need to be tested.

## 4. Evaluation of the perfect-score constant

Choose the sign of $w$ so $v\cdot w\ge0$. Then
$a=|v|\le b=|w|\le c=|v-w|$ are sides of a nonobtuse triangle. Its circumradius $q$
equals the covering radius of $\mathbb Zv+\mathbb Zw$. To see this,
let $o$ be its circumcenter. For any integers $j,k$,
$$
 |jv+kw-o|^2-q^2=j(j-1)a^2+k(k-1)b^2+2jk\,v\cdot w\ge0.
$$
For $jk<0$, putting $l>0$ for the positive coefficient and $-h<0$ for
the other gives a lower bound $a^2((l-h)^2+l(h-1)+h)$. Conversely, for
each point $z$ in the triangle the barycentric average of its squared
distances to the vertices is $q^2-|z-o|^2$. This proves coverage by
the disks of radius $q$, since the cell splits into two such triangles.
When $q\le1$ the cutoff $b\le20$ is automatic.

Writing $t$ for the cosine of the angle between $v,w$, spherical
coordinates give $8\pi^2a^2b^2\,da\,db\,dt$. For $t\ge0$, passing
to $c$ gives $8\pi^2abc\,da\,db\,dc$. Restoring both signs and dividing
by six to drop the side ordering, the numerator for $C$ in (5) is
$$
 \frac{8\pi^2}{3}\int_{\text{nonobtuse},\,q\le1} abc\,da\,db\,dc.
$$
With $a=2q\sin\alpha$ and cyclically, $\gamma=\pi-\alpha-\beta$,
the absolute Jacobian from $(q,\alpha,\beta)$ is
$8q^2\sin\alpha\sin\beta\sin\gamma$. Integrating in $q$ gives the last
integral as $(64/6)I$, where $x'=\pi/2-\alpha$, $y'=\pi/2-\beta$ give
$$
 I=\int_{x',y'>0,\ x'+y'<\pi/2}
     \cos^2 x'\cos^2 y'\sin^2(x'+y')\,dx'\,dy'
   =\frac{3(\pi^2+16)}{256}.
$$
Indeed, at $s=x'+y'$ the integral of the two cosine squares over
$0<x'<s$ is $s/4+5\sin(2s)/16+s\cos(2s)/8$.
Substituting into (5) and using $\zeta(2)=\pi^2/6$ gives the stated $C$.

## 5. Evaluating the majority constant

More generally, fix $1/2\le a<1$. Formula (4) and the null-level
argument give
$$
 \Pr(Y>aM)\sim C_a A_m,\qquad
 C_a=\frac{\int_D\mathbf1_{\{H(A)>a\}}\,dv\,dw}{4\zeta(3)\zeta(2)}.
$$
For $1/2\le a\le\pi/4$ this integral has the explicit value
$$
 C_a=\frac{2\pi^4-(9\pi^2+48)a}{3\zeta(3)a^3}. \tag{6}
$$

To compute it, use plane coordinates $v=(l,0)$, $w=(lX,lY_0)$ with
$l>0$ and rotate the frame in three-space. Reduction gives the domain
$\mathcal F=\{|X|\le1/2,\ Y_0>0,\ X^2+Y_0^2\ge1\}$.
On $H(A)>a$ the cutoff $|w|\le20$ is redundant. Projection to the
normal circle of length $lY_0$ gives $H(A)\le2/(lY_0)$, hence
$|w|\le 8/\sqrt3$. Spherical coordinates for $v$ and cylindrical
coordinates for $w$ about $v$ give, with $\lambda=l\sqrt{Y_0}$,
$$
 dv\,dw=8\pi^2 l^5Y_0\,dl\,dX\,dY_0
       =8\pi^2\lambda^5\,d\lambda\,\frac{dX\,dY_0}{Y_0^2}.
$$
For the area-one shape $(1,X+iY_0)/\sqrt{Y_0}$ let $R_a$ be the unique
radius giving covered area $a$. Integration over $0<\lambda<1/R_a$
now gives
$$
 C_a=\frac{2}{\zeta(3)}\int_{\mathcal F}R_a^{-6}\frac{dX\,dY_0}{Y_0^2}.
$$

For $Y_0\le\pi/(4a)$ the radius $\sqrt{a/\pi}$ does not exceed half
the shortest length $1/\sqrt{Y_0}$ and gives area $a$. This part of
$\mathcal F$ has measure $\pi/3-4a/\pi$, since the cutoff is at least
one and the whole domain has measure
$\int_{-1/2}^{1/2}(1-X^2)^{-1/2}\,dX=\pi/3$.

In the remainder write $t=1/Y_0$. The horizontal period is $\sqrt t$
and the height between layers is $1/\sqrt t$. Up to radius
$1/(2\sqrt t)$ the disk projects without overlap between distinct
layers. After reducing horizontally, the area equals the area in the
vertical strip of width $\sqrt t$ centered on the disk. At the upper
radius this strip contains the centered ellipse with semiaxes
$\sqrt t/2,1/(2\sqrt t)$, of area $\pi/4$. At the lower radius
$\sqrt t/2$ the disk has area $\pi t/4\le a$. Thus $R_a$ lies between
the two radii. Put $\alpha=\arcsin(\sqrt t/(2R_a))$ and
$F=\alpha+\sin\alpha\cos\alpha$. Integrating the disk chords gives
$$
 a=2R_a^2 F,\qquad t=2a\sin^2\alpha/F,\qquad
 \frac{dt}{d\alpha}=\frac{4a\alpha\sin\alpha\cos\alpha}{F^2}.
$$
The shape integral on this part, of full width one in $X$, becomes
$$
 \int_0^{4a/\pi}R_a^{-6}\,dt
 =\frac{32}{a^2}\int_0^{\pi/2}\alpha\sin\alpha\cos\alpha\,F\,d\alpha
 =\frac{5\pi^2-16}{2a^2}.
$$
The two terms in the middle integral are $\pi^2/16-1/4$ and
$\pi^2/64$. Adding the first part
$(\pi/3-4a/\pi)(\pi/a)^3$ and multiplying by $2/\zeta(3)$ proves (6).
For $a>\pi/4$ the frame integral still applies. The one-strip argument
no longer covers all the shapes.

## 6. Consequence and remaining question

On any subsequence with $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$,
$$
 \frac1m\log\mathbb E[(Y)_r\,;\ Y>M/2]\longrightarrow
 \log\lambda+1-\log2.
$$
Indeed $r=O(\log m)$, so $(M)_r\sim M^r$, and $\log B_2=-\sum_i\log p_i+O(1)$.
The prime number theorem gives
$m^{-1}\sum_i\log p_i=\log m+\log\log m-1+o(1)$ by averaging
$\log p_i=\log i+\log\log i+o(1)$ from $i=2$ onward.

Thus $\lambda>2/e$ suffices for exponential growth of the entire
factorial moment. Proving a sharp transition would also require an
upper bound for $Y\le M/2$. The exact rate above leaves subexponential
behavior at equality open. No conclusion for an arbitrary common
two-torsion shift follows from the perfect-score argument.

## Verification scope

Run `python -B -O check_poisson_majority.py` in this directory for a
[numerical cross-check](check_poisson_majority.py) of the frame and
shape calculations. The values are $C\approx10.76055731$ and
$C_{1/2}\approx280.41925343$. The numerical checks do not enter the proof.

The Lean file [SignFiberPlaneMajority](../../../lean/GrossCrossings/Directional/SignFiberPlaneMajority.lean)
proves the majority edge, the short lift of each doubled input and the
common-span conclusion (2) for odd annihilators bounded by $p_m$.
It allows an arbitrary common translation before identifying opposite
signs. The determinant argument, lattice averages, distributional
limits and integral evaluation are paper proofs. Equation (1) is a
result about a three-dimensional random lattice. Transferring it to
arithmetic samples would require separate estimates at the rare scale
$A_m$.
