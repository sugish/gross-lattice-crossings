# The full law of the three lengths and pairwise angles

Let $L$ have Haar probability on the space of covolume-one lattices in
$\mathbb R^3$. Write $r\le s\le t$ for its three successive **lengths**
(the variables $s,t,w$ of [the short-plane paper](gross-minima.tex)).
Choose a shortest nonzero vector $v$, a shortest vector $w$ off its
line, and a shortest vector $a$ off their plane. The greedy lengths are
the successive minima since any independent family of size $j$ has
a member outside the span of the first $j-1$ choices.

We give the joint law on the full range, including $rs^2>1$, where
counting all eligible planes with multiplicity can give a strict excess.
A planar Voronoi cell gives the correction. Integrating out the lengths
leaves a **one-dimensional integral for the joint density of the three
angle cosines**. One additional cutoff in the same integral gives the
distribution of the third length together with these angles.

## 1. Statement and sign convention

The three ordered lines are unique almost surely. Give $v$ a fair sign,
choose the sign of $w$ so that $v\cdot w\ge0$, and give $a$ an independent
fair sign. Define

$$
 c=\frac{v\cdot w}{rs},\qquad
 \alpha=\frac{v\cdot a}{rt},\qquad
 \beta=\frac{w\cdot a}{st},\qquad
 G=1-c^2-\alpha^2-\beta^2+2c\alpha\beta.
$$

To obtain the three unoriented angles, take the arccosines of the
absolute values. For three independently signed vectors use
$(\sigma c,\alpha,\sigma\beta)$ with an independent fair sign $\sigma$.
The signs of the three cosines cannot in general be chosen independently.

**Theorem.** Put $R=r/s,\ S=s/t$ and

$$
 Q(R)=1+R^2-2Rc,\qquad
 M(R)=\max\left\{\frac{2|\alpha|}{R},\ 2|\beta|,\
                 \frac{2|\beta-R\alpha|}{Q(R)}\right\}.
$$

The joint density with respect to $dR\,dS\,dc\,d\alpha\,d\beta$ is

$$
 \frac{8}{\zeta(3) R S G^2}                                                 \tag{1}
$$

on $0<R,S\le1,\ 0\le 2c\le R,\ G>0,\ M(R)\le S$, and zero elsewhere.
Recover the lengths by

$$
 t=(R S^2\sqrt G)^{-1/3},\qquad s=St,\qquad r=Rs.                        \tag{2}
$$

In particular the full law has five free coordinates. The lengths and
cosines obey a determinant identity and have no six-dimensional density.

For $0<c<1/2,\ G>0$ the joint density in the three cosines, restricted
to $t\le B$ for $0<B<\infty$, is

$$
 g_B(c,\alpha,\beta)=\frac{8}{\zeta(3)G^2}
 \int_{2c}^1
 \left[\log\frac{1}{\max\{M(R),(R B^3\sqrt G)^{-1/2}\}}\right]_+
 \frac{dR}{R}.                                                           \tag{3}
$$

Here $[x]_+=\max(x,0)$. Omit the term involving $B$ to obtain $g_\infty$.
The latter can be infinite at $\alpha=\beta=0$, a null set.
Values on faces can be set arbitrarily. Outside the angular domain
the density is zero. The mass of $g_B$ is $\Pr(t\le B)$.
For angle densities in radians multiply by the product of the three
sines after the corresponding cosine substitutions and sign choices.

## 2. The marked primitive pair measure

A primitive ordered pair $v,w$ in $L$ extends to a basis of $L$.
Set $D=\mathbb Zv+\mathbb Zw$, $P=\mathbb Rv+\mathbb Rw$,
$A=|v\times w|$, $n=(v\times w)/A$ and $H=1/A$. Every positive
completion has the form

$$
 a_0=Hn+z,\qquad z\in P,\qquad z\bmod D\text{ fixed}.
$$

Write $z=\xi v+\eta w\bmod D$. Under the measure which counts
**all primitive ordered pairs** and integrates over $L$, the measure
in these coordinates is

$$
 \frac{dv\,dw}{\zeta(3)\zeta(2)}\,d\xi\,d\eta,
 \qquad (\xi,\eta)\in\mathbb R^2/\mathbb Z^2,                              \tag{4}
$$

with normalized torus measure. In particular the torus is uniform
*before* the test that the pair realizes the first two ambient minima.

**Proof.** For the marginal on pairs apply
[Strömbergsson and Södergren, Theorem 2.5, (2.7)](https://arxiv.org/pdf/2211.05454#page=7)
to nonnegative Borel functions with $n=3,k=2$. This is the primitive
frame formula attributed there to Macbeath and Rogers.

Here is the extra argument for the mark. Write $F$ for the open set of
independent real pairs and use matrices with basis vectors as columns.
For $J=\mathrm{SL}_3(\mathbb R)$ put

$$
 N_{\mathbb Z}=\{[e_1,e_2,e_3+i e_1+j e_2] : i,j\in\mathbb Z\}.
$$

The space of marked lattices $(L,v,w)$ is $J/N_{\mathbb Z}$ since the
only freedom in the third positive basis column is adding an integer
combination of the first two. It is identified continuously in both
directions with $F\times(\mathbb R^2/\mathbb Z^2)$ by the section
$[v,w,Hn]$ and the two coefficients above. The counting measure
integrated against Haar probability is left $J$-invariant and locally
finite by its marginal. The product on the right of (4) is also
invariant. Indeed $g\in J$ preserves $dv\,dw$, and $g(Hn)$ differs
from the normal completion of $gv,gw$ by a vector in their span, since
both completions give determinant one. The change of the two mark
coordinates is a translation depending on the pair.

These invariant Radon measures are proportional. To see uniqueness
directly, lift either to $J$ by summing each compactly supported test
over the discrete fibres of $J\to J/N_{\mathbb Z}$. The sum is locally
bounded with compact support on the quotient, as follows by local
sections and discreteness of the subgroup. The resulting measures
are left Haar measures on $J$. Their proportionality descends by
using test functions supported in evenly covered charts. Equality
of the two pair marginals now proves (4). This avoids assuming
that invariance under rotations by itself gives uniformity on a torus.
For a related block decomposition with a Lebesgue factor see
[Kim, Lemma 10](https://arxiv.org/pdf/2005.10874#page=14).

Ties may be discarded throughout this Haar computation. In a basis
matrix $g\in J$, each equality of lengths of different lines,
$|g m|=|g m'|$ for $m,m'\in\mathbb Z^3$ independent, lies in a proper
real analytic zero set. So does orthogonality of such a pair. For
instance, send them to independent columns of different lengths with
nonzero inner product and adjust the third column to give determinant
one. Haar measure has a smooth density in the charts of the connected
group $J$. A countable union and projection through countably many
local charts suffice. The same conclusion for any ties relevant to
a reduced primitive pair follows from (4) by deleting the reduction
faces, the orthogonality face $c=0$, the boundaries of planar Voronoi
cells and the possible tie $|z|^2=s^2-A^{-2}$ for the third length.
The last locus in the displacement plane is a circle, a point or empty.

## 3. The single-layer test

Call a primitive pair reduced if
$r=|v|\le |w|=s$ and $2|v\cdot w|\le r^2$. Such a pair realizes the
successive minima of $D$. Indeed, in $m v+j w$, $|j|\ge2$ gives a
squared perpendicular component at least $4(s^2-r^2/4)$, while for
$|j|=1$ the minimum is attained at $m=0$. Conversely, a shortest
ambient pair is reduced by comparison with $w\pm v$ and is primitive.
If the plane section contained a nontrivial coset of $D$, rounding
both coordinates would give a representative $xv+yw$ with
$|x|,|y|\le1/2$. A nonzero representative on the first line is shorter
than $r$. Off it the representative is strictly shorter than $s$
by independence and the triangle inequality. This proves saturation,
and the torsion-free quotient of rank one gives a completion.

Represent $z$ in the closed Voronoi cell $V$ of $D$ about zero.
By (4) its probability element is $dz/A$, where $dz$ is Euclidean
area on $P$. Boundaries have area zero. The closest point in layer
$Hn+P$ among vectors of $L$ has squared length

$$
 T^2=H^2+|z|^2 .
$$

Rounding first in the direction of the component of $w$ orthogonal to
$v$, then in the $v$ direction, gives

$$
 |z|^2\le \frac{r^2+|w-(v\cdot w)v/r^2|^2}{4}
 \le \frac{r^2+s^2}{4}\le \frac{s^2}{2}.
$$

If $T<s$ the pair fails the ambient test. If $T\ge s$, then
$H^2\ge s^2/2$ and $T^2\le 2H^2$. Every point in layer $kHn+P$
with $|k|\ge2$ has squared length at least $4H^2>T^2$.
The opposite layer is obtained by negation. Thus **$T\ge s$ is
necessary and sufficient**, and in this case $t=T$. Besides giving
a third minimum this proves that the three selected vectors are a
basis, so their Gram determinant equals one.

For $v\cdot w\ge0$ put $x=v\cdot z$, $y=w\cdot z$. The cell is
given by just three pairs of inequalities

$$
 2|x|\le r^2,\quad 2|y|\le s^2,\quad
 2|y-x|\le |w-v|^2.                                                      \tag{5}
$$

In fact the defining tests are $2z\cdot d\le|d|^2$ for every $d\in D$.
The tests on $\pm v,\pm w,\pm(w-v)$ imply all of them. For equal
coefficient signs, use a nonnegative integer combination of $v,w$ or
their negatives. For opposite signs, decompose into the two directions
$v,v-w$ or $-w,v-w$, or their negatives, by subtracting the smaller
coefficient magnitude from the larger one. Each pair of directions
has nonnegative inner product since $0\le v\cdot w\le r^2/2\le s^2/2$.
For such a pair the squared norm of a nonnegative integer combination
dominates the same combination of squared norms. This proves (5).

## 4. From the plane count to the joint density

Set $u=2(v\cdot w)/r^2=2sc/r$ under the acute sign convention.
In spherical coordinates for $v$, followed by polar coordinates for
$w$ about the $v$ axis, the factor $dv\,dw$ after integrating
rotations is

$$
  8\pi^2 r^2s^2\,dr\,ds\,dc=4\pi^2r^3s\,dr\,ds\,du,\qquad 0\le u\le1 .
$$

We keep just the acute half of the pairs. Almost surely each *accepted*
lattice contributes two such ordered shortest pairs, related by
simultaneous negation. For the positive completion these two choices
give opposite pairs $(x,y)$ with equal weights, since the oriented
normal stays fixed. Giving the third vector an extra fair sign preserves
this distribution. Equivalently the cell itself is centrally symmetric.
Hence (4), division by two and $\zeta(2)=\pi^2/6$ give the law

$$
 \frac{12r^3s}{\zeta(3)}\,dr\,ds\,du\,
 \frac{\mathbf1_{z\in V}\mathbf1_{H^2+|z|^2\ge s^2}}{A}\,dz ,
 \quad 0<r\le s,\quad 0\le u\le1.                                      \tag{6}
$$

In these coordinates the actual joint density of $(r,s,u)$ is the plane
intensity times

$$
  1-\frac{\operatorname{area}(V\cap B(0,\rho))}{A},
  \qquad \rho=\sqrt{[s^2-A^{-2}]_+},\qquad A=rs\sqrt{1-c^2}.                \tag{7}
$$

For $rs^2\le1$ this factor equals one. At larger products the disk may
remove some or even all of the cell. For $\rho\le r/2$ its intersection
has area $\pi\rho^2$ since the shortest vector in $D$ has length $r$.
Formula (7) uses no independence of different planes.

The planar map $z\mapsto(x,y)$ has absolute Jacobian $A$, so in (6)
the measure on the cell becomes $dx\,dy/A^2$. With $d=rsc$, the
remaining condition reads

$$
 t^2=H^2+|z|^2
    =\frac{1+s^2x^2-2dxy+r^2y^2}{A^2}\ \ge s^2.                         \tag{8}
$$

Replace $x,y$ by $rt\alpha,st\beta$. For fixed $r,s,c$, (8) gives
$t=1/(rs\sqrt G)$. The transformation is bijective between the
whole $(x,y)$ plane and the open ellipse $G>0$ before the cell and
ordering restrictions. Its Jacobian in the reverse direction is

$$
 \left|\frac{\partial(x,y)}{\partial(\alpha,\beta)}\right|
 =rs t^2\left(1+\frac{\alpha^2-2c\alpha\beta+\beta^2}{G}\right)
 =\frac{rs t^2(1-c^2)}{G}.
$$

Combining with $du=(2s/r)\,dc$ at fixed $r,s$ gives
$24\,dr\,ds\,dc\,d\alpha\,d\beta/(\zeta(3)rsG^2)$.
At fixed angles the map $(\log r,\log s)\mapsto(\log R,\log S)$
has matrix with rows $(1,-1),(1,2)$ and determinant three.
The reduction condition becomes $2c\le R$, and (5) becomes

$$
 2|\alpha|\le RS,\qquad 2|\beta|\le S,\qquad
 2|\beta-R\alpha|\le S Q(R).
$$

Together with $0<R,S\le1$ these are all the tests. This proves (1)
and (2), with total mass one by the exact count in (6).
Integrating $dS/S$ over the remaining interval proves (3).

## 5. Ways to check the integral

* **Short planes.** For $0<a_1\le a_2$ and $a_1a_2^2\le1$ the correction
  in (7) vanishes throughout $r\le a_1,\ s\le a_2$. Integrating (6)
  gives $a_1^4(3a_2^2-2a_1^2)/(2\zeta(3))$, including the known
  $1/(2\zeta(3))$ for $s\le1$.
* **A fixed triple of cosines.** At $c=\alpha=\beta=1/4$ one has
  $G=27/32$ and $Q(R)\ge1$ for $R\in[1/2,1]$.
  Then $M=1/(2R)$ and (3) gives
  $g_\infty=4(\log 2)^2/(\zeta(3)(27/32)^2)$.
* **A sign-sensitive face.** Take $R=4/5,\ S=16/25,\ c=\alpha=1/4$.
  For $\beta=1/4$ the pair of ratios is allowed. Changing just $\beta$
  to $-1/4$ keeps $G>0$ and passes the first two tests in (5), but
  $2|\beta-R\alpha|/Q(R)=45/62>16/25$. Dropping the third test would
  put positive density on an open set of impossible configurations.
* **Finite evaluation.** For $0<c<1/2$ and $(\alpha,\beta)\ne(0,0)$ partition $[2c,1]$ at the
  roots of $\beta-R\alpha$, the crossings of the positive terms inside
  the maximum in (3), and their crossings with one. These are polynomial
  tests after clearing positive denominators and squaring positive
  quantities. Identical terms need no split. On every surviving
  interval the integrand against $dR/R$ is a linear combination of
  constants, $\log R$ and logarithms of absolute values of linear
  or quadratic polynomials. Thus a single quadrature suffices.
  Alternatively, factor over $\mathbb C$ and use the real function
  $F(z)=-\int_0^1\log|1-uz|\,du/u$. A factor $\log|1-Rz|$ on an
  interval $[a,b]$ contributes $F(az)-F(bz)$.

## 6. An independent check over the entire first window

Let $1<b^3<2/\sqrt3$ and put $h=\log b^3$. We recover the
dimension-three Dirichlet integral for the third minimum from (7).
This checks the normalization on a whole interval.

First, a ball of radius $b$ containing three independent lattice
vectors contains just three lattice lines. The three vectors give
a basis since the absolute determinant is a positive integer below
two. Any fourth line would have a short representative with basis
coefficients in $\{0,\pm1\}$ by the same determinant bound on replacing
one column. Negate columns to make its nonzero coefficients positive.
If just two occur, the corresponding two vectors and their sum have
length at most $b$. Their parallelogram has area at most
$\sqrt3 b^2/2$. Indeed, squaring the area gives at most
$q(4b^2-q)/4$ by using sum and difference, where $q$ is the squared
sum length and $0\le q\le b^2$. This contradicts determinant one.
If three occur, the Gram matrix has trace at most $3b^2$ and
Rayleigh quotient $q\le b^2/3$ on the all-ones vector. Hadamard's
inequality in an orthonormal basis starting in that direction bounds
its determinant by $q(3b^2-q)^2/4\le16b^6/27<1$, also impossible.

Thus the number of planes spanned by vectors of length at most $b$
is zero, one or three according as the short vectors span dimension
at most one, two or three. The mean plane count follows by integrating
(6) before the test $T\ge s$. Hence

$$
 \frac{b^6}{2\zeta(3)}-\Pr(s\le b)=2\Pr(t\le b).                           \tag{9}
$$

Write $J=\sqrt{1-c^2}$. For the disk in (7) to have positive area
we need $Rs^3J>1$. Then $RJ>\sqrt3/2$, so $c<1/2$ and
$2cJ\le\sqrt3/2<RJ$. The reduction test $2c\le R$ is automatic.
Also

$$
 \rho^2/s^2=1-(R^2s^6J^2)^{-1}
 < 1-3/(4R^2)\le R^2/4 .
$$

The last inequality is $(1-R^2)(3-R^2)\ge0$. Thus the whole disk
lies in the cell, and the left side of (9) times $\zeta(3)$ equals

$$
 24\pi\int_0^1\!\int_0^1\!\int_0^b
    \frac{R s^5}{J}\left[1-(RJ s^3)^{-2}\right]_+
       ds\,dR\,dc.
$$

Only $RJb^3>1$ contributes. With $w=\log(RJb^3)$, the inner integral
is $(e^{2w}-1-2w)/(6RJ^3)$. Integrate next in $w$ using $dw=dR/R$,
and put $y=c/J$, so $dy=dc/J^3$. Define
$L=h-\tfrac12\log(1+y^2)$ and $F(L)=(e^{2L}-1)/2-L-L^2$. This gives

$$
 \zeta(3)\Pr(t\le b)=2\pi\int_0^{\sqrt{e^{2h}-1}} F(L)\,dy
 =4\pi\int_{\substack{x,z\ge0\\x+z\le h}}
       \sqrt{e^{2x}-1}\,(e^{2z}-1)\,dx\,dz.                               \tag{10}
$$

For the last equality set $x=\tfrac12\log(1+y^2)$ and integrate by
parts. The endpoint terms vanish and
$F'(h-x)=2\int_0^{h-x}(e^{2z}-1)\,dz$.

Indeed, write $f(x)=(e^{2x}-1)/(2x)$ with $f(0)=1$.
For $(W_1,W_2,W_3)$ of Dirichlet law with parameters $(1,3/2,2)$,
putting $x=hW_2,\ z=hW_3$ in (10) gives exactly

$$
 \Pr(t\le b)=\frac{64\sqrt2\pi}{105\zeta(3)}h^{7/2}
    \mathbb E\left[\sqrt{f(hW_2)}\,f(hW_3)\right].
$$

The expectation is $1+11h/18+O(h^2)$ since $f(x)=1+x+O(x^2)$,
$\mathbb E W_2=1/3$ and $\mathbb E W_3=4/9$.

## 7. Arithmetic scope and comparison

The ordered lengths and the angles of the ordered lines are
rotation-invariant and continuous at each lattice with unique shortest
lines in these choices. Indeed a bounded ball uses just finitely many
integer labels locally in a basis chart, by local boundedness of the
inverse basis. Strict comparisons persist in that chart. For the signed
law one may average a bounded continuous test over the sign choices
from Section 1, and delete also the null locus $c=0$. On ambiguous
samples set the angles to a fixed default. These statistics are Borel
by countable comparisons in basis charts.

Consequently [Pham, Theorem A and (1.10)](https://arxiv.org/pdf/2611.18167#page=4)
and almost-everywhere continuity give weak convergence to (1)–(2).
This applies to Gross lengths divided by $(2p)^{1/3}$ and to
trace-zero lengths divided by $(p/2)^{1/3}$, for uniform and
inverse-automorphism weighted samples of geometric supersingular
isomorphism classes as primes $p$ tend to infinity. Each family is
treated separately. This deduction uses no arithmetic independence of
the torus mark and supplies no uniform shrinking-window error.

[Forrester, §4.4](https://arxiv.org/pdf/1604.07462#page=19) treats the
three-dimensional lengths and angles numerically and highlights the
difficulty of integrating the reduction inequalities.
[Fukshansky and Robins, Lemmas 2.3 and 3.1](https://arxiv.org/pdf/1006.0743#page=5)
give deterministic angle constraints and sign choices.
The primitive frame average, the reduction geometry and the arithmetic
equidistribution input are established tools. The calculation here
combines them into an explicit full density and the angular integral
(3). No priority claim is made.

[WindowVoronoi.lean](../../lean/GrossCrossings/Directional/WindowVoronoi.lean)
addresses the geometric test in Section 3. Its input includes a planar
shortest pair, an integral completion, a shift in the closed cell and a
nonzero perpendicular step.
[WindowVoronoiFaces.lean](../../lean/GrossCrossings/Directional/WindowVoronoiFaces.lean)
proves the equivalence of (5) with the full family of distance tests.
[WindowActualTriple](../../lean/GrossCrossings/Directional/WindowActualTriple.lean)
derives an integral basis from the successive minimizing vectors.
[WindowVoronoiGram](../../lean/GrossCrossings/Directional/WindowVoronoiGram.lean)
proves the positive-definiteness and cell tests, and puts a minimizing
triple into the domain of (1).
[WindowAngularRealization](../../lean/GrossCrossings/Directional/WindowAngularRealization.lean)
proves the converse. Every allowed point, including one with ties,
occurs for a minimizing triple in an integral span of covolume one.
At a tie the theorem is about existence, with no prescribed tie-breaking rule.
[WindowTripleLabels](../../lean/GrossCrossings/Directional/WindowTripleLabels.lean)
proves local constancy of the three integer labels up to signs at a
lattice without ties. The Haar calculation and the change of variables
are paper arguments. See [the transfer note](window-transfer-v17.md)
for the scope of the arithmetic application.

### A second derivation of the density factor

Use the determinant slice in [the basis integral](window-density-v17.md).
The first two directions give $8\pi^2\,dc$. Relative to their orthonormal
frame the positive third direction has coordinates
$(\alpha,(\beta-c\alpha)/J,\sqrt G/J)$ with $J=\sqrt{1-c^2}$.
Its area element is $d\alpha\,d\beta/\sqrt G$. Eliminating $t$ from
$rst\sqrt G=1$ gives $1/(rs\sqrt G)$, and the radial factor is
$r^2s^2t^2=1/G$. The ordered positive bases with $c>0$ use two choices
of signs, with the two possible signs of the last pair of cosines
equally weighted. Divide by two, by $\zeta(2)\zeta(3)$ and by the
log-ratio Jacobian three. Since $\zeta(2)=\pi^2/6$, this recovers
$8/(\zeta(3)RSG^2)$ without disintegrating the completion torus.
