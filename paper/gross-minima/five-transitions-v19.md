# Five losses of smoothness for the successive minima of a random three-lattice

Research draft · 28 December 2026

Choose a covolume-one lattice in Euclidean three-space with Haar probability.
Write $x=b^3$ and $F_j(x)=\Pr(\lambda_j\le b)$, where the minima are
**lengths**. A short line is an unoriented line containing a nonzero lattice
vector of length at most $b$. Its two primitive generators count only once.

**Theorem.** On $0<x<2$ all three distribution functions are real analytic
away from the same five points. The first three are $C^3$ but not $C^4$
points, and the last two are $C^4$ but not $C^5$ points. At $x_S$ the germ
of the vector of distribution functions is the sum of an analytic germ and

$$
 v_S\,\frac{c_S}{\zeta(3)}\, t_+^{\gamma_S} A_S(t),\qquad
 t=\log(x/x_S),\qquad A_S(0)=1,
$$

where $A_S$ is real analytic near zero and $t_+=\max(t,0)$.

|$S$|$x_S$|$\gamma_S$|$c_S$|$v_S$|
|---|---:|---:|---:|---|
|$B$|$1$|$7/2$|$64\sqrt2\pi/105$|$(1,-2,1)$|
|$T$|$2/\sqrt3$|$4$|$\sqrt3\pi$|$(-1,3,-2)$|
|$Q$|$3\sqrt3/4$|$4$|$4\pi/(3\sqrt3)$|$(-1,3,-3)$|
|$D$|$4/3$|$9/2$|$256\sqrt2/35$|$(1,-4,4)$|
|$K$|$\sqrt2$|$5$|$64/15$|$(-1,5,-6)$|

This is a written proof. See the [verification guide](shape-guide-v19.md)
for its formalized components. The theorem concerns the open range above.
It makes no assertion about additional singularities for $x\ge2$.

## 1. Why an exact count is finite

At full rank every independent triple of short vectors has nonzero integer
determinant of absolute value at most $x<2$, so it is a basis. In any such
basis, replacing one column bounds the absolute value of each coordinate
of any short vector by one. In particular all nonzero short vectors are
primitive at full rank. Take the sign with first nonzero coordinate positive.
Besides the axes there are ten possible directions.

Write $B=\{e_1,e_2,e_3\}$ and $u=e_1-e_2,\ v=e_1-e_3,\ w=e_2-e_3$.
Consider the five models $B,\ T=B+u,\ Q=B+(e_1+e_2+e_3),\
D=B+u+v,\ K=D+w$, where addition here adjoins a line.
Of the 1,024 subsets containing the axes, 51 pass the determinant test.
They split into these five orbits under integral basis changes. The following
table gives the number of labelled sets, the order $a_S$ of the stabilizer
in $\mathrm{SL}_3(\mathbb Z)$, and the numbers of spanning subsets of each type.

|Set|Labels|$a_S$|$B$|$T$|$Q$|$D$|$K$|Planes|Plane excess|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|$B$|1|24|1|0|0|0|0|3|3|
|$T$|6|12|3|1|0|0|0|4|5|
|$Q$|4|24|4|0|1|0|0|6|6|
|$D$|24|8|8|4|1|1|0|6|8|
|$K$|16|24|16|12|3|6|1|7|11|

Here is a reproducible finite proof. Start with the axes and for each
of the ten choices keep both extensions unless some triple has absolute
determinant greater than one. A rejected triple persists under extension.
For each surviving list, try every signed ordered triple of determinant one
as images of the axes of a model and compare the two entire sets up to
sign. A change of basis of determinant minus one acts in the same way as its
negative. For subsets with four lines, the presence of a dependent triple
distinguishes $T$ from $Q$. The [Lean enumeration](../../lean/GrossCrossings/Directional/FiveLines.lean),
[incidence calculation](../../lean/GrossCrossings/Directional/FiveIncidence.lean)
and [integer transformations](../../lean/GrossCrossings/Directional/FiveFrames.lean)
implement these tests. The [Python check](check_shapes_v19.py) instead takes
coordinates in each possible basis of a model.

## 2. Inclusion with proper planes

Let $m_S(x)$ denote the expected number of **subsets** of short lines
integrally equivalent to $S$. A larger set may contribute more than one.
Let $N$ count all short lines. In each plane $P$ spanned by two short
lines let $N_P$ count the short lines in that plane. The plane excess is
$\sum_P(N_P-1)$. In rank at most two, the event indicators are exactly
$(N-\sum_P(N_P-1),\#\{P\},0)$. In rank three they are $(1,1,1)$.
Subtract the first vector from the second in the five rows above.
Triangular inversion gives precisely the five columns $v_S$ in the theorem.
Taking expectations yields

$$
 (F_1,F_2,F_3)=
 \zeta(3)^{-1}(2\pi x/3-11x^2/12,\ x^2/2,\ 0)+\sum_S v_S m_S(x).
 \tag{1}
$$

For clarity, the mean of $N$ is the primitive vector mean with signs
divided out. For the other two terms use the saturated ordered-pair mean
[Strömbergsson–Södergren, Theorem 2.5, (2.7)](https://arxiv.org/pdf/2211.05454#page=7)
with $k=2,n=3$. Its intensity is $1/(\zeta(2)\zeta(3))$. The
[Lean proof](../../lean/GrossCrossings/Directional/HaarPairMean.lean)
derives this instance by unfolding. Ties between independent vectors
and equalities at shear boundaries are null by countably many nontrivial
polynomial equations in a basis chart.

For the plane count take a Gauss reduced pair of lengths $r\le s\le b$
with absolute inner product at most $r^2/2$. It gives each plane four
times off ties, by the two independent signs. The first-vector measure
is $4\pi r^2dr$ and the second shell has area $2\pi rs$. Thus the
volume before division by four and multiplication by the intensity is
$4\pi^2\int_0^b r^3(b^2-r^2)\,dr=\pi^2 b^6/3$.

For the excess mark a line of length $r$ other than the shortest in
its plane. A companion completing the plane lattice is unique up to sign
and the marked vector, and reducing its parallel coordinate to $[-r/2,r/2)$
removes the latter ambiguity. The reduced companion is shorter than $r$.
Indeed, if a shorter independent vector lies in layer at least two,
the first layer has perpendicular length at most $r/2$, which suffices.
For a first-layer vector ordinary reduction suffices. Conversely a shorter
companion certifies a nonshortest marked line. The companion volume is
$\int_{-r/2}^{r/2}\pi(r^2-z^2)\,dz=11\pi r^3/12$. Integrate against
$4\pi r^2dr$ up to $b$ and divide by $4\zeta(2)\zeta(3)$ to obtain
$11x^2/(12\zeta(3))$.

## 3. The Gram integral and its unique first contact

For each model with representatives $v_i$, put
$\mathcal D_S=\{G=G^{\mathsf t}>0:v_i^{\mathsf t}Gv_i\le1\}$.
Lebesgue measure $dG$ uses the six independent entries.
With a delta denoting coarea at the indicated regular level,

$$
 m_S(x)=\frac{2\pi^2 x^2}{a_S\zeta(2)\zeta(3)}
 \int_{\mathcal D_S}\delta(\det G-x^{-2})\,dG .                 \tag{2}
$$

Indeed, unfold all positively oriented bases and divide by $a_S$.
The [cone normalization](haar-slice-v18.md) gives the determinant-one
slice of ordinary matrix volume divided by $\zeta(2)\zeta(3)$.
For a positive determinant matrix $Y$, the projection $G=Y^{\mathsf t}Y$
has density $\pi^2(\det G)^{-1/2}$. To see the constant, use the
upper triangular Gram–Schmidt factor with positive diagonal $r,s,t$.
The first two directions contribute $4\pi\cdot2\pi$ and the last
orientation is fixed. The volume factor is $r^2s$ and the Cholesky
Jacobian is $8r^3s^2t$. Now the actual basis is $bY$, producing $b^9$,
and replacing $\delta(b^3\sqrt{\det G}-1)$ costs $2/b^6$ on the slice.
This yields (2). Equivalently one can take a thin interval in the positive
determinant variable and divide by its length. The restrictions are
compact locally over positive levels and the boundary equalities have
slice measure zero, so the identity holds at each level.

List the axes first and then the extra columns in the order given in
Section 1. The following weights have sum three.

|Model|Weights|
|---|---|
|$B$|$1,1,1$|
|$T$|$2/3,2/3,1,2/3$|
|$Q$|$3/4,3/4,3/4,3/4$|
|$D$|$1/3,2/3,2/3,2/3,2/3$|
|$K$|$1/2,1/2,1/2,1/2,1/2,1/2$|

Put $M=\sum_i w_i v_i v_i^{\mathsf t}$ and $G_0=M^{-1}$. Direct inversion
gives $v_i^{\mathsf t}G_0v_i=1$ and $\det M=x_S^2$.
Since $\operatorname{tr}(MG)\le3$, AM–GM on $M^{1/2}GM^{1/2}$
gives $\det G\le1/\det M$ with equality exactly at $G_0$.
[FiveContact](../../lean/GrossCrossings/Directional/FiveContact.lean)
checks the upper bound and an attaining positive definite matrix.
In particular $m_S$ vanishes below $x_S$.

## 4. Regular and singular levels

Set $G=G_0^{1/2}(I+A)G_0^{1/2}$, $a_i=G_0^{1/2}v_i$, $P_i=a_i a_i^{\mathsf t}$.
The allowed directions satisfy $\langle A,P_i\rangle\le0$ in Frobenius
coordinates. The Gram matrix $C_{ij}=(v_i^{\mathsf t}G_0v_j)^2$ of
the $P_i$ is nonsingular in each case, as checked by rational elimination
in the finite replay. Put $r=|S|$. In particular $I=\sum_iw_iP_i$.

The equation for the section is $f(A)=-\log\det(I+A)=2t$.
For any unit direction $U$ in the closed cone, $\operatorname{tr}U\le0$
and $U$ has a negative eigenvalue. On the positive ray $hU$ up to the
positive-definiteness boundary, $f$ has nonnegative initial derivative,
strictly positive second derivative $\sum_j\lambda_j(U)^2/(1+h\lambda_j(U))^2$
and tends to infinity. At any fixed $t>0$ the radial solution is unique
and has positive derivative. Ordinary polar coordinates give an integral of
$h^5/\partial_h f$ over a fixed compact set of directions. At every point
of this set the analytic implicit function theorem gives a neighborhood
with a bounded holomorphic extension in the level parameter. Shrink each
neighborhood before taking a finite cover. On the resulting common disk the
extensions agree for each real direction by uniqueness, and are uniformly
bounded. Integration therefore gives a real analytic function of $t>0$.
No additional breakpoints arise from lower-dimensional faces.

Near zero write $A=X+Y$ in the span of the $P_i$ and its orthogonal
complement. Use $z_i=-\langle X,P_i\rangle\ge0$ and put
$q=\sum_i w_i z_i+\|Y\|^2/2$. Thus $f=q+O(q^{3/2})$ uniformly.
The change of variables $X=\rho^2 U,\ Y=\rho V$ with $q(U,V)=1$
has Jacobian $\rho^{6+r-1}$ times a finite angular measure. Indeed,
the unit sublevel set is bounded, and dilation by $\rho$ sends any
angular sector of it to its radius-$\rho$ truncation with volume
multiplied by $\rho^{2r+6-r}$. Disintegrating these powers gives the
stated measure, including the case $r=6$. All nearby positive levels
are in this chart by uniqueness of the maximum and compactness of
the closure with the axis bounds.

Uniformly on the compact angular section,
$f(\rho^2 U+\rho V)=\rho^2(1+O(\rho))$ with an analytic quotient.
Invert $\rho\sqrt{f/\rho^2}$ near zero using its derivative one. The
density in $2t$ is $(2t)^{(6+r)/2-1}$ times an analytic function of
$\sqrt{2t}$. The angular measure is invariant under $V\mapsto -V$.
Replacing $\rho$ by $-\rho$ has precisely that effect, so the analytic
factor after extracting the power is even after integration. This
proves analyticity of the remaining factor in $t$ itself.

The leading coefficient is computed with $q$ in place of $f$.
The congruence and independent-entry measure contribute
$(\det G_0)^2 2^{-3/2}$, and conversion to logarithmic levels contributes
$1/\det G$. At contact these factors and the prefactor in (2) give
$3\sqrt2/(a_S\zeta(3))$. The map to the $z_i$ contributes
$1/\sqrt{\det C}$. Finally the Laplace integral of $e^{-s q}$ in
$(z,Y)$ is $s^{-r}(\prod w_i)^{-1}(2\pi/s)^{(6-r)/2}$, for $s>0$.
Thus, writing $\gamma=(6+r)/2-1$,

$$
 c_S=\frac{2^\gamma 3\sqrt2}{a_S}
 \frac{(2\pi)^{(6-r)/2}}{\sqrt{\det C}\,(\prod_i w_i)\,\Gamma(\gamma+1)}.
$$

Substitution gives the constants in the opening table. The five thresholds
are distinct and every component of every $v_S$ is nonzero. Equation (1)
now gives the asserted differentiability and excludes any other loss
of analyticity in the stated range. At an integer exponent the first
nonmatching derivative has a jump. At a half-integer exponent that
derivative is unbounded from the right.

## 5. A second calculation of the quartic term

In the [second window](window-geometry-v17.md) $2/\sqrt3<x<3\sqrt3/4$,
the probability $H$ of full rank with an extra line is exactly $m_T$.
Above that window $m_T$ continues to count marked subsets. The three
squared lengths of the two generators and their difference are $u,v,w$.
Put $A^2=uv-(u+v-w)^2/4$. Then

$$
 m_T=\frac{\pi^3}{12\zeta(2)\zeta(3)}
 \int_{[0,b^2]^3,\ A^2>0}\frac{(b^2-A^{-2})_+}{A}\,du\,dv\,dw .
 \tag{3}
$$

Indeed the two columns have radial and angular volume $\pi^2\,du\,dv\,dw$.
The last column at determinant one has height $1/A$ and planar integral
$\pi(b^2-A^{-2})_+/A$. There are twelve choices of positively completed
frames for the marked subset. Equivalently this follows by slicing (2)
in the last column.

For $\epsilon=e^t-1$ write $u,v,w=b^2(1-3\epsilon y_i)$ coordinatewise,
$s=\sum y_i,\ q_2=\sum y_i^2$, and
$R=4A^2/(3b^4)=1-2\epsilon s+3\epsilon^2(s^2-2q_2)$.
The positive support lies in a bounded simplex uniformly for small $\epsilon$:
the original maximum on the unit cube is unique at $(1,1,1)$, and its
three inward derivatives are strictly negative. Factoring the resulting
integral gives

$$
 \zeta(3)m_T=12\sqrt3\pi\epsilon^3
  \int_{R>0}\frac{((1+\epsilon)^2R-1)_+}{R^{3/2}}\,dy ,
$$

where $0\le y_i\le1/(3\epsilon)$. On $s\le1$ use
$2\epsilon(1-s)+\epsilon^2(1+2s-3s^2-6q_2)$.
The true boundary differs from $s=1$ by $O(\epsilon)$ and the integrand
there is $O(\epsilon^2)$, so this substitution costs $O(\epsilon^3)$ in
the integral. Simplex integration gives $\epsilon/12-11\epsilon^2/60+
O(\epsilon^3)$. Consequently

$$
 m_T=\frac{\sqrt3\pi}{\zeta(3)}t^4(1-t/5+O(t^2)).
$$

[TriangleOnset](../../lean/GrossCrossings/Directional/TriangleOnset.lean)
proves the leading limit for the integral. The geometric identification
and the next coefficient are separate written arguments.

## 6. Literature and scope

[Forrester, Section 4.4](https://arxiv.org/pdf/1604.07462#page=19)
studies the three lengths and angles numerically.
[Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18)
treats small-radius estimates for lower ranks.
[Forrester and Zhang, Section 2.1](https://arxiv.org/pdf/1805.05529#page=5)
describe the beta products relevant to the first onset.
[Melo and Viviani, Lemma 4.0.5](https://arxiv.org/pdf/1106.3291#page=13)
give context for the independent rank-one generators in unimodular systems.
The [previous joint law](window-full-v17.md) provides a different integral
representation. Here the objective is to identify every nonanalytic point
of the three marginals in a specified range. We do not claim priority.

[Pham, Theorems A and B](https://arxiv.org/pdf/2611.18167#page=4)
transfer fixed continuity sets to geometric supersingular samples.
They do not by themselves transfer derivatives at moving thresholds.
The calculations above concern the limiting distribution.
OpenAI Codex assisted with the derivation, implementation and checks.
