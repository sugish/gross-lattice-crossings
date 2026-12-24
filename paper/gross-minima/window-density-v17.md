# The last minimum just above one

Let $\lambda_n$ be the least radius of a closed Euclidean ball about
zero containing $n$ independent vectors of a random covolume-one
lattice in $\mathbb R^n$. Use Haar probability and fix $n\ge2$.
The [geometric count](window-geometry-v17.md) turns the problem into
a determinant density on the whole first window. This gives an exact
formula, a bound with explicit constants and a second term.

## Statement

Write $s=\log(b^n)$, and put

$$
 \alpha=\frac{(n-1)(n+4)}4,\qquad
 Z_n=\prod_{j=2}^n\zeta(j),\qquad
 C_n=\frac{2^\alpha\pi^{n^2/2}}
 {2^{n-1}n!\,Z_n\,\Gamma(\alpha+1)\prod_{j=1}^n\Gamma(j/2)}.
$$

Let $W=(W_1,\ldots,W_n)$ have the Dirichlet distribution with
parameters $\beta_i=(i+1)/2$ for $1\le i\le n$, and set
$H(z)=(e^z-1)/z$ for $z\ne0$, $H(0)=1$.

**Theorem.** For $b>0$ with $1<b^n\le 2/\sqrt3$,

$$
 F_n(b):=\Pr(\lambda_n\le b)
 = C_n s^\alpha\,\mathbb E\prod_{i=1}^n H(2sW_i)^{(i-1)/2}.                 \tag{1}
$$

In particular,

$$
 C_ns^\alpha \ \le F_n(b)\le\ C_ns^\alpha e^{(n-1)s},                    \tag{2}
$$

and as $b\downarrow1$,

$$
 F_n(b)=C_n s^\alpha\left(1+
 \frac{(n-1)(2n+5)}{6(n+3)}s+O_n(s^2)\right)
 \sim C_n(b^n-1)^\alpha.                                                  \tag{3}
$$

The probability is zero for $b\le1$. Equations (1) and (2) include
the right endpoint. Beyond it the right side of (1) still counts
bases with a multiplicity factor.

In dimension two $C_2=4\sqrt2/\pi$. In dimension three
$C_3=64\sqrt2\pi/(105\zeta(3))$ and $\alpha=7/2$.
Thus twice the latter constant multiplies $(b^3-1)^{7/2}$
in the leading correction to $b^6/(2\zeta(3))$ for the
second minimum in dimension three.

## From bases to a slice of Lebesgue measure

Let $\kappa_n=\pi^{n/2}/\Gamma(n/2+1)$ and denote by $B_b$ the set
of real square matrices with each column of length at most $b$.
Use Haar measure $d\nu(X)=\delta(1-\det X)\,dX$ on
$\mathrm{SL}_n(\mathbb R)$. Concretely this is hypersurface area
divided by $\|\nabla\det X\|$ on $\det X=1$. Left and right
multiplication by a determinant-one matrix preserve both Lebesgue
measure and the determinant. The fundamental volume for
$\mathrm{SL}_n(\mathbb Z)$ in this normalization is $Z_n$.
See [Forrester, (1.2) and §2.2](https://arxiv.org/pdf/1604.07462#page=5).

The normalization can also be recovered from the
[primitive-frame mean, Theorem 2.5 (2.7)](https://arxiv.org/pdf/2211.05454#page=7).
Fix the first $n-1$ columns $V$, with $(n-1)$-volume $A>0$.
In the last column the hyperplane slice of $\det=1$ has measure
$d\mathrm{area}/A$. The translates by $V\mathbb Z^{n-1}$ have
fundamental area $A$. Thus the space of completions modulo this
stabilizer has mass one for every such $V$. Unfolding a nonzero
compactly supported test of $V$ away from rank defect gives the
reciprocal of the fundamental volume as the primitive-frame intensity
$1/Z_n$.

Unfolding the sum over positively oriented ordered lattice bases
in $B_b$ gives mean $\nu(B_b)/Z_n$. In the stated interval any
independent short $n$-tuple has absolute determinant one, by
integrality and Hadamard's inequality. By the geometric count,
whenever one such basis exists the only short directions are its $n$
lines. Since the basis vectors are primitive, every short basis
therefore arises by permutation and sign changes. Exactly
$2^{n-1}n!$ choices have positive determinant. Consequently

$$
 F_n(b)=\frac{\nu(B_b)}{2^{n-1}n!\,Z_n}.                                 \tag{4}
$$

The same reasoning gives no full rank for $b<1$. For each fixed $b$
almost surely no nonzero lattice vector has length exactly $b$, by
Siegel's formula on the sphere. Thus $F_n$ has no atoms, including
at $1$ and at the right endpoint.

## Evaluating the determinant density

Take $X$ with independent uniform columns in the unit ball and set
$T=-\log((\det X)^2)$. Let $g$ be its density. The sign of
$\det X$ is an independent fair sign by reflection of one column.
For $0<y<1$ the positive side of the **signed** determinant density
is therefore $g(-2\log y)/y$. The factor two from differentiation
cancels the half for the sign. Scaling to $bX$ and undoing the
probability normalization gives

$$
 \nu(B_b)=\kappa_n^n b^{n^2} g(2s).                                        \tag{5}
$$

For precision, the coarea disintegration initially gives the
density at almost every determinant $y>0$. At each positive $y$
the coarea integral over $B_b$ equals
$y^{n-1}\nu(B_{b/y^{1/n}})$ by scaling. This expression is continuous
in $y$. Indeed on any compact interval of radii the sets lie in a
common compact set and each fixed column length level has Haar
measure zero. A tangent variation multiplying that column and
another by $e^t$ and $e^{-t}$ proves the zero-measure claim.
The formula below gives a continuous density in the interior, so (5)
holds at the required determinant exactly.

The squared successive orthogonal projection lengths of the columns
are independent beta variables of parameters
$a_i=(n-i+1)/2,\ \beta_i=(i+1)/2$. Indeed, conditional on the
preceding span, projection to its orthogonal complement of dimension
$n-i+1$ has squared radial density proportional to
$u^{a_i-1}(1-u)^{(i-1)/2}$ by integrating out the remaining $i-1$
coordinates. This conditional law is constant. Gram–Schmidt gives
the square determinant as the product of these variables. This
classical identity also follows by transposition from
[Forrester and Zhang, (2.1), (2.6)](https://arxiv.org/pdf/1805.05529#page=5)
with all their $\nu_i=2$.

The negative logarithm of factor $i$ has density on $t>0$

$$
 \frac{e^{-a_i t}(1-e^{-t})^{\beta_i-1}}{\mathrm B(a_i,\beta_i)}
 =\frac{e^{-nt/2}t^{\beta_i-1}H(t)^{\beta_i-1}}
 {\mathrm B(a_i,\beta_i)}.
$$

Here $a_i+\beta_i-1=n/2$ for every $i$. In the convolution for
the density at $t$, substitute $t_i=t w_i$ with $\sum_i w_i=1$.
The Jacobian of the first $n-1$ coordinates is $t^{n-1}$, and
$\sum_i\beta_i=\alpha+1$. The Dirichlet integral gives

$$
 g(t)=\frac{e^{-nt/2}t^\alpha \Gamma(1+n/2)^n}
 {\Gamma(\alpha+1)\prod_{j=1}^n\Gamma(j/2)}
 \mathbb E\prod_{i=1}^n H(tW_i)^{(i-1)/2}.
$$

All factors inside the expectation are continuous and bounded
on compact $t$-intervals times the closed simplex. Substitution
of $t=2s$ into (5) cancels $b^{n^2}$ against $e^{-ns}$ and
$\kappa_n^n$ cancels the numerator gamma factors up to
$\pi^{n^2/2}$. Equation (4) now gives (1).

## Uniform bounds and the second coefficient

For $z\ge0$ the integral $H(z)=\int_0^1e^{uz}\,du$ lies between
one and $e^z$. The product in (1) is bounded above by
$\exp(s\sum_i (i-1)W_i)\le e^{(n-1)s}$. This proves (2).
Uniformly for all simplex points the same product equals

$$
 1+s\sum_i\frac{i-1}{2}W_i+O_n(s^2)
$$

by the Taylor expansion at zero. Since
$\mathbb E W_i=\beta_i/(\alpha+1)$, the first correction is
$\sum_{i=1}^n(i^2-1)/(4(\alpha+1))=(n-1)(2n+5)/(6(n+3))$.
In the excess volume $z=b^n-1$ one has
$(\log(1+z)/z)^\alpha=1-\alpha z/2+O_n(z^2)$. Hence

$$
 \frac{F_n(b)}{C_n z^\alpha}
 =1-\frac{(n-1)(3n^2+13n+16)}{24(n+3)}\,z+O_n(z^2).
$$

For $n=3$ the coefficient is $-41/36$. A
[spherical calculation](window-angle-check-v17.md) recovers it without
assuming the independent beta factorization.

Here is an explicit error bound. For $0\le z\le1$,

$$
 e^{z/2}\le H(z)\le e^{z/2+z^2/4}.
$$

The lower bound follows from $\sinh(z/2)\ge z/2$. For the upper
bound, bound the exponential series beyond degree two by
$z^3/(6(1-z/4))\le z^3/4$. With $A=\sum_i(i-1)W_i/2$,
the product in (1) lies between $e^{sA}$ and $e^{s(1+s)A}$
for $0\le2s\le1$. If also $ns\le1$, then $0\le s(1+s)A\le ns$
and $e^x\le1+x+x^2$ on $[0,1]$ yields

$$
 0\le\frac{F_n(b)}{C_ns^\alpha}-1-\frac{(n-1)(2n+5)}{6(n+3)}s
 \le (n^2+n/2)s^2
$$

inside the open window under these size conditions.

## Lean verification

For the determinant identity, start with
[WindowBetaProduct.determinant](../../lean/GrossCrossings/Directional/WindowBetaProduct.lean).
For independent uniform columns in the open unit ball the squared
determinant has the law of a product of independent beta variables.
The theorem uses ordinary Euclidean volume normalized on the ball.
The proof cuts the ball in
[orthogonal coordinates](../../lean/GrossCrossings/Directional/WindowOrthogonal.lean),
integrates the [fibres](../../lean/GrossCrossings/Directional/WindowDensitySlice.lean)
and makes the [radial substitution](../../lean/GrossCrossings/Directional/WindowRadialBeta.lean).
[WindowProjection](../../lean/GrossCrossings/Directional/WindowProjection.lean)
identifies the probability law by testing the constant function first.
[WindowGeneric](../../lean/GrossCrossings/Directional/WindowGeneric.lean)
proves almost sure linear independence.
[WindowFubini](../../lean/GrossCrossings/Directional/WindowFubini.lean)
refreshes one column at a time, so the distribution given the previous
span yields the joint product distribution. The determinant calculation
uses [WindowQR](../../lean/GrossCrossings/Directional/WindowQR.lean).

For the convolution limit see
[WindowDensity.flat_limit](../../lean/GrossCrossings/Directional/WindowDensityDirichlet.lean).
The index in Lean is $i-1$. The theorem proves the limit of the
normalized integral with a specific recursively defined measure for
every positive dimension. It uses no simplex normalization hypothesis.

To relate the recursive measure to coordinates, start with unit mass at
$(1)$ and at dimension $k$ append a last coordinate $u\in(0,1)$,
mapping $w$ to $((1-u)w,u)$. Multiply the previous measure times $du$ by

$$
 \frac{(1-u)^{k-1}}{\mathrm B(\beta_{k+1},\sum_{i=1}^k\beta_i)}.
$$

The numerator is the Jacobian in $k-1$ free old coordinates and $u$.
One may omit any single coordinate of the output simplex, since the
transition between two such charts has absolute determinant one.
The inverse beta factors telescope to
$\Gamma(\alpha+1)/\prod_i\Gamma(\beta_i)$. Thus the resulting
measure $\sigma$ is coordinate volume $dw_1\cdots dw_{n-1}$
times this constant. In Lean, weighting the recursion by
$\prod_i w_i^{\beta_i-1}$ gives the old weighted measure times
a normalized beta density before mapping. The one-dimensional beta
integral proves preservation of total mass, including the base case.

* [WindowDensitySimplex](../../lean/GrossCrossings/Directional/WindowDensitySimplex.lean)
  starts with the scaled convolution, including $t^{n-1}$, and proves
  the factorization into the weighted expectation. The proof permits
  zero simplex coordinates.
* [WindowDensityConstant](../../lean/GrossCrossings/Directional/WindowDensityConstant.lean)
  checks the sum of the beta parameters, the volume cancellation in
  (5), the general expression for the coefficient and its simplification
  for $n=3$.
* [WindowDensity](../../lean/GrossCrossings/Directional/WindowDensity.lean)
  proves (2) for the expression in (1) with any nonnegative leading
  constant, and its limit divided by $(b^n-1)^\alpha$.
* [WindowDensityTaylor](../../lean/GrossCrossings/Directional/WindowDensityTaylor.lean)
  bounds the remainder uniformly on the simplex and integrates the
  linear correction with the prescribed coordinate means.
* [WindowDensityMoment](../../lean/GrossCrossings/Directional/WindowDensityMoment.lean)
  obtains those coordinate means from the recursion. At step $k$ the
  new coordinate has mean $\beta_{k+1}/\sum_{i\le k+1}\beta_i$.
  Each old mean is multiplied by the complementary factor.
  The theorem `flat_taylor` gives the linear term and the explicit
  quadratic error bound for the normalized expectation without
  assuming the means.

[WindowEdge](../../lean/GrossCrossings/Directional/WindowEdge.lean)
uses the [exact basis count](../../lean/GrossCrossings/Directional/WindowMultiplicity.lean)
and the explicit first moment of the determinant-one slice as in (4)–(5).
Only the first moment is assumed, together with unit covolume,
measurability and the radius parametrization. It proves the probability
identity near zero, the leading limit and the scaled second-term limit
using [WindowDensityLog](../../lean/GrossCrossings/Directional/WindowDensityLog.lean).

The [Haar proof guide](haar-slice-v18.md) explains how the inputs of
this general lemma are discharged for the concrete Haar model.
[HaarLaw.mean](../../lean/GrossCrossings/Directional/HaarLaw.lean)
derives the first moment, including $Z_n$, for any fundamental domain.
[HaarLaw.closed_window](../../lean/GrossCrossings/Directional/HaarEndpoint.lean)
includes the upper endpoint. The measure in the expectation is the
recursive weighted simplex measure described above.
[HaarLaw.expansion](../../lean/GrossCrossings/Directional/HaarExpansion.lean)
gives the quadratic remainder in $z=b^n-1$ after dividing by the leading
power. The proof uses a cone measure and a two-sided comparison at
determinant one. It does not require a coarea theorem.
