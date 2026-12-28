# From matrix volume to the last successive minimum

Fix $n\ge2$. Draw a lattice of covolume one in $\mathbb R^n$ with Haar
probability. Write $\lambda_n$ for the least radius of a **closed** ball
about the origin that contains $n$ linearly independent lattice vectors.

[HaarLaw.closed_window](../../lean/GrossCrossings/Directional/HaarEndpoint.lean)
proves the [exact formula (1)](window-density-v17.md#statement) for
$b>0$ with $1<b^n\le 2/\sqrt3$, including the upper endpoint. The probability is
zero for $b\le1$. In the volume variable $z=b^n-1$, the three-dimensional
result is

$$
 \frac{\Pr(\lambda_3\le(1+z)^{1/3})}{z^{7/2}}
 = \frac{64\sqrt2\pi}{105\,\zeta(3)}
   \left(1-\frac{41}{36}z\right)+O(z^2),\qquad z\downarrow0.
$$

Start with [HaarLaw.three_exists](../../lean/GrossCrossings/Directional/HaarExpansion.lean).
It provides a fundamental domain, a probability measure and the error
estimate. The general theorem in the same file is $n$-dependent.
In Lean, `HaarLaw.F D z` takes the volume increment $z$ as its argument,
whereas $F_n(b)$ in the paper takes the radius $b$.

## Where the probability comes from

For a matrix $X$ of positive determinant, write
$P(X)=(\det X)^{-1/n}X$. Define the measure $\nu_n$ of a set of
oriented frames $S$ by

$$
 \nu_n(S)=n\,\operatorname{vol}\{X:0<\det X\le1,\ P(X)\in S\}.
$$

[HaarCone](../../lean/GrossCrossings/Directional/HaarCone.lean) computes the
volume cut out by any determinant interval $(a,b]$ on this cone.
[HaarGroupCone](../../lean/GrossCrossings/Directional/HaarGroupCone.lean)
transports the measure to $\mathrm{SL}_n(\mathbb R)$ and proves left
and right invariance. The [integral orbits](../../lean/GrossCrossings/Directional/HaarOrbit.lean)
are precisely the fibers of the map from matrices to integer spans.
[HaarLaw.independent and invariant](../../lean/GrossCrossings/Directional/HaarLaw.lean)
apply to lattice observables. They show why the chosen fundamental
domain does not affect the answer.

### Why the volume is the zeta product

[HaarNormalization.mass](../../lean/GrossCrossings/Directional/HaarNormalization.lean)
proves $\nu_n(D)=Z_n=\prod_{j=2}^n\zeta(j)$ for every fundamental domain
$D$ of the right integer action. The proof starts with [mass one in
dimension one](../../lean/GrossCrossings/Directional/HaarOne.lean).

1. In dimension $n+1$, fix the first column $x$ with $a=x_0\ne0$.
   Parameterize the other columns by $u_jx+(0,S_a B_j)$, with
   $S_a=|a|^{-1/n}\operatorname{diag}(\operatorname{sgn}a,1,\ldots,1)$.
   The [column Jacobian](../../lean/GrossCrossings/Directional/HaarJacobian.lean)
   is $a\det S_a=1$ on both sides of zero. The whole determinant is
   $t=\det B$.
2. On the positive cone, normalization sends these coordinates to
   $(t^{-1/(n+1)}x,u,P(B))$. Integrating the first column contributes
   $t$. The [layer integral](../../lean/GrossCrossings/Directional/HaarLayer.lean)
   absorbs this factor and $n+1$, giving the
   [product measure](../../lean/GrossCrossings/Directional/HaarDisintegration.lean)
   $dx\,du\,d\nu_n(B)$ on the determinant-one section.
3. For the [first-column stabilizer](../../lean/GrossCrossings/Directional/HaarChartDomain.lean),
   reduce the transverse frame to a fundamental domain, then reduce
   the row modulo $\mathbb Z^n$. The cube has volume one.
   [Unfolding](../../lean/GrossCrossings/Directional/HaarColumn.lean)
   counts signed primitive vectors. Summing their
   [positive multiples](../../lean/GrossCrossings/Directional/HaarRadialSum.lean)
   supplies $\zeta(n+1)$.
4. Let $N_m$ count nonzero lattice points in the radius-$m$ ball in
   dimension $d=n+1$. The [pointwise limit](../../lean/GrossCrossings/Directional/HaarBallCount.lean)
   of $N_m/m^d$ is the unit-ball volume. Fatou's lemma first gives finite
   total mass. Within each residue class modulo $m$, subtracting one
   representative and dividing by $m$ gives an injection into the
   radius-two ball. Thus [the bound](../../lean/GrossCrossings/Directional/HaarBallBound.lean)
   $N_m/m^d\le N_2+1$ allows [dominated convergence](../../lean/GrossCrossings/Directional/HaarMeanLimit.lean).
   This proves equality without assuming finite covolume at the start.

## Why the density can be evaluated at one

Let $g_n$ be the density of $-\log((\det X)^2)$ when the columns of $X$
are independent and uniform in the unit ball.
[HaarDensity.law](../../lean/GrossCrossings/Directional/HaarDensity.lean)
identifies that law with the explicit simplex integral on the positive
axis. The [weighted simplex measure](../../lean/GrossCrossings/Directional/WindowDensityDirichlet.lean)
is given recursively. [HaarSimplex.radial_mul](../../lean/GrossCrossings/Directional/HaarSimplex.lean)
checks the Jacobian and the normalization used by that recursion.

A density specified almost everywhere would not by itself determine the
mass of a prescribed section. For $b>1$, let $B_b$ bound every column
length by $b$. On the right of determinant one, normalization shortens
the columns. On the left it lengthens them. These
[two inclusions](../../lean/GrossCrossings/Directional/HaarCompare.lean)
put the signed volume from $1$ to $y$ below
$(y^n-1)\nu_n(B_b)/n$, with equality at $1$.
[Their derivatives agree there](../../lean/GrossCrossings/Directional/HaarTouch.lean).
The sign probability $1/2$ cancels the factor $2$ from the logarithm.

The [normalized mean](../../lean/GrossCrossings/Directional/HaarLaw.lean)
for the number $N_b^+$ of ordered determinant-one bases is therefore

$$
 \mathbb E N_b^+
 = \frac{\kappa_n^n b^{n^2}}{Z_n}\,g_n(2\log(b^n)),\qquad b>1.
$$

For $b^n<2/\sqrt3$, the multiplicity on the full-rank event is
$2^{n-1}n!$. At equality the count can fail for individual lattices.
For [each fixed radius](../../lean/GrossCrossings/Directional/HaarNoShell.lean)
the sphere contains no lattice vector almost surely. One can then
[shrink the ball](../../lean/GrossCrossings/Directional/HaarClosedCard.lean)
without changing its lattice points. This proves the endpoint probability
without imposing the multiplicity on exceptional lattices.

## Verification and scope

From `lean/` run

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [audit](../../lean/Audit.lean) checks transitive axiom dependencies.
For a separate finite check, run `python -B -O paper/gross-minima/check_window_v17.py`
from the repository root. The finite checks illustrate the constants.

The result concerns the last successive minimum of real Haar lattices.
The ordered primitive-plane mean for the **second** minimum and the
[arithmetic transfer](window-transfer-v17.md) to Gross lattice samples
are separate questions. This proof makes no equidistribution claim for
those samples.
