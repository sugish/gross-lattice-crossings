# Which signs must cancel at the first cubic return?

**The prime exponent is open.** For $h_p=\min 3\log\lambda_3$ over
the normalized Gross lattices at $p$ (successive lengths), the
[unconditional density-one bounds](shape-guide-v19.md) remain
$$
 p^{-2/7-\varepsilon}<h_p\le p^{-4/21+\varepsilon}.
$$
The new results identify two distinct losses when different
determinants interact. At the currently accessible exponent, the
two separate sums of squares in a Cauchy–Schwarz argument are already
large on the **actual** family. Closer to the predicted exponent,
even summing every vector and every block at a given determinant before
taking positive parts leaves a large contribution. Both results are
compatible with cancellation in the signed sum.

**A threshold inside the critical scale.** At $\beta=6/7$ two
calculations pick out the same gap size $X=R^{8/7}$. Above it the
[number of actual partners concentrates](partner-threshold-v21.md)
in a weighted mean, while the [cumulative sum of positive contributions](absolute-v21.md)
already exceeds the target by a power. What remains is to control
which signs occur among those partners.

For each fixed positive interval scaled by $X\asymp R^{1+\eta}$,
the source-energy probability of finding at least one partner
[tends to zero below $\eta=1/7$ and to one above it](partner-threshold-v21.md#probability-of-finding-at-least-one-partner).
At equality, the [mean relative discrepancy stays away from zero](critical-width-v21.md)
for every such interval. The critical distribution of the integer
count remains open. The [limiting distribution of the normalized
comparison mean](law-v22.md) is now known.

## 1. What to estimate

Use the [local box](diagonal-v20.md#1-parameters-and-coefficients) and
write $R=(2\inf I)^{1/3}$, $h=(\inf I)^{-\alpha}\asymp R^{-\beta}$,
$\beta=3\alpha$, $H=Rh$, $U=R\sqrt h$, $B=U^2$, $T=H^2U$, $N=RB$.
The known upper exponent $4/21$ corresponds to $\beta=4/7$.
The prediction $2/7$ corresponds to $\beta=6/7$.

For two distinct leading minors $D=kd$, $E=\ell e$ retain reduced
fractions $j/d,j'/e$ with $d,e>Q=BH^\tau$. Let $\mathcal C_I(Y)$
denote [the signed sum (8)](diagonal-v20.md#6-what-remains) with
$0<\|j/d-j'/e\|\le Y/R^3$. The full triangle has $Y=1/(8h)$.
All costs below are divided by $(Th)^2$. A power saving means
$O(R^{-\delta})$ for some $\delta>0$ with parameters fixed.

The missing step is the one-sided **aggregate** upper bound (9) at
exponents approaching $6/7$ from below. The [row criterion](joint-moment-v21.md)
gives an equivalent test for this second-moment estimate. It sums the
partners of a block, including their dual norms, before taking a
positive part. Equation (16) there evaluates the spatial correction.
This criterion is not asserted necessary for a theorem about primes.

## 2. Averages and their limits

**What the signed estimate achieves.** The [center-phase bound](centered-partners-v21.md)
retains the center and the true source energy for coprime full
denominators. With numerator-independent partner weights bounded
by their multiplicities it saves $R^{-2/7+o(1)}$ on the positive
count scale at $\beta=6/7$, $X\asymp R/h$. A single common Fourier
shift is also allowed away from resonance. Choosing the shift
separately at each partner can erase the oscillation completely.
This saving uses a different normalization from the desired prime
estimate.

For the actual complex coefficients, [a shorter shift problem](gap-covariance-v21.md)
retains both phases and all divisors. The zero shift saves a power
after averaging. The original sufficient bound (G) on the nonzero
shifts [fails near the endpoint](obstruction-v22.md). See the
[new guide](shifts-v22.md) for the exact obstruction and the weighted alternative.

1. **Complete one inverse numerator.** The [completion proof](complete-sums-v21.md)
   sums all norms at each determinant. After squaring one side it
   sums the gap and the opposite determinant simultaneously. No
   coprimality of the reduced denominators is required. In
   $1/2<\beta\le2/3$, for $k\asymp K,\ell\asymp L$, $(d,e)\ge G_0$
   and $0<|D-E|\le\rho B$, the normalized absolute cost is at most
   $$
    R^{o(1)}\left(\frac{\rho RY}{G_0T\sqrt{KL}}+R^{-1/6}\right).
   $$
   See (C8) for the general estimate and (C9) for this simplification.
   At $\beta=4/7$ this saves a power if **any one** of
   $k\ell(d,e)^2\ge R^\varepsilon$, $|D-E|\le BR^{-\varepsilon}$
   or $Y\le R^{-\varepsilon}/(8h)$ holds. The remaining pairs can have
   small quotients, small common factors and large gaps in both variables.
2. **Test the two separate squares.** For a positive-volume box and
   nonzero nonnegative test, the [matching lower bound](completion-barrier-v21.md#6-keeping-the-actual-partner-support-on-the-larger-scales)
   applies already at $k=\ell=1$, coprime $D,E$ and unit numerators.
   For $1/2<\beta\le2/3$, [sampling all denominator grids](partner-windows-v21.md)
   gives the order $(RY/T)R^{o(1)}$ for the normalized bound on every
   scale $1\le Y\le1/h$. At full width this gives
   $R^{-2+7\beta/2+o(1)}$. This is
   $R^{o(1)}$ at $4/7$. Equation (7) also gives the arithmetic density
   when one explicitly enlarges the partner set. A large bound from
   two separate squares supplies no lower bound on their signed product.
3. **Keep both signs.** [Two-coordinate Fourier summation](folded-v21.md)
   extends to [proper divisors](proper-fold-v21.md) and
   [arbitrary common factors](common-fold-v21.md). For $1/2<\beta<6/7$,
   $Y=R^\eta$, $0\le\eta\le\beta$, the signed estimate saves a
   power when $2\eta<3-7\beta/2$. It retains the relative phase of
   the moving norm sums. The preceding absolute estimate is stronger
   on parts of this range. [Iterated differences](differences-v21.md)
   give another formulation at factorable gaps.
4. **Locate the absolute threshold.** For $2/3\le\beta\le6/7$ the
   [near-pair bound](near-v21.md) saves a power for $Y\le HR^{-\varepsilon}$.
   In the opposite direction, [the positive-part theorem](absolute-v21.md)
   gives size $(Y/H)R^{o(1)}$ for $HR^\varepsilon\le Y\le1/(8h)$,
   even using only coprime full denominators and the positive real
   contributions. At $\beta=6/7$ the full-width size is
   $R^{5/7+o(1)}$. No constant is claimed at $Y\asymp H$.
   In particular the loss at the predicted exponent is present
   **before** applying the separate-squares bound.

## 3. Inputs and independent checks

The partner count weights each eligible determinant $E$ by its
number of primitive blocks. On the source side the weight is
$D|A_D(j/D)|^2$. Both numerators must be units and $(D,E)=1$.
With $X=RY$, the [average over the denominator grids](weighted-partners-v21.md#4-all-multiplicities-and-the-critical-scale)
and the [estimate on each grid](short-partners-v21.md) give
independent approaches to the weighted mean. The latter gives
relative mean absolute error $\le R^{-5/14+o(1)}$ for a fixed
smooth positive-gap test at $\beta=6/7$, $X\asymp R/h$.
For a [sharp interval](partner-threshold-v21.md) the conclusion
is convergence for every fixed interval when $Y=R^\eta$,
$1/7<\eta\le6/7$. Integrality precludes such a statement for every
fixed interval at or below $1/7$. This result still leaves the
complex weight at the partner uncontrolled.

* [Four norms on a cyclic-index sublattice](dual-energy-v21.md) gives
  a uniform $O_\varepsilon(V^{4+\varepsilon}/k)$ energy bound for
  $k\le V^2\le R$. At a single full denominator the
  [fourth-moment constant](four-main-v21.md) includes rational
  orthogonal changes of both columns. At $\beta=6/7$ the exceptional
  set has size $O(TR^{-1/7})$ with error $O_\varepsilon(R^{-1/7+\varepsilon})$
  outside it.
* [Shared entries](joint-phase-v21.md), [short relations between norms](norm-relations-v21.md)
  and [nearby fractions](near-v21.md) give separate savings on
  restricted pairs. The [position argument](positions-v21.md) counts
  a congruence on average. At $\beta\ge1/2$ its window is wider
  than the required last-diagonal interval.
* [Literature and preprints](literature-v21.md) compares the hypotheses
  for fixed norms, Kloosterman fractions, shifted forms and moving
  determinants. The [earlier comparison](comparison-v20.md) records
  the wider background. These checks do not establish priority.

From the repository root, using Python 3.10 or later with the standard library:

~~~sh
python -I -B paper/gross-minima/check_joint_v21.py
python -I -B paper/gross-minima/check_four_main_v21.py
python -I -B paper/gross-minima/check_common_v21.py
python -I -B paper/gross-minima/check_gap_v21.py
~~~

The [direct replay](check-v21.md) compares two methods for the signed
sum at three radii and four parities. The [Gaussian check](check_four_main_v21.py)
tests 40 cases and enumerates 2,584 rational orthogonal matrices.
The [gap lift](check_common_v21.py) checks 13,502 pairs and 30,000
seeded phase reductions. The [inverse-numerator check](check_gap_v21.py)
compares 131,072 signed gaps, 261,632 complete sums, 212,226 lifted
sums and 1,845 short product windows. These finite tests do not
certify an asymptotic estimate.

## 4. Scope of the Lean proofs

From [lean/](../../lean/), run these commands separately:

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

[The audit](../../lean/Audit.lean) checks transitive dependencies of
the new modules. In particular:

* [Full gap bijection](../../lean/GrossCrossings/Directional/FoldLift.lean),
  [rectangular transform](../../lean/GrossCrossings/Directional/FoldKernelRect.lean),
  [one-sided extension](../../lean/GrossCrossings/Directional/FoldKernelComplete.lean),
  [orthogonality](../../lean/GrossCrossings/Directional/GapOrthogonal.lean)
  and [product count](../../lean/GrossCrossings/Directional/GapProduct.lean)
  implement finite steps of the two averaging arguments.
  The [separate-squares proof](completion-barrier-v21.md#7-formal-scope)
  links the finite unit completion and sampling inequalities.
* [Cell inequality](../../lean/GrossCrossings/Directional/EnergyColors.lean),
  [proper-grid subtraction](../../lean/GrossCrossings/Directional/NearProper.lean),
  [lattice point count](../../lean/GrossCrossings/Directional/EnergyPlane.lean)
  and [Hermite coordinates](../../lean/GrossCrossings/Directional/EnergyHNFExact.lean)
  address the positive-part and energy proofs. The analytic estimates,
  lattice summations and the lower-bound sieve still use paper arguments.
* The earlier prime problem now has [finite primitive and unit counts](unit-v21.md),
  [a prime cap from an outer estimate](orbit-v21.md) and
  [two endpoint transfers](endpoint-limit-v21.md). The hypotheses
  include analytic inputs such as prime progression estimates.
  The pinned Mathlib version has not been changed. The Lean files
  do not prove the complete analytic chain or the predicted prime exponent.
