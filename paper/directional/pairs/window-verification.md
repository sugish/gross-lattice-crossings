# Which parts of the two transitions have Lean proofs?

Start with [the two statistics](poisson-window-shape.md) and [the selected-prime theorem](poisson-progression-fiber.md). The results concern planes with their prescribed marks, sampled under the rules in [the arithmetic model](poisson-planes.md). A uniformly chosen pair of maximal orders has a different law.

For the unweighted count, see [the dyadic jump and its verification](dyadic-verification.md). The [uniform disk bridge](../../../lean/GrossCrossings/Directional/SignFiberDiskUniform.lean) extends the mixture argument below.

## One experiment, two measurements

Fix one sign among $m$ inputs, so the Lean sample type is `Sample Ω (m-1)`. Write $M=2^{m-1}$, $u=(\pi M)^{-1/2}$, $z=s/u$ for shortest length $s$, and $Y$ for the number of signed labels in the disk. Give the sample weight $(Y)_r$, the number of ordered tuples of distinct hits. Denote its total mass by $H$ and the mass through $z\le a$ by $B(a)$.

* Near the first center $\mu$, the event $z\le2$ has probability $B(2)/H$. At a limiting offset $d=m-\mu$ it tends to $1/(1+e^{\theta d})$.
* Near the earlier center $\nu_f$, keep **every** tuple with $z>2$. At a limiting offset $d=m-\nu_f$, the CDF of $(r-3)\log(z/2)$ at fixed $t\ge0$ tends to $(1-e^{-t})/(1+e^{\theta d})$. The denominator is $H-B(2)$. Truncating it at $z=3$ would remove the contribution from the ordinary region.

An offset limit is a subsequence condition. No assertion about the distribution of rounding phases is needed. See [the comparison with earlier results](window-comparison-v09.md).

## Product centers

For an increasing positive sequence $a_i$, define
$$
 Q=\frac{12}{\pi^2}\prod_{i=1}^m\frac{a_i+2^{r-1}}{2(a_i+1)},\qquad
 D=Q\frac r{r-3},\qquad R_r=\frac r{r-3}-K_r(2).
$$
The two centers interpolate the zeros of $\log D$ and $\log(QR_r)$ separately. For $f(x)=(1+x)\log(1+x)-x\log x$, let $f(d_*)=\log2$ and $\theta=\log2-\log(1+d_*)$. The following conclusions about products have **no equidistribution hypothesis**.

| Input | Lean result |
|---|---|
| $a_i\sim c\,i\log i$ with $c>0$ | [Scale.double_window](../../../lean/GrossCrossings/Directional/SignFiberGeneralWindow.lean) gives existence and both leading positions, with $(\mu-\nu_f)/\log r\to3/(2\theta)$. [Scale.width](../../../lean/GrossCrossings/Directional/SignFiberGeneralWidth.lean) also treats general multipliers $r^{a+o(1)}$ and $r^{b+o(1)}$ for $a>b$. |
| Additionally $\log(a_i/(ci\log i))\log\log i\to0$ | [Rate.precision](../../../lean/GrossCrossings/Directional/SignFiberGeneralRate.lean) gives $\mu-\nu_f=((3/2)\log r-\log(8\sqrt{2/\pi}))/\theta+o(1)$. This uses [bounds on the two slopes](../../../lean/GrossCrossings/Directional/SignFiberGeneralPrecision.lean). |
| $N(a_i)=i$ eventually and $N(x)=x/(c\log x)+O(x/\log^2 x)$ | [CountBound.centers](../../../lean/GrossCrossings/Directional/SignFiberGeneralCount.lean) proves the inversion, both real center limits and the additive formula. The indexing in Lean starts at zero. The counting estimate for [arithmetic progressions and Frobenius conditions](poisson-progression-fiber.md#4-the-centers-and-the-rate) comes from the literature. |

## Local estimates

1. [Signed CRT](../../../lean/GrossCrossings/Directional/SignFiberSignedCRT.lean) identifies both coordinates for arbitrary signs. [Conditional horizontal CRT](../../../lean/GrossCrossings/Directional/SignFiberHorizontalCRT.lean) fixes a possible vertical row. [ExactPattern](../../../lean/GrossCrossings/Directional/SignFiberExactPattern.lean) decomposes a statistic depending on the sample, retaining its conditional mean even when all signs are free.
2. [Block independence and arc errors](../../../lean/GrossCrossings/Directional/SignFiberSignPairs.lean) and [the row moments](../../../lean/GrossCrossings/Directional/SignFiberHorizontalLink.lean) yield the [horizontal error](../../../lean/GrossCrossings/Directional/SignFiberHorizontalExp.lean) $\eta=e^{-\delta m/128}$ for $j\ge\delta m$ free signs and $1\le r\le m$. [The doubled row](../../../lean/GrossCrossings/Directional/SignFiberDoubleRow.lean) also gives [a small-arc estimate](../../../lean/GrossCrossings/Directional/SignFiberDoubleArc.lean).
3. [Complementary vertical rows](../../../lean/GrossCrossings/Directional/SignFiberVerticalPartial.lean) and [the factorial lower bound](../../../lean/GrossCrossings/Directional/SignFiberVerticalDecay.lean) give error $\varepsilon=e^{-bm\log m}$ for $m-j\ge\delta m$ and $0<b<\delta/2$. [The conditional section](../../../lean/GrossCrossings/Directional/SignFiberVerticalSection.lean) pays $2us\eta+(1+\eta)\varepsilon$ at $0<us\le1/2$. The bound is uniform in the fixed row and the external shift. [VerticalPattern](../../../lean/GrossCrossings/Directional/SignFiberVerticalPattern.lean) averages back over the original primitive tuples with precisely the chosen free indices. It keeps the multiplicity of each vertical row.
4. [Integration](../../../lean/GrossCrossings/Directional/SignFiberMiddleIntegral.lean) and [middle_rate](../../../lean/GrossCrossings/Directional/SignFiberMiddleRate.lean) treat a measurable center and shift and integrate the conditional fraction with weight $6sM W^j/\pi$ up to $ua$. Under their hypotheses, including $u^2=x/(\pi M)$, $0<x\le2$, $M\le2^m$, $a\le e^{h m}$, $u^2a\le1/2$, the main term is $(6/\pi^2)x^2 K_r(a)W^j/M$. The absolute error is at most $10e^{(3h-\delta/128)m}W^j/M$. Take $W=2^{r-1}$ and $3h<\delta/128$.

## Single-fiber moments

The [sign reversal identity](../../../lean/GrossCrossings/Directional/SignFiberFlip.lean) uses a shift killed by two. With a nonempty exterior, [changing the pinned sign](../../../lean/GrossCrossings/Directional/SignFiberRepresentatives.lean) is a bijection. For $j$ free signs, [multiplicity](../../../lean/GrossCrossings/Directional/SignFiberMultiplicity.lean) gives $2^{m-j-1}$ exterior representatives and $2^j$ labels in each fiber. For $r>0$ the sum of falling factorials over fibers is therefore $MW^j$ times the **average** of the normalized row statistics. When $j=m$ there is only one fiber and the pin removes one free sign. The upper bound $MW^j$ is still valid.

[DiskEvent](../../../lean/GrossCrossings/Directional/SignFiberDiskEvent.lean) identifies the actual closed-disk test in a signed row with the conditional arc experiment when $s,u>0$ and **$us<1/2$**. At equality two vertical lifts can occur. The shear uses the signed centered coordinate. Replacing that coordinate by its absolute value need not preserve a hit.

[AverageRows.assemble](../../../lean/GrossCrossings/Directional/SignFiberAverageRows.lean) uses pairwise coprime orders at least 3 and $0<\delta\le1/2$. Take $d<\delta m\le d+1$. Its input is the representation by row integrals in `Realizes`, with measurable shifts and centers and a bounded probability for the all-free case. For all sufficiently large $m$, the three estimates below hold at once. Write $S_J$ for the integral after averaging the exterior representatives.

| Range | Bound |
|---|---|
| $j\le d$ | $\lvert S_J\rvert\le 2e^{3hm}W^j/M$ from [the exterior arc](../../../lean/GrossCrossings/Directional/SignFiberEndRows.lean) |
| $j>d,\ m-j>d$ | $\lvert S_J-(6/\pi^2)x^2 K_r(a)W^j/M\rvert\le 10e^{(3h-\delta/128)m}W^j/M$ by [integration with row multiplicities](../../../lean/GrossCrossings/Directional/SignFiberPatternRate.lean) |
| $m-j\le d$ | $\lvert S_J\rvert\le e^{2hm}W^j$ by [the probability bound](../../../lean/GrossCrossings/Directional/SignFiberEndIntegral.lean) |

At $x=1$ the [kernel tail](../../../lean/GrossCrossings/Directional/SignFiberKernelTail.lean) for $a=e^{hm}$, $h>0$, costs at most $4A e^{-cm}$ in the middle coefficient for any fixed $c>0$ as $m,r\to\infty$, with $A=6/\pi^2$. The [weight bounds](../../../lean/GrossCrossings/Directional/SignFiberGeneralWeights.lean) apply [within bounded distance of either center](../../../lean/GrossCrossings/Directional/SignFiberGeneralAssembly.lean). [RowBridge.moments](../../../lean/GrossCrossings/Directional/SignFiberRowBridge.lean) combines them with `Observation` to obtain both moment estimates at every **fixed** cutoff. It derives all three single-fiber errors, including the tail for the total.

What remains in `Observation` is to identify the two actual measured moments with those row integrals and complementary pieces, and prove the ordinary-region and residual bounds. These include the exceptional ranks and tuples on multiple fibers in [the counting argument](poisson-normal.md). The finite changes of labels above do not by themselves identify the measure. Comparing displaced radii and moving cutoffs also requires uniform estimates.

### From a signed disk to the integral

[DiskLaw.mixed](../../../lean/GrossCrossings/Directional/SignFiberDiskLaw.lean) proves the bounds in the table directly for the following experiment. For every shortest length $s$, take a measurable choice of shear and common shift. Condition the independent primitive input tuples on their exact free set $J$. Count ordered distinct disk hits on the same fiber, sum over fibers, average over the conditioned tuples, and integrate with density $6s/\pi$ up to $ua$. Finally mix these paths with an arbitrary probability law, assuming that each integrated contribution is measurable in the mixing variable. One threshold works for every such law, $0<x\le2$, $a$ in the stated range and $1\le r\le m$. No row-error or integrability inequality is assumed for this experiment.

1. [Pins](../../../lean/GrossCrossings/Directional/SignFiberPins.lean) counts exterior representatives. [Pinned.pinned](../../../lean/GrossCrossings/Directional/SignFiberPinned.lean) identifies the actual globally pinned success count on each fiber with the internal sign count when both shift coordinates are killed by two. This is the hypothesis for interpreting the signed counts modulo simultaneous reversal.
2. [DiskMass](../../../lean/GrossCrossings/Directional/SignFiberDiskMass.lean) derives the finite normalization. [AllHits](../../../lean/GrossCrossings/Directional/SignFiberAllHits.lean) and [FullIntegral](../../../lean/GrossCrossings/Directional/SignFiberFullIntegral.lean) give a measurable bounded probability for the all-free case directly from the pinned count.
3. [DiskRow](../../../lean/GrossCrossings/Directional/SignFiberDiskRow.lean) proves the geometric change of variables inside the integral. At $u^2a=1/2$ the endpoint $s=ua$ may be discarded as a null set. [DiskSum](../../../lean/GrossCrossings/Directional/SignFiberDiskSum.lean) justifies exchanging the representative average and the integral.
4. [DiskAssembly.realizes](../../../lean/GrossCrossings/Directional/SignFiberDiskAssembly.lean) supplies `Realizes` for a path. [RowMix](../../../lean/GrossCrossings/Directional/SignFiberRowMix.lean) preserves all three estimates under averaging. [RowSetup](../../../lean/GrossCrossings/Directional/SignFiberRowSetup.lean) constructs the parameters and verifies the rank, cutoff and separation conditions near either center.

The mixed law is a theorem about this explicit single-fiber integral. Applying it to Haar requires deriving the joint distribution of reduced frames and marks, including the independence of the primitive inputs and the conditional shift, and matching the integral to the corresponding part of the moment. The comparison to arithmetic samples is a further step.

## Arithmetic comparison

The two top-level implications [first and second](../../../lean/GrossCrossings/Directional/SignFiberSelected.lean) take a prime count, the first crossing, growing orders and sample sizes, an offset limit and `comparison`. The last condition requires [bounds on smooth tests and displaced Haar moments](../../../lean/GrossCrossings/Directional/SignFiberMoving.lean). In particular it does not assume the desired unsmoothed arithmetic CDF. The following lemmas separate the work needed to produce this condition.

| Step | Checked in Lean | Input still needed in the Gross application |
|---|---|---|
| Finite levels | [Frame change over the finite adeles](../../../lean/GrossCrossings/Directional/SignFiberLevelFrame.lean), [principal index](../../../lean/GrossCrossings/Directional/SignFiberLevelIndex.lean), [marked stabilizer](../../../lean/GrossCrossings/Directional/SignFiberMarkedLevel.lean) | The torus orbit, its multiplicities and dependence of the test on the indicated mark |
| Geometry | [Matrix transport](../../../lean/GrossCrossings/Directional/SignFiberMatrix.lean), [label comparison](../../../lean/GrossCrossings/Directional/SignFiberSmooth.lean), [retained height](../../../lean/GrossCrossings/Directional/SignFiberRetention.lean) | Measurable reduced frames for the actual action, the same sign labels, distortion and the arithmetic height formula |
| Smooth tests | [Stationarity](../../../lean/GrossCrossings/Directional/SignFiberStationary.lean), [mixed derivatives](../../../lean/GrossCrossings/Directional/SignFiberConvolution.lean), [component cost](../../../lean/GrossCrossings/Directional/SignFiberComponent.lean), [level price](../../../lean/GrossCrossings/Directional/SignFiberPrice.lean), [uniform comparison](../../../lean/GrossCrossings/Directional/SignFiberMovingTest.lean) | Equal determinant masses, derivative bounds on the actual kernels and [effective equidistribution](level-review-v09.md). The source states Theorem 7.1 and omits its proof. |
| Truncation | [Haar tail](../../../lean/GrossCrossings/Directional/SignFiberHaarTail.lean), [polynomial height loss](../../../lean/GrossCrossings/Directional/SignFiberHeightLoss.lean) | Identification with the marked Haar law and a conditional bound in the cusp |
| Normalization | [Retained sample](../../../lean/GrossCrossings/Directional/SignFiberTransfer.lean), [radius loss](../../../lean/GrossCrossings/Directional/SignFiberRadius.lean), [cost](../../../lean/GrossCrossings/Directional/SignFiberMovingCost.lean), [moving cutoff](../../../lean/GrossCrossings/Directional/SignFiberMovingLaw.lean) | The same starting index and error for all cutoffs on each compact interval |

Here $x=e^{\pm2\tau}$ for the two radii, and the cutoff uses the corresponding radius on each side. The cost of returning to $x=1$ is at most $(4r+32Q)\tau$. If the retained mass is at least $1-\Delta$, the extra numerator term for conditioning is bounded by $\Delta(1+4Q)$. Keeping $Q$ matters in the earlier window. At a fixed compact range of cutoffs, `Plans.uniform` proves the required error tends to zero when the individual errors, $\tau$ and $\Delta$ are at most $v^2$, $v=e^{-\gamma m}$, and $rv,Qv\le1$. Its finite bound is $88v$.

Thus producing `comparison` for the actual Gross population remains a specific open formalization task. The [exact-center variant](../../../lean/GrossCrossings/Directional/SignFiberMovingWindows.lean) works with weaker location information. None of the shape results requires Schinzel's hypothesis H. The [separate question about prime discriminants](prime-values-status-v09.md) remains open.

## Replay

From the repository root, run

```sh
python3 -B -O paper/directional/pairs/check_signed_crt.py
python3 -B -O paper/directional/pairs/check_poisson_progressions.py
python3 -B -O paper/directional/pairs/check_prime_values_v09.py
python3 -B -O paper/directional/pairs/check_signed_disk.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first check enumerates 2,092,505 primitive tuples with signs.
It also shows why the row weights matter. For orders $(5,6,7)$ fix the
free indices to be the last two, with $us=1/6$, $s/u=1$ and $r=2$.
The possible second-coordinate numerators at order 6 are 0 and 3.
Among 720 tuples they occur 240 and 480 times. The direct mean and
the correctly weighted row mean are both $1/4$. Giving the two rows
equal mass would give $3/16$.
The second encloses 56 finite product centers over seven lists. The third checks the arithmetic and the sieve integral in the separate prime-value question.

The fourth compares a direct search over lattice translations with the fiber decomposition in 102,016 finite experiments. All 452,864 factorial-moment comparisons agree. For 31,040 experiments the number of ordered pairs in one fiber is strictly smaller than the total. At the vertical boundary it records 16 cases where only one of two lifts hits. This checks the reason for the strict inequality in the geometric change of variables.

The Lean audit checks dependencies of named declarations against the allowed axioms. It does not discharge theorem hypotheses.
