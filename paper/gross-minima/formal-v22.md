# What is checked in Lean?

These are results about [shifts and partner counts](shifts-v22.md).
The arithmetic inputs below are named explicitly. An axiom audit
checks the logical dependencies of each declared theorem. It does
not discharge the hypotheses of a conditional theorem.

## 1. The obstruction and the proposed replacement

* [GapBarrier](../../lean/GrossCrossings/Directional/GapBarrier.lean)
  and [GapForce](../../lean/GrossCrossings/Directional/GapForce.lean)
  prove the interval overlap identity and a complex moving-sum
  lower bound for any weighted subfamily. In particular no sign
  restriction is placed on a single shift.
* [GapObstruction](../../lean/GrossCrossings/Directional/GapObstruction.lean)
  gives the conclusion of the [counterexample](obstruction-v22.md)
  for any packets meeting its explicit estimates. The proof calls
  [GapPowers](../../lean/GrossCrossings/Directional/GapPowers.lean).
  Producing the actual packets with these estimates uses the paper
  arguments, including the shared-diagonal lower bound.
* [PermutationGap](../../lean/GrossCrossings/Directional/PermutationGap.lean)
  proves the two integer congruences and counts local primitive patterns.
  [ShiftRemoval](../../lean/GrossCrossings/Directional/ShiftRemoval.lean)
  transfers bounds after adding or deleting a component.
  [ShiftReciprocity](../../lean/GrossCrossings/Directional/ShiftReciprocity.lean)
  checks reciprocity and [SparseShift](../../lean/GrossCrossings/Directional/SparseShift.lean)
  bounds a specified number of shifts per pair.
  [ShiftStationary](../../lean/GrossCrossings/Directional/ShiftStationary.lean)
  checks the completed square and the phase increment $-m_1m_2/(4s)$
  along a progression. The [square-root saving](progression-v22.md)
  for the diagonal and the removal of [degenerate slices](line-v22.md)
  are paper proofs.

## 2. The partner grid

Here is a precise Lean counterpart of
[(3) of the short-window estimate](short-partners-v21.md#2-frequencies-on-a-fixed-grid).
Use a finite set $S$ of minor values with $|E-D|\le B$, $D>1$,
positive integer $b$, $\delta>0$, natural multiplicities $m_E$ and
an integer $L$ with $\delta L\ge b$. Write
$P(n)=\max(\{0\}\cup\{\tau(t):1\le t\le n\})$ for the divisor peak and
$B_0=4(\lfloor LB/D\rfloor+1)P(LB)$. For every smooth compactly
supported real test there is $C>0$ such that
$$
 D^{-1}\sum_{j\bmod D}|F_b(j/D)-C_b|^2
 \le 8L B_0(\delta/b)^2 C^2 \sum_{E\in S,\ b\mid E}m_E^2 .
$$
The theorem is `PartnerPoisson.partner_estimate` in
[PartnerPoissonSum](../../lean/GrossCrossings/Directional/PartnerPoissonSum.lean).
The parameter named $T$ there is the frequency cutoff $L$, independent
of the block scale $H^2U$. Take $L=\lceil b/\delta\rceil$ in the
application. As $D\asymp R^2$, $\delta=X/R^2\le 1$, and $b$ and $B$
are polynomially bounded, the right side has the required size
$\lesssim\delta(1/b+B/X)\sum_{b\mid E}m_E^2$.

The proof starts with [a congruence fibre count](../../lean/GrossCrossings/Directional/PartnerFibre.lean)
that includes the zero residue of nonzero frequencies.
[PartnerShell](../../lean/GrossCrossings/Directional/PartnerShell.lean)
retains the actual Fourier weights.
[Fourier normalization](../../lean/GrossCrossings/Directional/PartnerDecay.lean),
[Schwartz decay](../../lean/GrossCrossings/Directional/PartnerDecaySchwartz.lean)
and [growth of the divisor peak](../../lean/GrossCrossings/Directional/PartnerDecayCount.lean)
control the sum over dyadic bands. [Poisson summation](../../lean/GrossCrossings/Directional/PartnerPoisson.lean)
and [passage back to the grid](../../lean/GrossCrossings/Directional/PartnerPoissonShell.lean)
identify the limit with the original periodized function.
The separate [Möbius expansion](../../lean/GrossCrossings/Directional/PartnerScaleMobius.lean)
accounts for coprimality of integer numerators.

[PartnerMultiplicity](../../lean/GrossCrossings/Directional/PartnerMultiplicity.lean)
and [PartnerDivisor](../../lean/GrossCrossings/Directional/PartnerDivisor.lean)
give the multiplicity and subpower bounds in integer boxes, including
both signs of the off-diagonal entry.
[PartnerScaleAvoid](../../lean/GrossCrossings/Directional/PartnerScaleAvoid.lean)
bounds the local product when at most two residues per odd prime
are excluded. The uniform asymptotic [in the law note](law-v22.md#2-uniform-counting-in-a-short-determinant-box)
is stronger and is proved on paper.

## 3. The two sides and the critical width

* [Presence and the sparse discrepancy](partner-scale-v22.md) use
  the actual coprime integer counts. The upper and lower probability
  limits assume the indicated mass and discrepancy estimates.
* [Removing the smoothing](window-v22.md) is formalized for the
  moving interval. [SharpWindowScale](../../lean/GrossCrossings/Directional/SharpWindowScale.lean)
  proves the upper-side convergence from the two estimates for each
  fixed smooth test and the box hypotheses.
* At equality the [full-grid identity](cover-v22.md) includes the
  large-divisor estimate. [Obtaining a positive lower limit](density-v22.md)
  includes the two-root estimate in integer intervals and the choice
  of cutoffs. An alternative [continuous test](../../lean/GrossCrossings/Directional/SharpWindowLaw.lean)
  assumes atomless weak convergence and an expectation bound.
  [Local factors](../../lean/GrossCrossings/Directional/CriticalFactor.lean)
  and the [finite-field counts](../../lean/GrossCrossings/Directional/LocalPartner.lean)
  are checked separately.

**Still on paper.** The estimates for the two ranges of Möbius
divisors in [§3](short-partners-v21.md#3-small-and-large-möbius-divisors)
and the passage to the actual source-weighted discrepancy in §4
still need an end-to-end Lean proof. In particular the general
per-grid fourth moment, the small-divisor graph error, the required
box asymptotics and the weak convergence in [the mean law](law-v22.md)
are not all supplied by the above modules. The statements about
primes also require separate analytic work.

## Reproduction

Use the toolchain specified in the repository. From the Lean project directory run

~~~sh
lake build GrossCrossings
lake env lean Audit.lean
~~~

[Audit.lean](../../lean/Audit.lean) enumerates theorem declarations
by module and checks their transitive axioms against the same three
standard axioms as in the rest of the project.
