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
  along a progression.
  [ShiftModulus](../../lean/GrossCrossings/Directional/ShiftModulus.lean)
  checks the reduced denominator after the coprime phase is separated.
  [EdgeDiscriminant](../../lean/GrossCrossings/Directional/EdgeDiscriminant.lean)
  proves the discriminant identities used for equal characteristic
  polynomials. The [removal of rational arcs](deep-arcs-v22.md),
  the [square-root saving](progression-v22.md)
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

### From one divisor to the whole row

[PartnerCoprimeGrid](../../lean/GrossCrossings/Directional/PartnerCoprimeGrid.lean)
proves $\texttt{coprime_grid}$ directly for the
[original smooth count and its mean](short-partners-v21.md#1-statement).
Here $S$ is still a finite set of positive integers. Write
$\delta=x/R^2\in(0,1]$. Assume $0\le\psi\le M$ is smooth with compact
support and $\psi(t)\ne0$ implies $0<t\le L$. Choose an integer $P\ge1$
and $Z\ge\lceil P/\delta\rceil B$. Put $A=\max_{E\in S}\tau(E)$,
with maximum zero for the empty set, $C=C_1$ the circle mean for
the divisor one, and $d=B/(D\delta)$. With constants $c_i>0$
depending only on $\psi$, let
$$
\begin{aligned}
 U_* &= c_1 P_{\rm div}(Z)\delta
   \sum_{b=1}^P(1/b+d)\sum_{E\in S}\tau(E)m_E^2,\\
 V_* &= c_2 P_{\rm div}(\lceil1/\delta\rceil B)\delta(1+d)
   \sum_{E\in S}m_E^2,\\
 L_* &= (ML+\int\psi)\frac{\delta}{P}
   \sum_{E\in S}\tau(E)m_E.
\end{aligned}
$$
Here $P_{\rm div}$ denotes the divisor peak called $P(n)$ above.
On the full grid, including nonunits, the theorem gives
$$
 D^{-1}\sum_{j\bmod D}|N_D(j/D)-M_D|^2
 \le 2(U_*+2AC L_*+A^2 V_*+L_*^2).
$$
It does not assume an error estimate on any of the divisor sums.

* [The exact identity](../../lean/GrossCrossings/Directional/PartnerScaleMajorant.lean)
  and [the split](../../lean/GrossCrossings/Directional/PartnerScaleSplit.lean)
  handle the two unit conditions, all integer numerators and the totient mean.
* [Rounding the Fourier cutoff](../../lean/GrossCrossings/Directional/PartnerPoissonBound.lean)
  gives $V_*$. The [weighted Cauchy inequality](../../lean/GrossCrossings/Directional/PartnerSmallVariance.lean)
  yields [the small-divisor bound](../../lean/GrossCrossings/Directional/PartnerSmallGrid.lean)
  $U_*$ for the actual Möbius coefficients.
* For $b>P$, [injectivity of the positive gap](../../lean/GrossCrossings/Directional/PartnerLargeGap.lean)
  gives [the single-minor mean](../../lean/GrossCrossings/Directional/PartnerLargeGrid.lean).
  [Summing over divisors](../../lean/GrossCrossings/Directional/PartnerLargeSum.lean)
  gives $L_*$. The [quadratic inequality](../../lean/GrossCrossings/Directional/PartnerTailVariance.lean)
  controls [the signed tail](../../lean/GrossCrossings/Directional/PartnerLargeVariance.lean).
  The [finite regression check](check_tail_v22.py) uses a step function for exact
  rational arithmetic. It only tests the arithmetic identities and inequalities.

### The scale at the transition

Put $S_0=\delta T\ge1$ and $P=\lceil S_0\rceil$. Assume
$Z\ge\max(D+B,\lceil P/\delta\rceil B)$. With the same test and
box bounds, take $A_0\ge1$ with
$$
 \frac{B}{D\delta}\le\frac{A_0}{S_0},\qquad
 P_{\rm div}(Z)\le A_0,\qquad
 \sum_{b=1}^P\frac1b\le A_0,\qquad
 \sum_{E\in S}m_E^2\le A_0T .
$$
[PartnerCriticalGrid](../../lean/GrossCrossings/Directional/PartnerCriticalGrid.lean)
proves in $\texttt{critical_grid}$ that the same grid mean square
is at most $K A_0^5 S_0$, where $K$ depends only on the fixed test
and its bounds. At $\beta=6/7$, $D\asymp R^2$, $B\asymp R^{8/7}$
and $T\asymp R^{6/7}$. For $x\asymp R^{1+\eta}$ this gives
$S_0\asymp R^{\eta-1/7}$ and $B/(D\delta)\asymp 1/S_0$.
Thus above the threshold, when $A_0=R^{o(1)}$, the root mean square
divided by $S_0$ decays as $O(R^{-(\eta-1/7)/2+o(1)})$. At equality
the hypotheses only apply when $S_0\ge1$, and do not give this decay.
This interpretation of the scales is separate from the finite theorem.

[PartnerSourceTransfer](../../lean/GrossCrossings/Directional/PartnerSourceTransfer.lean)
inserts the proved grid estimate into the weighted sum. If the
weights satisfy $D^{-1}\sum_j w_{D,j}^2\le (H_0m_D^2)^2$, then
$\texttt{coprime_discrepancy}$ bounds the total weighted absolute
error by $\sum_D D H_0 m_D^2\sqrt{\mathrm{cost}(D)}$, with
$\mathrm{cost}(D)$ the right side above. For the actual source
weights $W_{D,j}$ the bound on their squares is the fourth-moment
input for the original Fourier coefficients.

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

**Still on paper.** The full asymptotic application to the actual
[source weights](short-partners-v21.md#4-restoring-the-source-energy)
still needs an end-to-end Lean proof. In particular the general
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
