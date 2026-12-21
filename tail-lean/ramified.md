# One algebra for each prime

[The main statement](LawRamified.lean) chooses a single family $A_p$
and a single probability measure $\mu$. For every prime $p\ge 1\,468\,408$,
$A_p$ is a rational quaternion algebra ramified exactly at $p$ and infinity.
Use **all** its maximal orders and conjugacy by its own rational units.
The maximum of the first excesses over ordered nonconjugate pairs is
attained, and its ratio to $p$ has the [same limiting law](identification.md)
as the statistic on all trace-basis orders. The choice works simultaneously
for every real cutoff, every atom in the stated tail and both signs of the
logarithmic error.

## Why choosing a family suffices

For each large prime, consider the rational spans of the orders with
the required trace basis. For each span take the cutoff over maximal
orders inside it. These cutoffs form a nonempty set of natural numbers
bounded above by the cutoff over all trace-basis types. The
[existing construction](../paper/directional/limits/ramified.md) supplies
a member greater than $p/6$. Choose a span realizing the largest value.
[LawBestSpan](../lean/GrossCrossings/Directional/LawBestSpan.lean)
checks nonemptiness, boundedness, attainment and ramification. The
choice is independent of the threshold and of the length of a window.

Write $B_*(p)$ for the chosen cutoff and $B(p)$ for the full cutoff.
To prove $(B(p)-B_*(p))/p\to0$, it suffices to transfer the large
obstructions. Different obstructions may initially be witnessed in
different spans. The defining maximum bounds each of those cutoffs.

* **Long axes.** Both completions have a common marked plane of Gram
  determinant $24p$. Their rational presentations agree.
  [LawLongSpan](../lean/GrossCrossings/Directional/LawLongSpan.lean)
  therefore transfers the strict obstruction to the chosen cutoff.
* **Short axes.** The two marked planes have determinants $4kp$ and
  $4k'p$. For a common unit residue on the same axis $d<300$ the
  [norm certificate](../lean/GrossCrossings/Directional/LawNormRows.lean)
  gives $k'/k=X^2+dY^2$ with $X,Y\in\mathbb Q$. The kernel verifies
  $x^2+dy^2=ktz^2$ with $t,z>0$ against every eligible label, using a
  common $t$ for its residue. Dividing the two norms eliminates $t$.
  [Changing the second quaternion generator](../lean/GrossCrossings/Directional/LawSymbolChange.lean)
  identifies the two rational spans. [LawShortSpan](../lean/GrossCrossings/Directional/LawShortSpan.lean)
  applies this to the actual short-axis witnesses.
* **Transfer.** [LawCommonSpan](../lean/GrossCrossings/Directional/LawCommonSpan.lean)
  transports the second order into the span of the first, preserving
  primitive counts. [A finite mesh](../lean/GrossCrossings/Directional/LawNearSpan.lean)
  and [the resulting comparison](../lean/GrossCrossings/Directional/LawSpan.lean)
  give convergence of the difference of the two ratios along the primes.
  [LawProximity](LawProximity.lean) preserves weak convergence under this
  perturbation. The closed probabilities, including their jumps, belong
  to this same limiting measure.

Here the order of the quantifiers in the mesh argument matters. Given
$\varepsilon>0$, set $\delta=\varepsilon/2$. For each of finitely many
levels $u_j=1/6+j\delta$, transfer gives

$$
B(p)/p>u_j+\delta \quad\Longrightarrow\quad B_*(p)/p>u_j
$$

for all sufficiently large primes. Take the largest of the finitely many
prime thresholds first. Now choose the first level above $B_*(p)/p$,
which lies between $1/6$ and $1/2$. The implication forces
$B(p)/p\le u_j+\delta\le B_*(p)/p+\varepsilon$. Thus a uniform estimate
over a continuum of levels is unnecessary.

There is no assertion of equality of the two cutoffs at every prime.
For a family prescribed in advance, [the separate transfer theorem](LawResults.lean)
retains the eventual rational isomorphism hypothesis. The existence
theorem above uses no such hypothesis. The [Lean 4.38 theorem](../global-lean/Intrinsic.lean)
now supplies that eventual hypothesis for every family meeting the
intrinsic conditions. The arithmetic and analytic builds are separate.

## Independent integer check

From the repository root run

```sh
python3 -B -O paper/directional/spectrum/check_span_norms.py
```

This scans the full centering box, decodes the witnesses, and checks
the quotient identity using rational arithmetic. Expected counts are
28,120 unit labels, 16,745 distinct triples $(d,r,k)$, and 317 distinct
combinations $(d,k,k')$ with $k<k'$ on 96 axes. The
[Lean audit](LawRamifiedAudit.lean) checks the theorem types and
axiom dependencies. See [the recorded output](records/ramified.txt).
The [rebuild](README.md#rebuild) includes the 22
source files for ramification and eight for the comparison.
