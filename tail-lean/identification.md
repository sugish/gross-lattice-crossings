# Which probability do the four prime counts compute?

Let $B(p)$ be the least cutoff at which every ordered pair of distinct
Gross lattice types has exhibited an excess in the prescribed direction.
For a left lattice $S$ and a right lattice $T$, the test is
$r_T^*(n)<r_S^*(n)$ at some $0<n\le B(p)$. Counts include both signs.
Give the primes $p\le X$ equal weight and put a point at $B(p)/p$ for each.
The resulting empirical laws converge weakly to a probability measure $\mu$.

Write $t_x=1/6+1/(6x)$ and let $\pi_a(y)$ count primes $q<y$ with
$q\equiv a\bmod24$. For **every real $x>20$** put

$$
\begin{aligned}
N(x)&=\pi_{13}(3x)+\pi_{17}(x)+\pi_{19}(5x)+\pi_{23}(25x),\\
M(x)&=\pi_{17}(25x/7)-\pi_{17}(x).
\end{aligned}
$$

Then the **same** limiting law satisfies

$$
\mu((-\infty,t_x])=2^{-9-N(x)}(1+2^{-M(x)}).
$$

See [the exact statement and proof](LawClosed.lean) and the
[paper argument](../paper/directional/spectrum/tail.md). The formula
uses strict prime cutoffs and a closed half-line. It does not include
$x=20$. At a discontinuity, evaluating the empirical distribution at
the point itself would require a further argument.

The [atom theorem](LawResults.lean) also identifies the jump sizes.
In this range, positive mass at $t_x$ occurs exactly at $x=q/3,q,q/5,q/25$
or $7q/25$ for primes in classes $13,17,19,23,17$ modulo 24 respectively.
At the two boundaries for class 17, only one of the two terms in the
probability loses half its value. At the other boundaries both do.
See [the one-sided measure calculation](LawAtoms.lean).

## The statistic in Lean

* [GrossLatticeBridge](../lean/GrossCrossings/Directional/GrossLatticeBridge.lean)
  defines the signed primitive counts on actual projected lattices of
  subrings of the Hamilton quaternions admitting an integral trace basis
  of discriminant $p^2$. The least cutoff is `grossMaximum`.
* [GrossTypeMaximum](../lean/GrossCrossings/Directional/GrossTypeMaximum.lean)
  gives the same cutoff for ordered pairs of nonconjugate subrings.
  [GrossLimits](../lean/GrossCrossings/Directional/GrossLimits.lean)
  identifies the matrix cutoff for every positive $p$.
* [A single ramified family](ramified.md) realizes the same limiting law
  using all maximal orders in one rational algebra at each sufficiently
  large prime. The normalized cutoffs differ by $o(1)$ along the primes.
  The family is chosen before the real cutoff $x$.
* For all maximal orders inside a **specified** family of rational
  quaternion algebras $A_p$, the [transfer](LawTransport.lean)
  uses [RationalClass](../lean/GrossCrossings/Directional/GrossFixedAlgebra.lean)
  for sufficiently large primes. Every participating subring must
  generate a rational algebra isomorphic to $A_p$. This arithmetic
  classification is an explicit hypothesis of that version only.
  The [separate Lean 4.38 proof](../global-lean/) derives it from
  dimension, center and finite division tests on the prescribed family.

## From prime frequencies to a closed probability

1. [Every cut above one sixth](../lean/GrossCrossings/Directional/LawAllCuts.lean)
   admits a periodic test. For fixed $x>0$, take any sufficiently small
   $\varepsilon>0$, then any sufficiently large prime $p$ depending on
   $\varepsilon$. The event $B(p)/p\le t_x+\varepsilon$ is equivalent to
   avoiding the short and long obstructions in the class of $p$ modulo
   $m=(\max(300,\lceil36x\rceil))!$. The larger factorial modulus is a
   convenient common multiple. It need never be enumerated.
2. [LawUniform](LawUniform.lean) proves equidistribution among the units
   of each fixed modulus. It passes from primitive to induced characters,
   removes the logarithmic weight and uses character orthogonality.
   [LawStep](LawStep.lean) chooses finitely many cutoffs for each desired
   accuracy. [LawApprox](LawApprox.lean) proves weak convergence by
   approximation on a common modulus.
3. [LawIdentification](LawIdentification.lean) computes the limiting
   closed probability for **all $x>0$** as the fraction of units modulo
   $m$ passing the two tests. The right-offset prime limit is constant
   for all sufficiently small positive offsets. [LawMeasure](LawMeasure.lean)
   applies the open and closed bounds for weak convergence and right
   continuity of the limiting distribution. This step allows atoms.
4. For $x>20$, [LawClosed](LawClosed.lean) identifies that fraction with
   the displayed prime counts. [LawActual](LawActual.lean) uses the
   measured probability in place of the explicit formula in the
   [oscillation theorem](results.md). The two positive proportions refer
   to Lebesgue lengths in every sufficiently long interval of $u=\log x$
   starting at or beyond $\log 21$. They do not count the primes $p$.

## Why 247 rows suffice

For $3\le d<300$ the determinant determines the third binary coefficient.
[The enumeration](../lean/GrossCrossings/Directional/LawLabelEnum.lean)
keeps both centering inequalities. Of 16 signed primitive candidates,
[14 directions](../lean/GrossCrossings/Directional/LawProjectionSharp.lean)
can occur. [The ordered comparison](../lean/GrossCrossings/Directional/LawWinner.lean)
takes a set difference of **layer and shift residue pairs** before taking
the first layer. Its maximum over ordered pairs is $m(d,r)$, with zero for
no discrepancy. The obstruction is precisely $d<(24m(d,r)-d)x$.
Equality $24m=d$ produces no obstruction.

[Square-class invariance](../lean/GrossCrossings/Directional/LawScoreSquare.lean)
preserves the entire score. [LawOrbitCheck](LawOrbitCheck.lean) verifies a
unit multiplier for each reduced residue and checks the signed conditions
on representatives. [Axes 3–149](LawScoresA.lean) and
[axes 150–299](LawScoresB.lean) recompute the scores for all 1,206
representatives from the lattice enumeration in the kernel.
[LawOrbitRows](LawOrbitRows.lean) transports the comparisons back to all
compatible residues. The input data need not be trusted.

For each compatible unit $a\bmod24$ and $r\bmod d$, a row matches exactly
when $24m>d$. Every matching row with threshold $n/e$ satisfies
$n(24m-d)=ed$. [LawFiniteRows](LawFiniteRows.lean) converts these integer
identities to the strict real inequality.
`LowerLaw.finite_rows` in [LawClosed](LawClosed.lean) proves this input to
[the table reduction](LawTable.lean). [LawDensity](LawDensity.lean)
then evaluates the two branches selected by the sign at 7, using the
Chinese remainder theorem and the two signs at each odd prime involved.

## Independent integer checks

Run these from the repository root. Use a new path for the CSV.

```sh
python3 -B -O paper/directional/spectrum/check_centered_rows.py
python3 -B -O paper/directional/spectrum/check_primitive_projection.py
python3 -B -O paper/directional/spectrum/check_spectrum.py --all-pairs --csv levels.csv
python3 -B -O tail-lean/make_law_rows.py paper/directional/spectrum levels.csv --check
python3 -B -O tail-lean/check_law_rows.py levels.csv
```

| Check | Expected output |
|---|---|
| Centered enumeration | 59,767 labels, 28,120 with unit residue |
| Comparison with the sign table | 171,464 compatible triples, 7,456 active, all 247 rows used |
| Independent projections | 53,970 model labels, 470,274 directed comparisons, 27,316 unit rows |
| Direct ternary enumeration | 6,307 rows with a pair, 167,052 directed checks |
| Unit square classes | 1,206 total, 56 above one sixth |
| Rebuilding from the CSV | 5,448 sign patterns and 247 positive thresholds |

The two enumerations use different representatives. Compare the scores for
each axis and residue. For each $(d,r)$ with at least two distinct profiles,
the direct check takes the first two primes $p\equiv r\bmod d$ at or above
$\max(4096,d^3)$. It enumerates primitive ternary vectors of norm below
$p/2$ and compares each ordered pair with its predicted first excess.
The sample covers both directions for every pair of profiles on these
rows. The proof for general primes is in Lean. The integer check at
$x=20$ concerns the finite table alone. The closed formula above
requires $x>20$.

For the Lean proof and its audit, follow the
[reproduction instructions](README.md#rebuild).
