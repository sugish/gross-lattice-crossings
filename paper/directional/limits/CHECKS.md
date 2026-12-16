# Checking the lower limit and the cluster values

Start with the [mathematical proof](README.md) and
[Limits.lean](../../../lean/GrossCrossings/Directional/Limits.lean).
The declarations use the namespace `GrossCrossings.Directional`.
These notes extend the [earlier verification for the upper limit](../CHECKS.md).

## Lean

From the repository root, with elan installed, run the following commands.
The project pins Lean 4.33.1 and its mathlib dependency.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

[Audit.lean](../../../lean/Audit.lean) checks the transitive axioms of the
listed results, including the final implications. It allows only
`propext`, `Classical.choice` and `Quot.sound`.
[Lean workflow](../../../.github/workflows/lean.yml)

Start with the [maximal-order proof](ramified.md).
Inspect [RamifiedLimit](../../../lean/GrossCrossings/Directional/RamifiedLimit.lean)
for `GrossBridge.maximal_order_liminf`, `chosen_ramification` and `exact_max_min`.
The names are checked by [Audit](../../../lean/Audit.lean). The limit uses
no global classification input. The [equality for a prescribed model](tau-ceti.md)
has a separate hypothesis.

In the [matrix proof](matrix.md), inspect
[MatrixLower](../../../lean/GrossCrossings/Directional/MatrixLower.lean)
for the two branches at 31 and
[GrossLimits](../../../lean/GrossCrossings/Directional/GrossLimits.lean)
for `GrossBridge.gross_liminf` and its exact domain.
Both proofs are unconditional in their stated models.
Neither uses a class count, a finite search or an analytic hypothesis.

The table below explains the inputs
of the earlier abstract reduction. The new proof supplies `Covers` and
`ExtremalData` in the range needed for the exact progression and uses a
direct congruence obstruction in place of the local division argument.

| Input to the reduction | Interpretation for maximal orders | Verified downstream |
|---|---|---|
| `PlaneSupply` | Class number growth, Dirichlet composition and binary reduction produce a reduced plane with large minimum in the required residue class. | [Change of basis and two inequivalent completions](../../../lean/GrossCrossings/Directional/GlueExistence.lean), then agreement of the primitive counts below $p/6$. |
| `Covers` | The even Clifford correspondence and the definition of the maximum relate all admissible matrices to the race. | [Exact first positive difference](../../../lean/GrossCrossings/Directional/AxisCounts.lean), including finite primitive shells and an excess of two. Together with the previous row this also gives the global lower estimate. |
| `ExtremalData` | For an extremal direction, choose the shortest vector, pass to the local division algebra, reduce a complementary binary block, and justify the alternatives for the first excess, including the saturation argument. | [Local sieve and obstruction](../../../lean/GrossCrossings/Directional/LocalSieve.lean), [plane rigidity in extended bases](../../../lean/GrossCrossings/Directional/PlaneBound.lean), [lift inequalities](../../../lean/GrossCrossings/Directional/AxisBound.lean) and [sharp upper estimate](../../../lean/GrossCrossings/Directional/ExactAxis.lean). |

In particular `pure_axis` uses a nonzero pure element, its trace and the
absence of zero divisors. The existence of this data in the completed
quaternion algebra is a separate step. The formal upper bound uses the
resulting symbol condition.

Theorem `progression_value` gives $6DB=(D+25)p+150$ at the stated threshold
from `Covers` and `ExtremalData` for that prime. Theorem
`limits_of_geometry` combines the eventual versions with `PlaneSupply`.
The [limit argument](../../../lean/GrossCrossings/Directional/LimitPoints.lean)
includes the Chinese remainder theorem, Dirichlet's theorem on primes in
arithmetic progressions, the limit inferior and infinitely many cluster values.
The [counting and equidistribution refinements](counting.md) are on paper.

## Independent integer checks

Run these scripts from the repository root with Python 3.10 or later.
All use the standard library. The checks remain active under optimization.

~~~sh
python -B -O paper/directional/limits/check_glue.py
python -B -O paper/directional/limits/check_progressions.py
python -B -O paper/directional/limits/check_counts.py
~~~

* [Common planes](check_glue.py) finds strict reduced planes for ten primes
  in all eight unit classes modulo 24. It constructs the two polar matrices
  and counts both signs through $p/4$ using the coordinate bounds from
  the inverse Gram matrix. For $p=20011$ the two first excesses are 3555
  and 3583. For $p=1999957$ they are 333328 and 333372.
* [Progression witnesses](check_progressions.py) constructs the prime
  $p=kQ+1$ with $Q$ equal to eight times the product of all odd primes at
  most $2D$ other than $D$. For each prime divisor $q$ of $p-1$ it checks
  a Lucas witness $g$ with $g^{p-1}=1$ modulo $p$ and
  $\gcd(g^{(p-1)/q}-1,p)=1$. The factorization of $p-1$ is checked.
  The script then enumerates projected vectors that can contribute at the
  two target norms and solves the last coordinate by an integer square test.
  Use **--full** to print the exact primes and norms.
* [Pair counts](check_counts.py) groups the type signatures from the
  [recognition audit](../../recognition/independent-audit/README.md) by
  their common prefix of norms below $p/6$. The input is pinned by SHA-256.
  It separately counts primitive reduced binary forms for the class numbers.
  The totals at 564 primes are 50,682 types, $\sum N=5544$ and
  $\sum h(-96p)=77968$. Use **--by-prime** for CSV output.

| $D$ | $k$ | Lucas witness | Digits of $p$ | Larger first excess in the pair divided by $p$ |
|---:|---:|---:|---:|---:|
| 311 | 17519 | 643 | 261 | 0.180064308682 |
| 359 | 53343 | 827 | 298 | 0.178272980501 |
| 383 | 65134 | 811 | 321 | 0.177545691906 |

The large-prime computations check one pair per prime. Maximality across
all types follows from Section 4 of the proof. None of the finite checks
establishes a limiting assertion. [Integer verification workflow](../../../.github/workflows/directional.yml)
