# Reproducing the spectrum and the pair correction

[Results](README.md) · [Reduction to finite axes](proof.md) ·
[Exact distribution near the lower end](tail.md) ·
[Counts of matching pairs](correction.md) ·
[Individual primes](effective.md) · [Shrinking targets](windows.md)

These are three kinds of evidence. The notes prove the reductions for
arbitrary primes. Python replays exhaustive finite steps and separate
examples. Lean checks selected implications and finite tables. Neither
the Python runs nor the Lean audit certify every mathematical input.

## Conditional offsets at the five families

From the repository root run

~~~sh
python -B -O paper/directional/spectrum/check_atom_offsets.py
~~~

The [checker](check_atom_offsets.py) enumerates 8,776 unit residues on
17 axes. There are 2,810 admissible residues and 4,388 directions
at the specified slope. The additional short axes 139, 163, 211, 278
and 283 give no ties or higher scores. The axes 164 and 183 do
contribute. The test of these local profiles uses no sample of large primes.

In the [fixed-parameter proof](atom-offsets.md), the general centered-root
bijection and the distribution function for a single root are checked in
[AtomRoot](../../../lean/GrossCrossings/Directional/AtomRoot.lean) and
[AtomRootLaw](../../../lean/GrossCrossings/Directional/AtomRootLaw.lean).
[AtomEven](../../../lean/GrossCrossings/Directional/AtomEven.lean)
handles the maximum under the local conditions for $c=4,5$.
[AtomMax](../../../lean/GrossCrossings/Directional/AtomMax.lean)
proves the two-root selection rule and the size of its support for
odd coprime moduli. In the [simultaneous limit](moving-offsets.md),
[AtomWindow](../../../lean/GrossCrossings/Directional/AtomWindow.lean)
deduces the observation window from the stated profile bounds.
The classification of all tied axes, their realization, the reduction
to these local inputs and the uniform counts of primes use paper proofs.

## Replay with Python 3.10 or later

Use the standard library. From `paper/directional/spectrum` run the
following in a POSIX shell. The Python programs also accept ordinary
Windows paths. The generated tables go into a fresh temporary directory.

```sh
tmp=$(mktemp -d)
python3 -B -O check_spectrum.py --all-pairs --csv "$tmp/spectrum.csv"
python3 -B -O check_law.py --csv "$tmp/head.csv"
diff -u atoms.csv "$tmp/head.csv"
python3 -B -O check_law.py --all --csv "$tmp/law.csv"
python3 -B -O check_weights.py --input "$tmp/spectrum.csv" --csv "$tmp/independent.csv"
diff -u "$tmp/law.csv" "$tmp/independent.csv"
python3 -B -O check_tail20.py --csv "$tmp/spectrum.csv"
python3 -B -O check_upper_atoms.py --table
python3 -B -O check_correction.py --distribution
python3 -B -O check_samples.py --by-prime
python3 -B -O predict.py 3000000109
python3 -B -O check_effective_examples.py
```

The [workflow](../../../.github/workflows/directional.yml) also regenerates
the underlying small-prime supports. No output table supplies the
answer to the main computation.

### From primitive vectors to a score

1. [check_spectrum.py](check_spectrum.py) constructs all reduced blocks
   for $3\le d<300$. The two columns of the negative adjugate generate
   the possible covectors modulo $d$. The kernel consists of the image
   of the original block on the integer lattice, so the label group has
   size $d$. For each block a separate dense loop over both gluing
   coordinates verifies the labels. The primitive profiles and their
   set differences implement [Section 1](proof.md#1-fixed-axes-and-the-residue-test).
   Two profiles agree precisely when the models give the same type by
   the earlier directional bound.
2. The output contains 27,316 unit classes. Of these, 6,307 have a pair,
   1,186 have a winning slope strictly above $1/6$, and 26 have slope
   exactly $1/6$. The latter still have positive finite correction.
   With `--all-pairs` two primes are tested in every class with a pair,
   for 167,052 ordered comparisons. This second calculation enumerates
   the ternary adjugate directly below $p/2$ using coordinate bounds.
   It checks the first excess in each direction. It shares the models
   and does not prove the all-prime reduction. The lighter `--verify`
   checks the label enumeration and 84 sample directions.
3. [check_upper_atoms.py](check_upper_atoms.py) uses full binary
   automorphism orbits on $3\le d\le85$. It compares 1,608 directions
   from 1,142 markings. There are 48 cases where the first lift ties,
   including ten above $1/4$. At the first projected layer $m=k$
   every directed comparison has a witness with $|T|\le d$.
   The script checks all residue classes for the eight displayed rows
   and a direct ternary example in each. For $d>85$ the limiting first
   slope is at most $4/\sqrt{3d}<1/4$. A third-lift slope with $k\ge6$
   is at most $4/(3k)$, also below $1/4$. The full distribution check
   separately includes all these axes.

### From scores to weights

Each short-axis score is tested on every compatible unit class modulo
24 and every sign pattern at its other prime divisors. For a long
axis use the local congruences of [the tail proof](tail.md). For
$x\le20$ this requires at most $d=36x\le720$ on the long side.
A winning slope $s$ gives a first occurrence at $x=1/(6s-1)$.

[check_law.py](check_law.py) starts with eight equally weighted unit
classes. A partial assignment of $j$ further signs has weight
$2^{-3-j}$. To subtract a successful event, split the remaining
assignments by their **first** failed sign. The parts are disjoint.
Only the part with no failure is assigned to that event. Events at
the same $x$ share one output row, so ties are counted once.

The first 295 sign conditions, grouped into 54 tests at 52 distinct
times, give 39 positive masses and remainder $3/2^{28}$. The program
compares the individual input conditions and the output fractions with
the literals in [HeadMass.lean](../../../lean/GrossCrossings/Directional/HeadMass.lean).
The table [atoms.csv](atoms.csv) is rebuilt independently of those literals.
The program checks the necessary and sufficient small-axis implications
for $x>20$ and computes further through $x=300$. All 182 additional
jumps coincide with the five families, including their masses.

[check_weights.py](check_weights.py) shares the short-axis CSV. It
checks long-axis prime-power congruences and counts surviving assignments
by recursive branching on the remaining signs. It uses no formula for
the tail. It finds 45 short scores and 625 long blocks, 670 candidates,
221 positive weights and remaining mass $65537/2^{203}$. Its output
must agree line by line with the first method. The resulting mean
truncated to 55 decimal places is
`0.3124719945798515929551396918741250229786776011324330543`.

[check_tail20.py](check_tail20.py) independently checks the 247
positive short-axis conditions, including their thresholds. It checks
the exact local table at 2 and 3, the smaller interval down to
$31/2$, and the open and closed endpoint conventions at eight
arguments. See [expected fractions](tail.md#7-reproduction).

### Pairs agreeing below one sixth

[check_correction.py](check_correction.py) checks 103,640 unit classes,
59 ordinary blocks, 851 orbits and 976 nonzero rows. Five more blocks
can pass the coarse geometric cutoff. None supplies an additional pair.
Use `--extras` and `--by-d` to inspect the cancellations.
[check_samples.py](check_samples.py) checks the 402 primes in
$(953,4096)$ and the last failure at 953 using the existing
[recognition certificate](../../recognition/independent-audit/enumeration.md).
For the eleven possible corrections it also rebuilds 30,809 types at
eleven larger primes and groups their signatures to count agreement
across 43,135,458 unordered pairs. This last check is independent of
the orbit enumeration but uses the same proper binary class counter
as the small-prime comparison.

### A test at a single large prime

[The predictor](predict.py) gives $872727308$ for the displayed input.
[The separate enumeration](check_effective_examples.py) uses no
early exit and no call to the predictor until both exact answers have
been obtained. It verifies 2,534 and 2,166 directed comparisons through
732, respectively. See [the construction, primality certificates and
expected outputs](effective.md). The extra twelve axes matter for
the second witness. In general a negative test at 720 only proves
$40B(p)<7p$.

### Moving thresholds

The [finite-size estimate](rate.md) combines bounds on short and long
axes. [The counting proof](windows.md) uses both open branches of
the [local test](tail.md) with a moving cutoff. The new
[zero-density argument](smooth.md) combines a short character sum
estimate, two divisor weights and a bound on a finite Gram matrix.
The separate [interval calculation](dyadic.md) uses GRH for real
characters. These are paper arguments. The finite examples do not
establish asymptotic estimates.

### Prime patterns

After generating `spectrum.csv`, run

```sh
python -B -O check_ap_step_four.py --csv spectrum.csv
python -B -O check_fixed_positions.py --csv spectrum.csv
```

Both programs also work without input. They recover the short-axis
maxima and independently compare all 27,316 rows. The second enumerates
2,997,401 pairs of positions at lengths 5 through 262. See
[the four-step result](ap-step-four.md) and [prescribed positions](fixed-positions.md).
The separate [sieve argument](consecutive.md) is on paper.

## What Lean checks

Use the [pinned build instructions](../../../lean/README.md) and the
[axiom audit](../../../lean/Audit.lean). The namespace below is
`GrossCrossings.Directional`. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

| Declaration or file | Scope |
|---|---|
| [MatrixSpectrum](../../../lean/GrossCrossings/Directional/MatrixSpectrum.lean) | The exact progression formula and infinite upper spectrum for the matrix maximum. The full liminf equality takes eventual plane supply. [Scope](../limits/matrix.md) |
| [shape_of_geometry](../../../lean/GrossCrossings/Directional/SlopeConnection.lean) | Under `PlaneSupply`, `Covers` and `RefinedExtremal`, the lower limit, infinitely many cluster values, local finiteness above it and the unique accumulation point. See [geometric inputs](proof.md#5-boundaries-and-the-geometric-inputs-in-lean). |
| [LongAxis](../../../lean/GrossCrossings/Directional/LongAxis.lean) | The two adjugates in the general construction are inequivalent. The least off-plane norm is realized in one of the stated directions. Three-norm rigidity and the correspondence with orders remain on paper. |
| [HighSlope](../../../lean/GrossCrossings/Directional/HighSlope.lean), [Axis39](../../../lean/GrossCrossings/Directional/Axis39.lean), [UpperMass](../../../lean/GrossCrossings/Directional/UpperMass.lean) | Candidate bounds, local lifts for minimum 39 and first matches among 256 sign assignments given the eight tests. |
| [HeadMass](../../../lean/GrossCrossings/Directional/HeadMass.lean) | Exclusion of a conjunction on a sign assignment and kernel evaluation of the 39-row table given the 295 input conditions. |
| [TailLocal](../../../lean/GrossCrossings/Directional/TailLocal.lean), [TailDivisor](../../../lean/GrossCrossings/Directional/TailDivisor.lean) | Necessary local residues and the unique remaining cofactor 7 in the $x>20$ branch. |
| [TailJumps](../../../lean/GrossCrossings/Directional/TailJumps.lean) | Given the prime-counting expression, its jumps for $x>20$, their sizes, noncollision and infinitely many primes in each family. |
| [PowerSign](../../../lean/GrossCrossings/Directional/PowerSign.lean), [PlaneThreshold](../../../lean/GrossCrossings/Directional/PlaneThreshold.lean), [CorrectionMass](../../../lean/GrossCrossings/Directional/CorrectionMass.lean) | Common-sign argument at prime powers, selected threshold estimates at $p\ge65536$, and 512 patterns for the correction with their mean and variance. The sharper cutoff 953 uses the paper proof and Python. |
| [EffectiveHead](../../../lean/GrossCrossings/Directional/EffectiveHead.lean), [LargePrimes](../../../lean/GrossCrossings/Directional/LargePrimes.lean) | Numerical reduction at 720 under its input bounds, and Lucas proofs of both 48-digit primes. |
| [RateCutoff](../../../lean/GrossCrossings/Directional/RateCutoff.lean) | Short-axis gap, correction and uniform long-axis estimates given `RateInput`. |
| [DensityGram](../../../lean/GrossCrossings/Directional/DensityGram.lean) | Finite Gram estimate under norm, pairing and row bounds. The analytic estimates on zeros are not formalized. |
| [Doubling](../../../lean/GrossCrossings/Directional/Doubling.lean) | Main term and combined error on successive intervals when the index at least doubles, given the endpoint bounds. |
| [Reciprocal](../../../lean/GrossCrossings/Directional/Reciprocal.lean) | Convergence precisely for real $s\ge1$ under two counting estimates. |
| [FejerPower](../../../lean/GrossCrossings/Directional/FejerPower.lean), [FejerBound](../../../lean/GrossCrossings/Directional/FejerBound.lean), [FejerInfinite](../../../lean/GrossCrossings/Directional/FejerInfinite.lean), [DHNumeric](../../../lean/GrossCrossings/Directional/DHNumeric.lean) | Radial estimate through summable power sums, then [zero repulsion](repulsion.md) given the mass and positivity estimates. |
| [CountInterval](../../../lean/GrossCrossings/Directional/CountInterval.lean), [GapTransfer](../../../lean/GrossCrossings/Directional/GapTransfer.lean) | Interpolation for the [logarithmic count](all-primes.md) under growth hypotheses and bounds for the real-zero term under stated zero conditions. |
| [PlanePigeonhole](../../../lean/GrossCrossings/Directional/PlanePigeonhole.lean), [IsometricCounts](../../../lean/GrossCrossings/Directional/IsometricCounts.lean) | Reduced-plane pigeonhole from class-count inputs, invariance of primitive counts under unimodular isometries. |
| [AxisObstruction](../../../lean/GrossCrossings/Directional/AxisObstruction.lean), [AxisWitnessBridge](../../../lean/GrossCrossings/Directional/AxisWitnessBridge.lean), [OffPlane](../../../lean/GrossCrossings/Directional/OffPlane.lean) | Quadratic obstruction from the polar determinant, passage from primitive counts to axis witnesses and off-plane vectors. [Geometric hypotheses](../limits/README.md#scope-of-verification). |
| [ProgressionLocal](../../../lean/GrossCrossings/Directional/ProgressionLocal.lean) | Step divisibility, common quadratic signs and sign changes used on prime progressions. |
| [GeometryShape](../../../lean/GrossCrossings/Directional/GeometryShape.lean) | Combined limit theorem from class and geometric inputs stated [here](../limits/README.md#scope-of-verification). |
| [PairTail](../../../lean/GrossCrossings/Directional/PairTail.lean) | A delayed excess forces a small common minimum or a common plane with bounded determinant, given the projection data and three-norm rigidity. |
| [WindowCrossing](../../../lean/GrossCrossings/Directional/WindowCrossing.lean) | The discrete intermediate-value argument for the endpoint ratios given one-sided step bounds, a divergent denominator and values on either side. |

In particular the identification of the arithmetic event list, the
equidistribution step and weak convergence of the empirical measures
are outside the formalization. These checks are internal and do not
constitute an external referee report.
