# What survives the shift average?

**The proposed sufficient bound fails.** For a fixed box and smooth
test, the nonzero shifts in [(G)](gap-covariance-v21.md#1-one-condition)
are too large for every $5/6\le\beta\le6/7$. We also identify the
limiting distribution of the **comparison mean** at a separate
partner threshold. The [prime problem](joint-v21.md) remains open.

The two thresholds use different variables. In the prime problem
$h\asymp R^{-\beta}$, $\beta=3\alpha$, $H=Rh$ and the predicted
prime exponent $\alpha=2/7$ corresponds to $\beta=6/7$.
At that fixed $\beta$ we also vary the partner window
$X\asymp R^{1+\eta}$. The comparison changes at $\eta=1/7$.

## The obstruction

Two ways of ordering the same ternary matrix can share exactly one
diagonal entry and still have different leading minors. That family
forces a large positive signed sum on a small set of pairs. Squaring
the moving sums separately for each pair magnifies its effect.

| Quantity | Result | Where to check |
|---|---|---|
| Full shift sum $\mathcal V_J/J$ in (G) | $\gtrsim R^{4-4\beta}$ for $5/6\le\beta\le6/7$ on the stated example, versus the proposed $O(R^{9-10\beta-\delta})$ | [Proof for every permitted cutoff](obstruction-v22.md) |
| Full signed sum over different minors, (8) | Bounded below by a positive constant at $\beta=6/7$ for a fixed test | [Endpoint argument](harmonics-v22.md) |
| Signed permutations alone | Their contribution to (8) has scale $Th$ in that box, compared with $(Th)^2$ for the target, where $T=H^2R\sqrt h$ | [Extraction](harmonics-v22.md#3-extracting-the-permutation-contribution) and [coefficient](radius-v22.md) |
| Nonzero shifts from permutations alone | Sharp exponents $4-4\beta$ for the old grouping near the endpoint and $3-3\beta$ for the weighted grouping | [Upper and lower bounds](sharp-shift-v22.md) |

Here $\lesssim,\gtrsim$ allow losses $R^{o(1)}$. At $\beta=5/6$
the exponents of the full shift lower bound and the proposed bound
before its saving coincide. Every fixed power saving is excluded.
Yet $1/(Th)$ tends to zero by a power for every fixed $\beta<6/7$.
The old sufficient condition can therefore fail inside the interval
without refuting the predicted exponent.

In fact [almost every pair in the selected family](localized-v22.md)
has a positive signed contribution of the indicated scale. Keeping a
positive fraction of these pairs suffices for the obstruction. This
also explains why matching a diagonal in the opposite position matters.

## Which terms can be deleted?

**Before taking moving averages**, write
$$
 W(\theta)=\min_{q\in\mathbb Z_{\ge1},\,c\in\mathbb Z}
 \max(q,BH|q\theta-c|),\qquad B=R^2h.
$$
In the original distinct-minor sum one can drop every pair with
$\min(W(\theta),W(\theta'))\le H^{3/2-\epsilon}$ at relative cost
$\lesssim H^{-4\epsilon}$ for fixed $0<\epsilon<1/2$ by
[the estimate including bands below $H$](deep-arcs-v22.md#5-bands-below-h). This is
an absolute bound. The proof starts with
[averaging over two arithmetic progressions](arcs-v22.md),
[counts partners at a fixed denominator](wide-arcs-v22.md#4-counting-partners-at-fixed-denominator),
then [separates the coprime part of the finite Gaussian sum](deep-arcs-v22.md).
Only the complementary pairs need a new cancellation estimate.

There are separate bounds for [equal characteristic polynomials
with a short edge difference or a square discriminant](edge-v22.md)
and for [rational orthogonal changes with perpendicular omitted
directions](rational-v22.md). These concern vector tuples admitting
the indicated completions. A frequency cutoff and a restriction on
tuples act on different sums. The estimates are given separately.

The [weighted alternative (Gw)](shift-v22.md#1-weighted-reduction)
retains both phases, groups reduced denominators by the integer
gap $DE\,\xi$ and gives extra weight to matching diagonals.
For $4/7\le\beta<6/7$, one can remove the signed permutations in
either direction of this criterion. Two further reductions hold.

1. After removing the permutations, the [degenerate quadratic slices](line-v22.md)
   contribute at most $R^{-1/28+o(1)}$ to (8) divided by $(Th)^2$.
   The estimate concerns pairs admitting the specified local completions.
2. [Counting on arithmetic progressions](progression-v22.md) gives
   $\sum_{i,p}|Y_i(p)|^2\lesssim H^{3/2} T^2$, also for the
   permutation residual. For $J=\lceil R^{-1/4000}X/H^2\rceil$
   with $X=R/h$, any set of at most
   $R^{(1-\beta)/2-1/4000-\epsilon}$ shifts per pair can be discarded
   with a power saving. The [degree bound](sharpen-v22.md#5-sparse-sets-of-shifts)
   also permits reciprocal labels. The proof uses
   [the finite Gauss sum](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
   and [the phase along a progression](off-diagonal-v22.md#1-a-linear-phase-in-the-block-entry).

The unrestricted weighted sum over the remaining shifts is open.
At $\beta=6/7$ the positive lower bound for (8) precludes the full
weighted saving as well. The objective for the prime exponent is the
[one-sided aggregate (9)](diagonal-v20.md#6-what-remains) **below**
the endpoint. [The literature comparison and reciprocal moments](sources-v22.md)
explain why a saving on individual expanded terms need not help
after summing the dual vectors.

## What happens at the partner threshold?

The [comparison mean law](law-v22.md) is an explicit product of
independent prime factors under the source energy weights. It has
support $[0,1]$ after normalization and no atoms. The
[dimension and approximation results](singular-v22.md) are applications
of existing general criteria. This supplies another proof that the
relative discrepancy stays away from zero at every fixed critical width.
The critical distribution of the actual integer partner count is unknown.
The [finite mean-square bound](formal-v22.md#the-scale-at-the-transition)
exhibits the parameter $S_0\asymp R^{\eta-1/7}$ that controls the
error above this threshold.

## Reproduction

Read [the Lean guide](formal-v22.md) for theorem statements and
remaining hypotheses. From the repository root, using only the Python
standard library, run

~~~sh
python -B -I paper/gross-minima/check_shift_v22.py
python -B -I paper/gross-minima/check_phase_v22.py
python -B -I paper/gross-minima/check_law_v22.py
python -B -I paper/gross-minima/check_tail_v22.py
python -B -I paper/gross-minima/check_arc_v22.py
~~~

The first script compares [two calculations of the gaps](check-shift-v22.md).
The second checks the completed phase and its period over the rationals
in 5,760 cases. It includes an incorrect expression as a negative control.
The third exhausts the residue triples modulo 105, checks moments of
orders zero through five and tests the arithmetic expansion in 14
box and modulus combinations. The fourth checks both ranges of
Möbius divisors on four composite grids and twenty cutoffs.
The fifth checks the Chinese remainder decomposition and the
support of finite Gaussian sums with exact integer arithmetic.
These finite checks test identities
used in the proofs. They do not test an asymptotic exponent.
