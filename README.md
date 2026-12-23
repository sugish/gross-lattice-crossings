<a name="primitive-representation-counts-of-gross-lattices-cross-at-linear-norm"></a>

# Supersingular elliptic curves and Gross lattices

Through what degree must we count geometric endomorphisms to identify a supersingular elliptic curve up to Frobenius? The classical modular-curve bound is $g(X_0(p))=p/12+O(1)$. The recognition paper proves that $\lfloor(p+4)/15\rfloor$ degrees always suffice. This bound is attained for every prime congruent to 11 or 14 modulo 15, two classes comprising one quarter of the primes in relative natural density. [Read the recognition paper (PDF), Theorem 1.1 on page 1](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.pdf)

In characteristic 59 the curves with $j=48$ and $j=28$ have identical counts through degree 3. Degree 4 separates them with **eight** endomorphisms on the first curve and **six** on the second. [The two degree sequences](#recognition-from-endomorphism-counts)

**How long can one Gross lattice wait to pull ahead?** In characteristic 4099 the two types of minimum 23 first lead at norms **715** and **1431**. The second value attains the sharp bound in the [new directional draft](paper/directional/directional.pdf).

**Can a fixed arithmetic choice of points preserve the $2/e$ transition?**
The [simultaneous selection theorem](paper/directional/pairs/three-selection.md)
gives a sharp sample-size condition for matching the perfect-score profile.
A [local rule](paper/directional/pairs/three-phase.md) uses one Gram matrix.
Choosing the [shortest axis](paper/directional/pairs/three-axis.md) instead
destroys the transition.

## Research questions

| Question | Result in the manuscript | Reproduce | Version to cite |
|---|---|---|---|
| What is the worst first excess in a prescribed direction? | Both signs occur by $\lfloor(8p+121)/23\rfloor$. The optimal asymptotic upper coefficient is $8/23$. | [Two finite checks and the nine short-axis candidates](paper/directional/CHECKS.md) | [Directional draft, 16 December 2026](paper/directional/directional.pdf) |
| How many degrees identify a curve up to Frobenius? | The sharp uniform cutoff is $\lfloor(p+4)/15\rfloor$. [Theorem 1.1 (PDF, p. 1)](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.pdf) | [Independent checks of the $24p$ lemma, the 16 forms and all finite pairs](paper/recognition/independent-audit/README.md) · [Original certificate](paper/recognition/README.md#reproduce-the-numerical-proof) | [Zenodo DOI 10.5281/zenodo.24745055](https://doi.org/10.5281/zenodo.24745055) · [Fixed manuscript, theorem statement (TeX)](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L52-L68) |
| When does each of two distinct maximal-order types first have more primitive Gross vectors than the other? | Both directions occur by norm $400p$. [Theorem 5.3](https://github.com/sugish/gross-lattice-crossings/blob/f144e1d83e03f86ba32c806b60e789fe2c42932b/paper/linear.tex#L149-L157) | [Crossing examples](examples/README.md) · [Lean scope](lean/README.md) | [Zenodo DOI 10.5281/zenodo.24745122](https://doi.org/10.5281/zenodo.24745122) · [Revised crossing paper](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf) |
| How large can the least absolute discriminant of a CM lift with maximal quadratic order be? | For the worst such minimum $M(p)$ in characteristic $p$, the upper and lower limits of $M(p)/p$ over primes are $3/8$ and $0$. | [Two finite checks](paper/fundamental-cm/draft.md#finite-verification-and-review) | [Least-discriminant draft](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/fundamental-cm/draft.md) |
| How many CM discriminants must be tested together to decide if they all share a reduction? | Take distinct negative fundamental discriminants of absolute value below $p$, with $p>3$ inert in each field. Test all subfamilies of size at most five for a geometric root, or at most four for a prime-field root. Both bounds are sharp. | [Why four can fail for a geometric root ($p=379$)](paper/cm-reductions/README.md#geometric-roots-at-379) · [Why three can fail for a prime-field root ($p=1811$)](paper/cm-reductions/README.md#prime-field-roots-at-1811) | [Common-reductions draft](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/cm-reductions/common-cm-helly.pdf) |

The CM programme asks which curves can admit several prescribed imaginary quadratic orders in their endomorphism rings. In characteristic 137, any two of the Hilbert class polynomials for $-47,-111,-131$ share a root outside $\mathbb F_{137}$. The only root common to all three is $j=22$, in the prime field. [Reproduce the factors](paper/cm-reductions/README.md#an-example-in-characteristic-137) · [CM research catalogue](paper/cm-reductions/README.md)

## Recognition from endomorphism counts

Endomorphisms over $\overline{\mathbb F}_p$ are counted individually in each positive degree. Goren and Love showed that the full sequence determines the orbit of $j$ under $j\mapsto j^p$. For distinct orbits the difference of the two theta series is a nonzero weight-two cusp form. Ogg's result on the cusp at infinity bounds its first nonzero coefficient by the genus $g(X_0(p))$. The paper uses the geometry of two maximal quaternion orders to obtain the smaller asymptotic coefficient $1/15$ and to classify all primes of equality. [Goren–Love, Theorem 1.3](https://doi.org/10.4153/S0008414X24000592) · [Ogg on the cusps of $X_0(p)$](https://doi.org/10.1215/ijm/1256048830) · [Recognition paper and verification guide](paper/recognition/README.md)

**Degree 4 in characteristic 59.** The two curves below have the same counts in degrees 1 through 3. The two extra endomorphisms for $j=48$ in degree 4 have trace zero. [Calculation of the degree counts](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L198-L219)

| $j$ | Degree 1 | Degree 2 | Degree 3 | Degree 4 |
|---|---:|---:|---:|---:|
| 48 | 2 | 0 | 0 | 8 |
| 28 | 2 | 0 | 0 | 6 |

The proof links the two papers. If $h$ is the first norm where the primitive counts of two Gross lattices differ, the first differing endomorphism degree is exactly $\lceil h/4\rceil$. For the pair above, $h=16$. The large-prime proof uses a classification of common short vectors. At the primes below 4096 the finite certificate compares all 3,114,181 unordered pairs of types. [Proof of the degree bound](paper/recognition/sharp-recognition.tex) · [Per-prime data](paper/recognition/primes.csv)

## Typical pairs and rare large delays

**One delay is exactly 25 times the other.** Choose uniformly among
unordered pairs that still agree below $p/6$. Measure the two first
leads from $p/6$. In the limit over primes, the longer delay is exactly
25 times the shorter with probability $\arcsin\sqrt{3/5}/(2\pi)$,
about **14.10%**. This is the only atom of the ratio law.
[The proof and an example](paper/directional/pairs/ratio25.md)
· [Why the plane carries a marking modulo 12](paper/directional/pairs/marked-planes.md)
· [Lean scope and integer checks](paper/directional/pairs/CHECKS.md)

**Beyond 25.** For a common plane of determinant $40p$ and
second squared minimum below $p/10$, the delays from $p/10$ have two exact ratios of positive
limiting probability. They are **81** (4.4620%) and **49/9** (5.3415%).
[All layers with $k$ twice an odd prime](paper/directional/pairs/layer-atoms.md)
· [The sharp gap below 25](paper/directional/pairs/edge25.md)
· [Why average and typical masses differ, with checks and Lean scope](paper/directional/pairs/marked-results.md)
· [Which four completions arrive first? Results, proofs and finite checks](paper/directional/pairs/research-guide.md)
· [The critical factorial moment and the shape of a cluster](paper/directional/pairs/poisson-fiber-law.md)
· [Two transitions in the shortest length, with Lean proofs and their assumptions](paper/directional/pairs/poisson-window-shape.md)
· [Selected primes and the spacing of the two transitions](paper/directional/pairs/poisson-progression-fiber.md)
· [Why one more hit changes the probability at powers of two](paper/directional/pairs/dyadic-verification.md)
· [When many signed sums hit one ball, a threshold in every fixed dimension and a planar Lean proof](paper/directional/pairs/concentration-guide.md)
· [The 3D moment threshold at $2/e$, its critical window and what transfers to Gross lattices](paper/directional/pairs/three-guide.md)
· [What Lean proves and what the arithmetic transfer still needs](paper/directional/pairs/window-verification.md)
· [Eight prime factors in prescribed classes and the remaining prime-value problem](paper/directional/pairs/prime-values-status-v09.md)

**Can the ratio exceed 25?** For $p>647$ this happens for exactly
one pair when $p\equiv41\bmod48$, and for none otherwise. Its ratio
is **49**. Over all primes the record is **175**, at $p=281$.
[Sharp bounds, examples and proofs](paper/directional/pairs/ratio-extremes.md)

**The largest delay over all pairs.** How often is the largest first
excess close to $p/6$? For the Gross lattices of integral trace-basis
orders, [the exact lower tail](tail-lean/identification.md) is determined
by four prime counts modulo 24 and one correction. The Lean proof starts
from signed primitive lattice counts, verifies every short-axis score,
and identifies the limiting probability including its atoms.
The same law holds for **all maximal orders in one rational quaternion
algebra per sufficiently large prime**, ramified exactly at $p$ and
infinity. [The choice of algebra](tail-lean/ramified.md) works for
every cutoff. For a family specified in advance, the
[combined Lean 4.38 proof](global-lean/) derives rational isomorphism
from dimension, center and finite ramification. It checks the exact
cutoff, the spectrum and both limiting extrema. The prime-counting
transfer uses a separate Lean 4.35 build.
[Oscillation theorem](tail-lean/LawActual.lean) · [Reproduction](tail-lean/README.md)

**Inside one atom.** Once the winning slope $s$ is fixed in one of
the five infinite families, what is the distribution of $B(p)-sp$?
The largest of the competing lifts produces a piecewise constant
density for the scaled square root in two families.
[All five laws](paper/directional/spectrum/atom-offsets.md)
· [Moving the slope with the prime range](paper/directional/spectrum/moving-offsets.md)
· [Verification](paper/directional/spectrum/CHECKS.md)

What if the two types are chosen uniformly at random? The characteristic
scale for the two first excesses is $(2p)^{2/3}$. Rare pairs sharing a
plane change the behavior at moment order $9/2$. The fourth moment of
a normalized first excess converges and the fifth grows as $p^{1/6+o(1)}$.
[Statement and proofs](paper/directional/pairs/) · [Four and eight types
sharing a plane](paper/directional/pairs/many-completions.md)
· [Lean and numerical verification](paper/directional/pairs/CHECKS.md)

When the two minima differ, the **largest** first excess has a third
scale. It is asymptotic to $\sqrt{64/(13\sqrt3)}\,p^{3/4}$ through the
primes. [The unequal-minimum theorem](paper/directional/pairs/unequal.md)
· [A pair with minima 71 and 67](paper/directional/pairs/unequal-examples.md)
· [Verification](paper/directional/pairs/CHECKS.md#unequal-minima)

For almost all primes, the error in this asymptotic is controlled by
[two neighboring primes](paper/directional/pairs/delay-window.md).
After normalization, the error has an exponential limiting distribution
if and only if the same holds for consecutive prime gaps.
[The equivalence and its open ends](paper/directional/pairs/gap-inversion.md)

The two maxima interact. Along any primes where the unrestricted
ratio tends to $1/6$, the lower bound for the normalized deficit
increases by a factor of $29/8$. [The two limits at the same primes](paper/directional/pairs/unequal-parity.md)
· [Classification by slope](paper/directional/pairs/slope-fibres.md)
· [The exact upper curve and its equality condition](paper/directional/pairs/unequal-third.md)

[Going below the transition](paper/directional/pairs/delay-amplified.md)
gives a simultaneous result without a prime-values conjecture.
For $C=\sqrt{64/(13\sqrt3)}$ and every allowed slope $s$ there are primes with $B(p)/p\to s$
and $(Cp^{3/4}-U(p))/p^{7/12}\to0$ simultaneously. At any fixed
positive multiple of $P^{7/12}$, the count in $(P,2P]$ is of order
$P^{23/24}/(\log P)^2$ before imposing a slope restriction.

[A sieve with two bilinear ranges](paper/directional/pairs/strip-beyond-primes.md)
gives $\Delta(p)=Cp^{3/4}-U(p)\le cP^{0.5749875}$ for
$\gg_{c,Q} P^{0.92495}/(\log P)^3$ distinct primes in every sufficiently
large block $(P,2P]$, for each fixed $c>0$ and reduced class modulo $Q$.
The [same primes can approach any compatible slope](paper/directional/pairs/strip-slope.md).
The optimal coefficient at scale $\sqrt p$ is still open.
[The rounding estimate](paper/directional/pairs/strip-typei-nonzero.md)
now reaches exponent $0.376$. A [balanced product estimate](paper/directional/pairs/strip-balanced.md)
would suffice to reach the square-root coefficient. It would even
suffice to bound [one signed sum from below](paper/directional/pairs/strip-balanced.md#the-remaining-one-sided-question)
on an unbounded sequence of scales. This test reduces to
[an explicit congruence sum](paper/directional/pairs/strip-balanced-characters.md#5-a-test-using-only-congruences)
with $\operatorname{cond}(\chi^2)>P^{0.3745}$ after
[averaging over short intervals](paper/directional/pairs/strip-character-shift.md).
[Grouping the remaining characters](paper/directional/pairs/high-conductors.md)
removes structured families and selected dual frequencies together.
[Correlations between different rows](paper/directional/pairs/CHECKS.md#correlations-between-rows)
reduce, for $U\le P^{0.404}$ with the shorter factor shared and
the refined row choice, to coprime moduli and at most one common
neighbour in the actual inputs.
[A two-way split](paper/directional/pairs/cross-count-local.md#5-removing-all-same-row-terms-after-a-split)
removes the same-row contributions even at balance.
In a [separate test on composite pairs](paper/directional/pairs/CHECKS.md#cancellation-in-the-cofactor-comparison),
a product of Jacobi symbols gives cancellation across rows for a
smooth upper bound. [At fixed rounding width](paper/directional/pairs/CHECKS.md#fixed-widths-and-the-liminf)
the normalized pair sum has order one. The constant needed as the
width shrinks is still unknown.
[The current lower bound](paper/directional/pairs/cross-right.md)
for the signed sum is $-12.8111 B_P$. The
[effect of ties](paper/directional/pairs/CHECKS.md#which-signed-sum-is-bounded)
matters when comparing it with a modified sum.
The one-sided target $-0.925 B_P$ and the upper bounds in the
[alternative tests using only composites](paper/directional/pairs/CHECKS.md#tests-using-only-composites)
are still open.
[Why a missing band matters](paper/directional/pairs/strip-least-switch.md)
explains how all the prime mass could escape the divisor tests
in a comparison sequence. We also determine the [lower](paper/directional/pairs/strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
and [upper](paper/directional/pairs/strip-balanced-upper.md) constants
in a region of the Ford–Maynard sieve problem.
[Verification guide](paper/directional/pairs/CHECKS.md#primes-below-the-transition)

[When the two maxima compete](paper/directional/pairs/delay-residue23.md)
the exact equality $23B(p)=8p+121$ rules out the first two curves for
$U(p)$. For sufficiently large such primes the normalized fourth term
exceeds $245/156$, a loss of $4/3$ relative to the first candidate.
Attaining the integer floor alone still allows
$37/156$ in the local test. [Lean checks the exclusion](lean/GrossCrossings/Directional/DelayResidue23.lean).

[What survives without Hypothesis H?](paper/directional/pairs/unequal.md#how-close-can-we-get-without-a-prime-values-hypothesis)
Reaching the cubic coefficient $11/6$ is equivalent to finding primes
early in a specific family of progressions. This infinitude remains open.
[Allowing almost-prime discriminants](paper/directional/pairs/delay-cubic-attainment.md)
gives actual pairs with a prime index, at most nine prime factors for the
cubic coefficient and at most twelve for each fourth coefficient.
[Averaging over prime indices](paper/directional/pairs/strip-cubic.md)
lowers nine to eight for the cubic coefficient. The [square-root
construction](paper/directional/pairs/strip-quadratic.md) gives at most
three factors with a smaller error in either class modulo four.
[A quadratic bias](paper/directional/pairs/delay-signs.md) distinguishes
two opposite sign patterns among the constructed almost primes.
For prime discriminants the sign count is an upper bound.
[Six complete shell counts](paper/directional/pairs/sieve-shells.md)
illustrate the difference between prime and composite discriminants.

How often do both extremes occur together? The [relative count](paper/directional/pairs/joint-windows.md)
holds in every sufficiently large dyadic block. With a cutoff fixed
within each block, even the [full distribution comparison](paper/directional/pairs/regular-blocks.md)
survives selection near $1/6$. For moving cutoffs,
[two sparse samples recover the gap question](paper/directional/pairs/moving-law.md).
The [joint cluster set](paper/directional/pairs/elementary-clusters.md)
is the entire closed first quadrant. A periodic covering gives $P^{1-o(1)}$
primes in each fixed open rectangle there in every large block $(P,2P]$.
The stronger [positive relative frequency](paper/directional/pairs/joint-clusters.md)
uses a separate large-gap theorem.

The [short-interval estimate](paper/directional/pairs/simultaneous-all.md#extensions-beyond-eighth-powers)
also applies outside the lattice problem. Averaging prime counts in a
quadratic coset of a smooth modulus allows lengths $P^{11/21+\epsilon}$
at eighth powers of primes and $P^{1/5+\epsilon}$ for sufficiently
dispersed real centers. [Scope of the Lean checks](paper/directional/pairs/CHECKS.md#short-intervals)

## The general upper bound

### What happens at the other end of the range?

The [limit notes](paper/directional/limits/) give $\liminf B(p)/p=1/6$ and
infinitely many distinct cluster values $1/6+25/(6D)$, one for each prime
$D>300$ congruent to 23 modulo 24. An explicit progression realizes each
value. For instance $D=311$ gives a sequence with $B(p)=(56p+25)/311$.
A [case split modulo 31](paper/directional/limits/matrix.md#an-effective-alternative-at-31)
gives $p<6B(p)$ for all primes $p\ge1\,468\,408$. Lean proves
[the lower limit $1/6$ for all maximal orders](paper/directional/limits/ramified.md)
in one rational quaternion algebra per large prime, including the verification
of its ramification at $p$ and infinity. The [trace-basis model](paper/directional/limits/matrix.md#nonconjugate-orders)
also gives the unique accumulation point of the limit set. [Reproduce the checks](paper/directional/limits/CHECKS.md)

The [full distribution](paper/directional/spectrum/) has **39 values at
or above $7/40$ and five infinite families below**. Its only accumulation
point is $1/6$. In particular, $B(p)>p/4$ for a proportion $247/256$
of the primes in the limit. [Exact weights](paper/directional/spectrum/atoms.csv)
· [Pair counts](paper/directional/spectrum/correction.md)
· [Proofs and verification scope](paper/directional/spectrum/CHECKS.md)

**Approaching the lower limit.** For every fixed $C>0$ there are
$X^{1-o(1)}$ primes in $(X,2X]$ with $B(p)/p-1/6<C/\log p$
as $X$ tends to infinity. Their reciprocals
have finite sum. [Unconditional counting theorem](paper/directional/spectrum/windows.md)
· [All intervals and real zeros](paper/directional/spectrum/all-primes.md)
· [Fixed half-planes](paper/directional/spectrum/half-planes.md)
· [Exact test at a large prime](paper/directional/spectrum/effective.md)

### Sharp directional bound

For each ordered pair of distinct maximal-order types take the first norm at which the left Gross lattice has more primitive vectors. Write $B(p)$ for the largest of these norms, or zero if there is only one type. The [new draft](paper/directional/) gives

$$
B(p)\le\left\lfloor\frac{8p+121}{23}\right\rfloor,\qquad
\limsup_{p\to\infty} B(p)/p=8/23 .
$$

Equality in the rounded bound holds precisely for primes $p>5$ congruent to 5 or 22 modulo 23. The large-prime argument compares three basis norms and classifies the short axes. It gives the limsup without computation. The all-prime bound also uses a finite certificate for 6,228,362 ordered pairs. This draft is separate from the recognition paper and the earlier $400p$ paper. For primes $p\ge138240$, [Lean verifies the sharp bound, both equality classes and the upper limit](paper/directional/limits/matrix.md#two-unconditional-conclusions-in-the-matrix-model) in the matrix model. The identification with maximal orders is on paper.

[Theorem and geometric argument](paper/directional/directional.tex) · [Short axes](paper/directional/short.tex) · [Per-prime results](paper/directional/by-prime.csv) · [Reproduce](paper/directional/CHECKS.md)

### Earlier Fourier bound and relation to earlier work

Chevyrev and Galbraith gave a linear bound for a prescribed direction under a successive-minima hypothesis. Fung and Kane proved eventual occurrence of both signs for every pair. The crossing paper gives an explicit uniform bound of $400p$ for all pairs. It also constructs infinitely many pairs with equal counts at every norm below $4p/15$, showing that a linear search range is necessary. [Chevyrev–Galbraith, §5](https://arxiv.org/html/1301.6875#S5) · [Fung–Kane, §3](https://arxiv.org/html/1511.02082#S3) · [Comparison with general sign-change bounds](paper/prior.tex)

### The first crossings, verified in Lean

**Norms 16 and 19 in characteristic 59.** Types 5 and 6 tie through norm 15. The difference in primitive vector counts (type 5 minus type 6) is $+2$ at norm 16 and first becomes negative at 19, where it is $-2$. Both vectors $v$ and $-v$ count. [Type labels and exact counts](examples/README.md)

![First differences for the two Gross lattices at p = 59, positive at norm 16 and negative at norm 19.](figures/first-crossings-p59.png)

For $p\ge59$, Proposition 6.1 constructs a pair with common minimum 15 in each progression below. Lean checks the first crossings of these explicit families, their realization by maximal orders and the linear lower bound. [Explicit orders and first crossings](lean/GrossCrossings/Proposition61.lean) · [Local classification](lean/GrossCrossings/LocalClassification.lean) · [Lower bound](lean/GrossCrossings/LinearLowerBound.lean)

| $p\bmod 15$ | First norm with positive difference | First norm with negative difference |
|---|---|---|
| 14 | $(4p+4)/15$ | $(4p+49)/15$ |
| 11 | $(4p+1)/15$ | $(4p+16)/15$ |

<a name="how-the-proof-works"></a>

### How the earlier Fourier proof works

The proof applies the same radial weight to both lattices. Its Fourier transform vanishes along a shortest line in each dual lattice. Lemma 5.1 bounds the contribution from the remaining dual points. The construction of the weight and the uniform Fourier estimate are proved on paper. [Linear bound](paper/linear.tex) · [Second derivation of the dual estimate](paper/proof-review.md)

### The amplification step, verified in Lean

With a sufficiently short common represented norm, Lemma 5.2 turns one ordinary count difference into many differences of the same sign. Lean verifies the amplification lemma under its arithmetic hypotheses and the final deduction of the primitive signs from the stated inputs, including the common-weight estimate. [Precise hypotheses and Lean proofs](lean/README.md) · [Fixed Lean deduction](https://github.com/sugish/gross-lattice-crossings/blob/e725329e9330b719a372f23501d5ba1f95af68df/lean/GrossCrossings/AllPairsReduction.lean#L185-L196)

## Check the examples

From the repository root, Python 3.9 or later reproduces the primitive crossing tables for seven primes.

~~~sh
python examples/crossings.py --check
python examples/extended_slow_pairs.py --check
~~~

For the recognition theorem, run the numerical proof and the independent four-variable enumeration with Python 3.10 or later. The first command writes a fresh table in the current directory. [Recognition checks, independent CM data and PDF build](paper/recognition/README.md) · [Crossing examples and data](examples/README.md)

~~~sh
cd paper/recognition
python verify.py --csv reproduced.csv
python crosscheck.py --compare-csv reproduced.csv
~~~

## Review and citation

GitHub’s **Cite this repository** button shows the crossing paper. To cite either paper in LaTeX, use `sugishita2026crossings` for primitive representation counts or `sugishita2026recognition` for the endomorphism degree bound. [BibTeX for both papers](CITATIONS.bib)

For curve recognition, cite Hiroki Sugishita, [*A sharp degree bound for recognizing supersingular elliptic curves from endomorphism counts*](https://doi.org/10.5281/zenodo.24745055), November 30, 2026. For crossings, cite [*Primitive representation counts of Gross lattices cross at linear norm*](https://doi.org/10.5281/zenodo.24745122), revised November 30, 2026. Release v1.1.0 contains the earlier $1369p$ bound. [Fixed recognition paper](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.pdf) · [Fixed $400p$ crossing paper](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf)

The manuscripts and checks were developed with AI assistance. Independent expert review is open.

- **Recognition.** Lemma 3.1 asserts that for $p>5$ an isometric saturated plane in the Gross lattices of two distinct maximal-order types has Gram determinant at least $24p$. Does the local endpoint argument exclude each index from 2 through 5? A reference giving the sharp coefficient $1/15$ for these individual degree counts would also be welcome. [Lemma 3.1 and its proof](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L225-L322) · [Comparison with earlier bounds](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L78-L103)
- **Crossings.** Do the second successive minimum and the lattice-point estimate in Lemma 5.1 give the claimed uniform error for both dual lattices? [Lemma 5.1](https://github.com/sugish/gross-lattice-crossings/blob/3a03193a9886278cebdd6ae57e475ce8fe8bed55/paper/linear.tex#L22-L89) · [Crossing literature comparison](paper/prior-work-check.md)

[Report a correction or reference](https://github.com/sugish/gross-lattice-crossings/issues)

<a name="日本語の概要"></a>

## Japanese summary

**四元数環を先に指定する場合。** 実ハミルトン四元数環の有理部分代数について、次元4、中心が有理数体、有限素点での分岐が $p$ だけという条件から、[有理同型と最大値の一致](global-lean/)を導きました。下極限 $1/6$ と上極限 $8/23$ まで同じLean環境で検証しています。

**25倍を超える例外。** $p>647$ では $p\equiv41\pmod{48}$ のときだけ1組あり、比は49です。小素数を含む[全体の最大値は175](paper/directional/pairs/ratio-extremes.md)で、$p=281$ の1組だけが達成します。

**81倍と $49/9$ 倍。** 共通平面の行列式が $40p$ で第2最小ノルムが $p/10$ より小さい層では、$p/10$ からの遅れの比がちょうど81倍になる極限確率は約4.46%、$49/9$ 倍は約5.34%です。[各段階の結果と検算範囲](paper/directional/pairs/marked-results.md)

**二つの遅れの比。** $p/6$ 未満で原始表現数が一致するペアを一様に選び、両方向の初回の差までの遅れを $p/6$ から測ります。片方がもう片方のちょうど25倍になる割合は、素数を大きくすると[約14.10%](paper/directional/pairs/ratio25.md) に収束します。全ペアでの最大値については、[同じ傾きに属する素数の間で残る差の分布](paper/directional/spectrum/atom-offsets.md)も求めました。

**最小ノルムが異なる場合**　初回差の最大値は $\sqrt{64/(13\sqrt3)}\,p^{3/4}$ に漸近します。したがって、十分大きい素数で全体の最大値を達成するペアは、必ず最小ノルムが一致します。[定理と証明](paper/directional/pairs/unequal.md) · [有限例とLeanの範囲](paper/directional/pairs/CHECKS.md#unequal-minima)

この最大値と主項の差を正規化すると、指数分布に従うという予想が、隣り合う素数の間隔についての予想と同値になります。[同値性の証明](paper/directional/pairs/gap-inversion.md)では、どちらの予想も仮定していません。

全ペアの最大値を $p$ で割った比が $1/6$ に近づくと、最小ノルムが異なるペアの最大値と主項の差を $\sqrt p$ で割った量の下極限には、通常の $29/8$ 倍の下界が成り立ちます。[下界は無条件](paper/directional/pairs/unequal-parity.md)で、両方の限界への同時到達にはシンツェルの仮説Hを用います。[仮説を外した場合](paper/directional/pairs/unequal.md#how-close-can-we-get-without-a-prime-values-hypothesis)についても、素数が必要になる条件と、素因数の個数を制限して達成できる範囲を示しました。

**下極限と集積点**　方向を指定した初回差の最大値 $B(p)$ について、$B(p)/p$ の下極限は $1/6$ です。それより大きな集積値は、$7/40$ 以上の39個と、それ未満の5つの無限系列に分類できます。$B(p)>p/4$ となる素数の割合は $247/256$ に収束します。任意の定数 $C>0$ に対し、$B(p)/p-1/6<C/\log p$ となる素数は、区間 $(X,2X]$ に $X^{1-o(1)}$ 個あり、その逆数和は収束します。[全区間での評価](paper/directional/spectrum/all-primes.md)[研究ノート](paper/directional/spectrum/) · [個数の評価](paper/directional/spectrum/windows.md) · [Leanと有限検算の範囲](paper/directional/spectrum/CHECKS.md)

**新しい方向別上界**　各順序対で左の格子が原始表現数で初めて上回るノルムの最大値を $B(p)$ とすると、$B(p)\le\lfloor(8p+121)/23\rfloor$ で、$B(p)/p$ の上極限は $8/23$ です。[行列版のLean証明](paper/directional/limits/matrix.md)では、$p\ge138240$ での鋭い上界と等号条件、上極限、無限個の集積値を検証しました。さらに、[法31での分岐](paper/directional/limits/matrix.md#an-effective-alternative-at-31)により、類数評価を使わずに下極限 $1/6$ を証明しました。[極大整環版のLean証明](paper/directional/limits/ramified.md)では、十分大きい各素数で $p$ と無限素点だけで分岐する有理四元数環を一つ構成し、その全極大整環を対象に下極限を検証しました。任意の別表示との同型には紙上の分類定理を使います。[続編の原稿](paper/directional/directional.pdf) · [再現手順](paper/directional/CHECKS.md)

**格子の統計と素数計数。** トレース基底を持つ整環型の $B(p)/p$ には素数上の極限分布があり、下端近くの確率を法24の素数計数で厳密に表せます。全297軸の有限検査と、確率の対数に由来する誤差の正負の振動までLeanで検証しました。十分大きい各素数で [$p$ と無限素点だけで分岐する四元数環を一つ選び](tail-lean/ramified.md)、その中の全極大整環について同じ極限分布を実現できます。[同定定理と仮定の範囲](tail-lean/identification.md)

**曲線の識別。** 超特異楕円曲線の代数閉包上の自己準同型を次数ごとに数え、その $j$ 不変量のフロベニウス軌道を識別します。Ogg の定理を使う一般の上界は $g(X_0(p))=p/12+O(1)$ です。この原稿では一様上界を $\lfloor(p+4)/15\rfloor$ とし、これ以上漸近係数を小さくできないことを示します。実際、素数の相対密度で $1/4$ を占める二つの剰余類 $p\equiv11,14\pmod{15}$ では常に最後の次数が必要です。$p=59$ では $j=48,28$ の個数が次数1〜3で一致し、次数4で8個と6個に分かれます。[識別論文PDF・1頁の定理1.1](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.pdf) · [有限部分の証明と検算](paper/recognition/README.md)

専門家の方に特にご検討いただきたいのは補題3.1です。$p>5$ のとき、異なる二つの極大整環型に共通する飽和平面のグラム行列式は $24p$ 以上になります。指数2から5を排除する局所的な議論へのご指摘、または次数別の自己準同型数について同じ漸近係数 $1/15$ を与える先行文献を歓迎します。[補題3.1と証明](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L225-L322)

**先行する交差論文。** 異なる二つの極大整環型の Gross 格子を比べると、原始ベクトルの個数でそれぞれが相手を初めて上回るノルムは、いずれも $400p$ 以下です。$p=59$ の例では16と19です。Lean は明示的な族の初回ノルム、増幅補題、所定の入力からの最終還元を検証し、共通の重みを用いる解析評価は論文で証明しています。[交差論文・固定版](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf) · [旧 $1369p$ 版](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.1.0) · [Lean の検証範囲](lean/README.md)

**仮説Hを使わない同時近似。** 最小ノルムの異なるペアでの最大値を $U(p)$、$C=\sqrt{64/(13\sqrt3)}$ とします。固定した既約剰余類ごとに、十分大きい各区間 $(P,2P]$ で $Cp^{3/4}-U(p)\le cP^{0.5749875}$ を満たす素数を、任意の固定した $c>0$ に対して見つけられます。同じ素数列で $B(p)/p$ をその剰余類で可能な任意の集積値に近づけられます。$\sqrt p$ の尺度で最良の定数を達成できるかは未解決です。[証明と個数](paper/directional/pairs/strip-beyond-primes.md) · [同時達成](paper/directional/pairs/strip-slope.md)

**二つの極値が近づく頻度。** 全ペアの最大値を $p$ で割った値が $1/6$ に近い素数に絞り、最小ノルムが異なるペアの最大値も上限に近づく頻度を求めました。[同時に起きる頻度](paper/directional/pairs/joint-windows.md) · [区間ごとに基準を固定したときの分布比較](paper/directional/pairs/regular-blocks.md) · [二次元の集積点](paper/directional/pairs/elementary-clusters.md)は境界を含む第1象限全体です。この結論には周期的な合同被覆で足り、[正の相対頻度](paper/directional/pairs/joint-clusters.md)には別の素数間隔定理を使います。

**典型的なペアと例外。** 異なる2型を一様に選ぶと、初回差の通常の大きさは $p^{2/3}$ 程度です。遅いペアは少数でも、正規化したモーメントの次数が $9/2$ になると平均に影響が残ります。[研究ノート](paper/directional/pairs/) · [同じ平面を持つ無限族](paper/directional/pairs/many-completions.md) · [検証範囲](paper/directional/pairs/CHECKS.md)

**最初の CM 持ち上げ。** 各曲線について、虚二次体の整数環全体による CM 持ち上げのうち、判別式の絶対値が最小のものを考えます。その最小値を標数 $p$ の全曲線で最大化した $M(p)$ について、$M(p)/p$ の上極限は $3/8$、下極限は $0$ です。[証明草稿・固定版](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/fundamental-cm/draft.md) · [検算手順](paper/fundamental-cm/draft.md#finite-verification-and-review)

**共通 CM 還元。** 識別では曲線を区別できる最初の次数を求めました。CM 還元では、指定した虚二次整環をすべて許す曲線が存在するかを問います。$p>3$ とし、絶対値が $p$ 未満の相異なる負の基本判別式を選び、対応する各虚二次体で $p$ が惰性とします。共通の幾何根は5個以下の全部分族、共通の素体上の根は4個以下の全部分族を検査すれば判定できます。標数379では4個ずつ、標数1811では3個ずつの検査がそれぞれ失敗します。[標数379の5判別式](paper/cm-reductions/README.md#geometric-roots-at-379) · [標数1811の4判別式](paper/cm-reductions/README.md#prime-field-roots-at-1811)

幾何根と素体上の根の違いは標数137で見られます。判別式 $-47,-111,-131$ のどの二つにも素体の外に共通根がありますが、三つすべてに共通するのは素体上の $j=22$ だけです。[標数137の因数分解と検算](paper/cm-reductions/small-common-root-examples.ja.md) · [日本語の研究目録](paper/cm-reductions/README.ja.md)

以上は公開研究原稿に記載した結果です。外部査読と文献上の優先権の確認は未了です。
