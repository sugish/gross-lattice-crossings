# Primitive representation counts of Gross lattices cross at linear norm

The companion paper determines the sharp degree cutoff for recognizing a supersingular elliptic curve from counts of its endomorphisms. It includes an English manuscript, the finite certificates, and independent curve-side checks. [Sharp endomorphism-degree bound](paper/recognition/README.md)

How far must we search before each of two Gross lattices wins at least once? At norm $n$, a lattice wins if it has more primitive vectors of that norm than the other lattice.

![Signed difference in primitive counts for type 5 minus type 6 at p = 59. The counts tie at norms 1–15, 17 and 18. The difference is +2 at 16 and −2 at 19.](figures/first-crossings-p59.png)

At $p=59$, types 5 and 6 tie through norm 15, where each has two primitive vectors. At 16 only type 5 has primitive vectors, and at 19 only type 6 does, giving the first differences of $+2$ and $-2$. For **every** pair of distinct maximal-order types in the quaternion algebra ramified at $p$ and infinity, the general theorem guarantees both signs by norm **$400p$**.

[Paper (PDF)](paper/gross-lattice-crossings.pdf) · [Question on Lemma 5.1](#review-and-citation) · [Lean proofs and build instructions](lean) · [Prior work and contribution](#contribution-and-relation-to-earlier-work) · [Reproduce the example](examples) · [Version 1.1.0](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.1.0)

## The first crossings, verified in Lean

The example is the $p=59$ case of Proposition 6.1. For every prime $p\ge59$ in either row below, the proposition constructs a pair of Gross lattices with common minimum 15. Write $\Delta(n)$ for the first lattice’s count minus the second’s. The same first crossings hold for both ordinary and primitive counts.

| $p\bmod 15$ | First $n$ with $\Delta(n)>0$ | First $n$ with $\Delta(n)<0$ |
|---|---|---|
| 14 | $(4p+4)/15$ | $(4p+49)/15$ |
| 11 | $(4p+1)/15$ | $(4p+16)/15$ |

The differences at these indices are $+2$ and $-2$. Before the first positive index every difference is nonpositive, and before the first negative index every difference is nonnegative. Lean proves this first for the explicit quadratic forms and then for the Gross lattices of nonconjugate maximal orders in the same rational quaternion algebra. Its completions are division algebras at $p$ and infinity and split at every other prime. Each progression gives arbitrarily large primes for which the counts agree at every $n<4p/15$. [Quadratic forms](lean/GrossCrossings/Family.lean) · [Maximal orders](lean/GrossCrossings/Proposition61.lean) · [Local classification](lean/GrossCrossings/LocalClassification.lean) · [Linear lower bound](lean/GrossCrossings/LinearLowerBound.lean)

## The amplification step, verified in Lean

Lemma 5.2 explains how one ordinary representation-count difference produces many. Suppose $p>100$ is prime and the two Gross lattices represent the same positive $d$ with $d^4\le p$, with the order-basis and discriminant hypotheses in the formal statement. If $r_L(n_0)>r_{L'}(n_0)$ for some $n_0\le6p$, then

$$
\#\{1\le n\le 7p : r_L(n)>r_{L'}(n)\}>\tfrac12\sqrt{p/d}.
$$

The proof identifies a common absolute inner product across the two lattices at the starting norm. Each contributing coset has a unique representative with the specified inner product. Opposite inner products contribute twice when nonzero and once at zero. Counting the distinct norms obtained from these representatives gives the strict inequality. [Intrinsic statement for subrings](lean/GrossCrossings/OrderSubring.lean) · [Common absolute inner product](lean/GrossCrossings/Lemma52.lean) · [Coset representatives and sign counts](lean/GrossCrossings/Lines.lean)

## The general upper bound

Let $a_L(n)$ count primitive vectors of squared length $n$ in a Gross lattice $L$, with both signs counted. For two different order types with lattices $L,L'$, there are $n_+, n_-\le 400p$ such that

$$
a_L(n_+)>a_{L'}(n_+),\qquad a_L(n_-)<a_{L'}(n_-).
$$

### Contribution and relation to earlier work

Chevyrev and Galbraith asked how far their algorithm for constructing supersingular elliptic curves must search to rule out a competing maximal order. Using Schiemann's theorem they could detect one unequal count by $6p$, with either sign. They obtained a linear bound for a prescribed sign under a condition on the successive minima and conjectured such a bound for every pair. Fung and Kane proved that both signs eventually occur. Applying the general sign-change theorem of Chen, Lau and Wang to the difference of the theta series gives a search range of $O_\varepsilon(p^{2+\varepsilon})$ for both signs. [Chevyrev–Galbraith, §§2 and 5](https://arxiv.org/html/1301.6875#S5) · [Fung–Kane, §3](https://arxiv.org/html/1511.02082#S3) · [Chen–Lau–Wang, Theorem 1](https://doi.org/10.1353/ajm.2026.a986597) · [Derivation for primitive counts](paper/prior.tex)

This preprint gives an explicit search range of $400p$ for every pair. The proof combines a spherical average adapted to both dual lattices with a congruence that propagates a discrepancy when the lattices share a small minimum. The two families above show why the scale matters for computation. For arbitrarily large $p$ all counts agree below $4p/15$, so no uniform search cutoff of order $o(p)$ can work. The bounds leave a gap between $4/15$ and $400$ for the asymptotic constant. [Upper bound](paper/linear.tex) · [Exact first crossings](paper/family.tex)

The revised paper proves Theorem 5.3 with cutoff $400p$. The Lean development verifies the amplification step and the deduction of both primitive signs from the arithmetic inputs and the revised estimate for a common shell weight. The construction of that weight and the uniform Fourier bound for the two dual lattices are paper proofs. [Scope and hypotheses of the Lean theorems](lean/README.md)

A second derivation sums the dual error by integrating a lattice-point count, checks finite determination by a modular-form vanishing bound, and follows each possible pair of minima through the final argument. [Proof review of Lemma 5.1 and Theorem 5.3](paper/proof-review.md) · [Literature check on a prescribed sign](paper/prior-work-check.md)

The complete type lists now cover seven primes. At $p=59,71$ the longest search occurs for the displayed family with common minimum 15. At $p=89,97$ the two maximizing lattices have different minima, 19 and 23. Each lattice has two primitive vectors of norm 23, so their counts still tie there. The opposite sign first appears at 31 and 39, respectively. [First four primes](examples/README.md#which-pairs-take-longest-to-show-both-signs) · [All pairs for the primes from 89 to 101](examples/extended_slow_pairs.md) · [When the larger minimum gives a tie](examples/minimum_ties.md)

## How the proof works

- An elementary lattice-index computation shows that each squared area spanned by two independent Gross vectors is a positive multiple of $4p$. This constrains both the primal and the dual lattice. [Geometry](paper/geometry.tex)
- A radial average has positive weights, finite support and a Fourier transform with prescribed zeros. A first construction gives $O(p\log(2p))$ for every pair. [Logarithmic bound](paper/baseline.tex)
- For the linear bound, two spherical averages eliminate a shortest dual line in each lattice and eleven of radius $(2/3)\sqrt p$ bound the remaining terms. If the two lattices share a small minimum, a congruence modulo $p$ turns one coefficient discrepancy into many of the same sign. [Linear bound](paper/linear.tex)
- For each prime $p\ge59$ congruent to 14 or 11 modulo 15, explicit orders give both first indices exactly. A separate construction from complex multiplication by the order of discriminant $-23$ gives equal counts for all $n<4p/23$ at every inert prime $p>23$. [Exact crossing formulas](paper/family.tex) · [CM construction](paper/sharp.tex)

## Check the examples

With Python 3.9 or newer, from the repository root:

```sh
python examples/crossings.py --check
python examples/extended_slow_pairs.py --check
```

The two tables cover all 40 unordered pairs at $p=11,23,59,71$ and all 59 at $p=89,97,101$. To regenerate the figure with its pinned version of Matplotlib, run `uv run examples/plot_first_crossings.py` from the repository root. [First crossing table](examples/crossings.csv) · [Additional 59 pairs](examples/extended_slow_pairs.csv) · [Figure source](examples/plot_first_crossings.py)

To rebuild the PDF with Tectonic from the repository root:

```sh
cd paper
tectonic gross-lattice-crossings.tex
```

## Review and citation

The [v1.1.0 release](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.1.0) contains the earlier $1369p$ paper. The [review snapshot at `a96d56f`](https://github.com/sugish/gross-lattice-crossings/tree/a96d56fded2f1bbb7b0202ab2dd95ebd38d40feb) checks that version. The November 30 revision proves $400p$ using eleven equal-radius factors and gives a new independent evaluation of the dual sum.

**For the common radial weight in Lemma 5.1, do the second successive minimum bound and the lattice-point estimate give the stated error uniformly for both dual lattices?** The spherical factor chosen for each lattice depends only on the length of the dual vector, so it vanishes on every vector of that lattice's shortest length. The estimate to check is the sum over the remaining dual points in each lattice. [Lemma 5.1 and its proof](https://github.com/sugish/gross-lattice-crossings/blob/3a03193a9886278cebdd6ae57e475ce8fe8bed55/paper/linear.tex#L22-L89) · [Rederivation using the cumulative lattice-point count](https://github.com/sugish/gross-lattice-crossings/blob/3a03193a9886278cebdd6ae57e475ce8fe8bed55/paper/proof-review.md#one-test-function-for-the-two-lattices)

This is a public, AI-assisted research preprint maintained by the GitHub account `sugish`. Proof development, computational checks and automated review used OpenAI Codex. External expert review is open. For a correction, please give the section or equation, the specific inference at issue, and an example if applicable. [Open an issue](https://github.com/sugish/gross-lattice-crossings/issues)

For the $400p$ bound, cite *Primitive representation counts of Gross lattices cross at linear norm*, revised November 30, 2026. Section 8 of the fixed manuscript links to the Lean deduction and identifies the analytic inputs. [Fixed manuscript](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf) · [Audited Lean deduction](https://github.com/sugish/gross-lattice-crossings/blob/e725329e9330b719a372f23501d5ba1f95af68df/lean/GrossCrossings/AllPairsReduction.lean#L185-L196)

<a name="日本語の概要"></a>

## Japanese summary

素数 $p$ と無限素点だけで分岐する有理四元数環で、互いに共役でない二つの極大整環を取ります。その二つのGross格子がそれぞれ相手より多くの原始ベクトルを持つノルムを、どこまで探せば両方とも見つけられるでしょうか。$p=59$ の例では一方が16で、もう一方が19で初めて上回り、一般にはこのようなどの組でも $400p$ までに両方向の差が現れることを論文で示しました。さらに、$4p/15$ 未満で表現数が一致する組を無限に構成し、一般には $p$ に比例する探索範囲が必要になることと、その二つの族の初回のノルムをLeanで証明しました。[例の棒グラフ](figures/first-crossings-p59.png) · [論文](paper/gross-lattice-crossings.pdf) · [Leanで検証した定理](lean)
