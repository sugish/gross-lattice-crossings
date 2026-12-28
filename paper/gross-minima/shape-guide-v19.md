# From local lattice shapes to prime windows

Research notes · 28 December 2026 · Stages 19–24

How does a new set of short directions first appear? The three-dimensional
answer involves five thresholds. In larger dimensions several new directions
can appear at the same threshold. In the arithmetic problem even the first
threshold, the cubic shape, presents a further question. A single prime
supplies many lattices, and those lattices need not be independent.

* [Five thresholds for three minima](five-transitions-v19.md) gives the
  classification and two calculations of the quartic term.
* [Simultaneous contacts](simultaneous-v19.md#4-a-simultaneous-family-in-every-even-dimension)
  gives a conditional limit law in every even dimension $2a\ge4$.
* [The first visit](first-arrival-v19.md) puts the two arithmetic bounds
  side by side. [Return](return-v19.md) and [Haar main term](return-haar-v19.md)
  give the argument for the existence direction.

These are research drafts. OpenAI Codex assisted in the arguments, literature
review, formalizations, computations and writing. Internal cross-checks and
kernel verification have different scopes. No external priority determination
or refereeing is implied.

## 19. A saturated pair, including the mark

The [earlier mean and determinant calculation](haar-slice-v18.md) counts
positive full bases. For a pair $(x,y)$ the condition here is that it
extends to an integral basis. Requiring two individually primitive vectors
would give the wrong intensity. The classical comparison is
[Strömbergsson and Södergren, Theorem 2.5, (2.7)](https://arxiv.org/pdf/2211.05454#page=7).

[Unfolding](../../lean/GrossCrossings/Directional/HaarPairUnfold.lean)
chooses a measurable pivot minor. The positive completions differ exactly
by adding integer combinations of the first two columns. Restricting the
two coefficients to $[0,1)^2$ selects one completion. A unit-Jacobian
change in the third column and the radial factor $3\int_0^1 t^2\,dt=1$
give the [saturated intensity](../../lean/GrossCrossings/Directional/HaarPairMean.lean)
$dx\,dy/(\zeta(2)\zeta(3))$ for ordered signed pairs in dimension three.
[The marked version](../../lean/GrossCrossings/Directional/HaarMarkedLaw.lean)
takes the coefficients of the orthogonal projection of the last column
modulo one. Translation on the two-torus gives product Lebesgue intensity
with this mark. This is a counting intensity over all pairs, not a claim
of uniformity after choosing a shortest pair.
[Completion](../../lean/GrossCrossings/Directional/HaarMarkedCompletion.lean)
turns the ambient shortest-pair test into inequalities over all shifts
given minimality in the plane.

[Joint law](../../lean/GrossCrossings/Directional/HaarPairLaws.lean)
uses the normalized Haar probability and proves for $0<a\le b$ that
$$
 \Pr(\lambda_1\le a,\lambda_2\le b)
 \le \frac{a^4(3b^2-2a^2)}{2\zeta(3)}
$$
with equality exactly for $ab^2\le1$. These statements no longer take
the primitive-frame mean as a hypothesis. The group and fundamental
domain conventions are explicit in the declarations.

## 20–21. Five types below volume two

Use $x=b^3$, with $b$ a length. On $0<x<2$ the paper finds exactly
$$
 1,\quad 2/\sqrt3,\quad 3\sqrt3/4,\quad 4/3,\quad \sqrt2
$$
as common nonanalytic points. The one-sided powers are $7/2,4,4,9/2,5$.

* [Real lattices](../../lean/GrossCrossings/Directional/FiveReal.lean),
  [integral frames](../../lean/GrossCrossings/Directional/FiveFrames.lean)
  and [incidence](../../lean/GrossCrossings/Directional/FiveIncidence.lean)
  cover the finite reduction, short lines, planes and the signed counts.
  There are 51 admissible masks among 1024 before quotienting.
* [Contact bounds](../../lean/GrossCrossings/Directional/FiveContact.lean)
  check feasibility and optimality. [Regularity](../../lean/GrossCrossings/Directional/FiveSmooth.lean)
  rules out cancellation in all fifteen entries **given** the one-sided
  main terms and analytic backgrounds.
* [Triangle](../../lean/GrossCrossings/Directional/TriangleOnset.lean),
  [remainder](../../lean/GrossCrossings/Directional/TriangleOnsetError.lean)
  and [comparison](../../lean/GrossCrossings/Directional/TriangleOnsetComparison.lean)
  prove the quartic asymptotic of the explicit integral with coefficient
  $\sqrt3\pi/\zeta(3)$, an $O(t^5)$ error in log scale and nonanalyticity
  of that integral. Identifying the whole Haar count with the analytic
  integrals, including the analytic remainders for all types, remains
  a paper argument.

[Forrester, Section 4.4](https://arxiv.org/pdf/1604.07462#page=19)
studies minima and angles numerically. Compare [Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18)
for small radii. The present classification uses oriented bases, a fixed
range and explicit coefficients for all three marginal distributions.

## 22. Several new directions at once

For $K_{a,a+1}$ condition on containing the cross-edge pattern when
its probability first becomes positive. The number of extra short
directions converges to a binomial variable with $\binom a2$ trials and
random parameter $\Phi(Z/\sqrt a)$, $Z$ standard normal. Take the small
window limit **first** at fixed $a$. Only afterwards may $a$ grow.
The resulting centered fraction multiplied by $\sqrt a$ tends to a
normal variable of variance $1/(2\pi)$.

The [normal equations and residual](../../lean/GrossCrossings/Directional/SimultaneousBipartite.lean)
give the projected Gram entries. The [arithmetic replay](check_bipartite_v19.py)
constructs the grounded graph Laplacian independently and recovers
$(I+J/a)/2$ for $2\le a\le8$. It checks 7 and 15 short lines in
dimensions four and six. The determinant-level expansion and passage to
the unmarked conditional law are paper proofs. For comparisons see
[Melo and Viviani, Lemma 4.0.5](https://arxiv.org/pdf/1106.3291#page=13),
[Suliman and Weinstein](https://arxiv.org/abs/2302.05966) and the
[Gaussian orthant formula](https://arxiv.org/pdf/1704.04968#page=7).
The lattice question is what produces this particular covariance and
why forgetting the marking preserves the law. The [moving saddle
calculation](simultaneous-v19.md#a-relative-estimate-when-the-correlation-varies)
compares the subsequent limit with known Gaussian polytope estimates.

## 23–24. Which primes see the cubic shape?

Let $h_p$ be the least $3\log\lambda_3$ of a normalized Gross lattice at
$p$. For every fixed small $\varepsilon>0$, outside a density-zero set
of primes the two arguments give
$$
 p^{-2/7-\varepsilon}<h_p\le p^{-4/21+\varepsilon}.
$$

* [Stage 23](first-arrival-v19.md) counts primes with even one witness.
  The [sieve](../../lean/GrossCrossings/Directional/ArrivalExplicit.lean)
  proves an explicit bound for a real dyadic interval. The [short Gram
  theorem](../../lean/GrossCrossings/Directional/CubicBoxWitness.lean)
  includes the determinant and minor conditions and obtains a vanishing
  proportion with the prime population lower bound proved in Lean.
  The [Gross-family theorem](../../lean/GrossCrossings/Directional/CubicBoxFamily.lean)
  goes further. It quantifies over all integral order bases and triples
  of linearly independent Gross points. It proves the dyadic rarity
  statement from eventual nonnegativity of $H(n)$ and
  $n^{2/7}H(n)\to0$, with no matrix sieve or prime distribution
  hypothesis left. Passing from the elliptic-curve definition to these
  order bases uses the classical correspondence outside Lean.
* [Stage 24](return-haar-v19.md) fixes $0<\alpha<4/21$. For each fixed
  tolerance the proportion of geometric classes with
  $3\log\lambda_3\le p^{-\alpha}$ divided by $p^{-7\alpha/2}$ is within
  that tolerance of $64\sqrt2\pi/(105\zeta(3))$ apart from
  $O(P^{1-\delta})$ primes in $(P,2P]$. The same holds for inverse
  automorphism weighting. See the note for the conditional box law.
  This is a paper result. [Complete low frequencies](../../lean/GrossCrossings/Directional/ArrivalLow.lean),
  [phase arithmetic](../../lean/GrossCrossings/Directional/ReturnArithmetic.lean),
  [grouped Parseval](../../lean/GrossCrossings/Directional/ReturnEnergy.lean)
  and [the exponent budget](../../lean/GrossCrossings/Directional/ReturnExponent.lean)
  are formal. The analytic estimates on incomplete boxes, Fourier
  summation, bounds on grouped multiplicities and passage to class
  probabilities still require paper arguments.

[Pham, Theorems A and B](https://arxiv.org/pdf/2611.18167#page=4)
give the fixed-set comparison. Compare [Kotsovolis and Woo](https://arxiv.org/abs/2312.11445)
on prime determinant values. Prescribing the determinant for almost
every prime at a shrinking scale requires controlling concentration.

**Open.** The term $R/(Th)$ in [equation (11)](return-v19.md#5-the-exceptional-set)
loses the target range. A bound saving a power on the cross products
between *different* leading minors would address that term. Near
$2/7$ one must also handle sparse blocks and the spacing error. We have
no proof of a matching exponent, a Poisson law or an all-prime asymptotic.
The [coefficient-independent obstruction](return-v19.md#6-why-an-estimate-uniform-in-the-coefficients-cannot-save-the-factor-r)
explains why merely sharpening a uniform frequency count cannot work.

## Reproduction

From the repository root with Python 3.10 or later, assertions enabled
and the standard library only, run

~~~text
python -B -S paper/gross-minima/check_shapes_v19.py
python -B -S paper/gross-minima/check_bipartite_v19.py
python -B -S paper/gross-minima/check_sieve_v19.py
python -B -S paper/gross-minima/check_return_v19.py
python -B -S paper/gross-minima/check_return_local_v19.py
~~~

The last check covers 36,272 primitive blocks, 32,880 frequency labels
and 455,625 mixed residue vectors. The numerical quadrature in the
first check illustrates an expansion and does not certify it.
From the [Lean project](../../lean), after fetching its pinned dependencies,
run

~~~text
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

[Audit.lean](../../lean/Audit.lean) rejects any dependencies of the listed
declarations outside propositional extensionality, classical choice and
quotient soundness. This checks proofs relative to their displayed inputs.
