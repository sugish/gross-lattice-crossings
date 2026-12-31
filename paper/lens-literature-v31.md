# What is known about the two sides of a jump?

Research log, 31 December 2026. The question is about the reduced
topological complexity $T_N(m)$ of the scalar lens space $S^{2m+1}/C_N$.
The number of planning domains is $T_N(m)+1$. In particular, subtract
one from the TC formulas in Farber–Grant. Adjacent differences are
independent of that convention.

[Minowa, Problem 7.2](https://arxiv.org/pdf/2612.15373#page=19)
first asks about strict increase. The boundedness question is conditional
there. We disprove strict increase in the [first block](lens-jumps-v31.md#2-a-first-interval-of-equality)
and study the magnitude of the increments independently. Problem 7.3
concerns the jumps of a different, inverse counting function.
See [a separate finite-stage argument for Problem 7.3](minowa-73-v36.md).

## A numerical comparison with Table 1

Take $p=3$, $q=3^5$. At $m=242$, [Minowa, Table 1](https://arxiv.org/pdf/2612.15373#page=2)
lists the lower bounds $485$ and $917$. A lower bound at $242$ gives
an **upper** bound on the jump into $243$. What we need for the reverse
inequality is an **upper** bound at $242$.

| Quantity | Earlier input | With the balanced block estimate |
|---|---|---|
| $T_3(242)$ | at least $917$ | $917\le T_3(242)\le961$ |
| $T_3(243)$ | exactly $973$ | unchanged |
| $\Delta_3(243)$ | at most $56$ | $12\le\Delta_3(243)\le56$ |

Indeed [the one-block transfer argument](lens-jumps-v31.md#5-transfer-and-the-stated-lower-bound)
takes $b=2$, $C=5$, $K=481$, and gives $2K-1=961$. This is a bound
on a single value, not an exact computation. The [Lean statement](lens-checks-v31.md)
for that step still needs the geometric layer.

## Comparison by ingredient

| Reference | Input or comparison | Role in this work |
|---|---|---|
| [Farber–Grant, Corollary 10 and Theorems 11–13](https://arxiv.org/pdf/0706.2497#page=7) | General upper bound, binomial lower bound and equality at carry-free indices | The high value at $p^a$ is already known. Our Lean proof gives a direct cochain argument for the equal-parameter lower bound and an explicit planner construction. |
| [García-Calcines–Vandembroucq, Theorem 3 and Example 5](https://arxiv.org/pdf/1106.4943#page=7) | Comparison of TC in different dimensions | Propagates a lower bound from a nearby index. It permits equal successive values. |
| [Minowa, Definition 2.7 and Proposition 3.3](https://arxiv.org/pdf/2612.15373#page=6) | Skew maps and a sufficient exponent for unitary families | [The rectangle test](lens-rectangle-v31.md) treats arbitrary continuous solutions with both scalar actions, including equality of dimensions. |
| [Minowa, Corollary 5.4 and section 6](https://arxiv.org/pdf/2612.15373#page=15) | A shifted lower bound and a comparison with diagonal TC | Give an upper estimate for the jump. The mixed-order comparison also uses injectivity on fundamental groups. |
| [Kishimoto–Minowa, Proposition 4.6](https://arxiv.org/pdf/2604.27514#page=11) | Digit-sensitive lower bound for TC of a Milnor construction | The parameter is the join stage of a group model. We work with geometric lens spaces. |
| [Cadavid-Aguilar et al., Theorem A](https://link.springer.com/article/10.1007/s41468-026-00231-5) | Nonmaximality for orientable closed manifolds with cyclic fundamental group | For two evaluation times this gives $4m+1$ as a ceiling. The savings just before selected indices grow. |
| [González–Landweber, Theorem 5.11](https://arxiv.org/pdf/0809.0816#page=17) and [González–Velasco–Wilson, Appendix A](https://arxiv.org/pdf/1111.4669#page=27) | Immersion comparisons and earlier bounds at even torsion | Parity matters for the planner and the unit calculation. Our formulas are restricted to odd orders. |
| [Klein–Williams, Corollary 3.4](https://arxiv.org/pdf/math/0512479#page=10) and [Crabb, Propositions 4.1–4.2](https://arxiv.org/pdf/2208.09637#page=12) | Stable section obstruction and descent by transfer | Used after multiplying the Euler power by its residual twisted factor. |
| [Baris, Theorem B](https://arxiv.org/pdf/2612.29248#page=3) | Local-to-global principle for free actions in a connectivity range | Alternative check on the mixed-order passage. The paper explicitly credits Crabb for representation spheres. |

## Restricted digits

For unboundedness alone the elementary difference of two repunits in
[section 2](lens-odd-v31.md#2-blocks-dividing-the-dimension-parameter)
suffices. If one insists on simultaneous divisibility by a prescribed
modulus prime to the digit base, the classical restricted-digit estimates
of [Konyagin](https://doi.org/10.1023/A:1015256809636) and
[Eberhard–Varjú, Lemma 4.1](https://arxiv.org/pdf/2003.08117#page=10)
give another approach. For the latter take the uniform measure on
$\{0,1\}$, multiplier $p$, and modulus $R$ coprime to $p$.
At length $n\gg_p\log R\log\log R$ the squared distance to uniform is
less than $1/R$. By Cauchy–Schwarz the residue support $S$ has size
greater than $R/2$. Hence $S+p^n S$ contains $-p^{2n}$, and adding a
leading digit one gives a positive multiple. The factors of $p$ in a
desired modulus can be supplied by appending zeros.

For a logarithmic jump that route loses a logarithm in the digit length.
Instead [section 4](lens-odd-v31.md#4-simultaneous-digits-at-logarithmic-cost)
allows a remainder. Its elementary bound on residue probabilities uses
only that the distinguished base is the largest prime divisor. For the
broader theory of intersections of digit sets in independent bases see
[Glasscock–Moreira–Richter, Theorem 4.3](https://arxiv.org/pdf/2007.05480#page=38).
No novelty claim is made for restricted digits or transfer in isolation.

## What changes in the later notes

- In the [recurring block formula](lens-geometry-v38.md#an-exact-recurring-profile),
  the lower bound throughout the block follows from
  [Farber and Grant, Theorem 11](https://arxiv.org/pdf/0706.2497#page=7).
  For its second half take both exponents equal to the last
  carry-free index in the block. The upper bound from the repeated
  $p$-frame is what closes that half. This gives an infinite family
  of equalities in the setting of [Minowa, Problem 7.2](https://arxiv.org/pdf/2612.15373#page=19).
- In [the two-point argument](lens-sylow-v37.md) and
  [its higher analogue](lens-sylow-sequential-v37.md), the descent
  theorem is [Baris, Theorem B](https://arxiv.org/pdf/2612.29248#page=3).
  The [earlier odd-order proof](lens-odd-v31.md#1-a-common-obstruction-and-separate-covers)
  already recorded the representation-sphere case. Here the target is
  a join of discrete sets, so one compares covers at the two consecutive
  thresholds needed to identify the exact value. This uses the
  [diagonal covering comparison of Paul and Sen](https://arxiv.org/pdf/1912.05141#page=7).
  It makes no assumption of monotonicity of TC under arbitrary coverings.
- [The finite-stage argument](minowa-73-v36.md) treats bounded
  increments of a counting function. [The BP proposal](lens-bp-roadmap-v36.md)
  concerns its growth rate. The latter uses asymmetric truncations
  to isolate a tensor detected by
  [Johnson, Wilson and Yan, Corollary 2.9](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=7).
  See [Minowa, Problems 7.3 and 7.6](https://arxiv.org/pdf/2612.15373#page=19)
  for the distinct quantifiers.

- [Minowa, Lemma 6.7](https://arxiv.org/pdf/2612.15373#page=17)
  places two-point diagonal complexity within one of TC at prime order.
  The [axis-degree argument](lens-diagonal-v38.md) addresses equality at
  the dimension threshold. Its last section gives the series in Problem
  7.5 for $m=p-1$ only. The [one-carry draft](lens-one-carry-v38.md)
  concerns a different, conditional lower bound at $m=p^u-1$.

## Status of the search

We compared published papers and preprints on lens-space TC, skew and
axial maps, finite group TC sequences, stable sections, equivariant
$K$-theory and restricted digits. In the sources reviewed we did not
find the same predecessor estimates, the odd-order maximum jump theorem
or the full rectangular criterion with these quantifiers. This is a
record of the comparison, not a determination of priority. The separate
[verification guide](lens-checks-v31.md) gives the formal boundary.
