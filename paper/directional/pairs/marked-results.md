# From Gross lattice pairs to distances on a random torus

For the many-label limit, the first four completions and the related
fixed-maximum Frobenius problem, see [the research guide](research-guide.md).

Why can a ratio of two first delays equal a single number with positive
probability? The two shortest lifts can lie on **one line**. Their
squared length ratio then survives small changes of the lattice. With
independent lifts the ratio varies continuously away from ties. This
distinction explains the exact factors, the sharp near misses and
the difference between mean and typical behavior.

## Results and order of limits

Write $h_X,h_Y$ for the first squared norms where each side strictly
leads in signed primitive counts. The $k$-layer consists of unordered
pairs with a common saturated plane of Gram determinant $4kp$ and
second squared minimum below $p/k$. Compare the positive delays
$kh_X-p,kh_Y-p$ by dividing the larger by the smaller.

| Stage | Population and result | Proof |
|---|---|---|
| 7 | At $k=10$, the only exact ratios with positive limiting probability are $81$ (4.4620%) and $49/9$ (5.3415%). Agreement below $p/10$ alone would mix layers. | [Both examples at 65537](layer-atoms.md#statement) |
| 8 | At $k=2\ell$ for an odd prime $\ell$, every atom is $((2\ell-t)/t)^2$ for odd $1\le t<\ell$. After the prime limit in $p$, their total probability is asymptotic to $2/(\pi\ell)$ but their contribution to the first moment tends to $\pi^2/2$. | [Arithmetic transfer](layer-atoms.md#4-limit-and-exact-equalities) and [second limit](layer-atoms.md#6-what-remains-when-the-number-of-atoms-grows) |
| 9 | On a Haar random two-torus mark a uniform order-$N$ point and its multiple by a unit modulo $N$. For every $N\ge3$ there is a finite list of atoms, a formula for each mass and a finite calculation of the whole distribution. | [All marks](marked-atoms.md) and [sharp Farey cutoff](marked-farey.md) |
| 10 | For prime order $P$ and uniform nonzero multiplier $a$, let $A_2(P,a)$ be the total mass of atoms at fixed $a$, averaging over shapes and marks. Its mean is asymptotic to $(24/\pi^2)\log P/P$. Dividing by that mean gives $1/2$ in probability. | [Short relations](atom-dimensions.md#4-a-single-short-direction-and-all-remaining-directions) |
| 11 | Among pairs agreeing below $p/6$, the ratio $R$ of delays from $p/6$ satisfies $(p+864)(25-R)\ge714$ whenever $R<25$. Equality occurs for exactly one pair at each prime $p\equiv88\bmod119$ and nowhere else. | [The sharp gap and the two-term expansion](edge25.md) |
| 12 | For $d\ge3$, $P^{d/2}A_d$ has a nondegenerate limiting law governed by a **planar** lattice of relations. The mean of $A_d$ has order $1/P$, and the leading moment asymptotics change at $s=2/d$. | [Limit laws](atom-dimensions.md#1-results) and [moments](atom-dimensions.md#8-moment-transition) |

**Two different prime parameters.** In Stages 7–8 the quaternion
discriminant $p$ tends to infinity at fixed level. In Stages 10 and
12 the order $P$ of a marked point grows in a separate geometric
model. A random multiplier is a further choice in this model. The
Gross completion multipliers are restricted by a square congruence.
The two limits cannot be interchanged on the evidence here.

**Two different edges.** Stage 11 gives a continuous probability of
order $\sqrt\epsilon$ just below 25 after taking the prime limit at
fixed width $\epsilon$. The sharp gap is an integer statement at
each prime. For $p\ge4096$ its equality cases have only a common
short line. The continuous law comes from pairs with a common plane.

## What the proofs use

* The [projective marking](layer-atoms.md#2-a-projectively-well-defined-marking)
  retains the admissible generators through a determinant square root.
  The proof applies [ELMV, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
  to one torus packet. Null boundaries on the marked space give
  convergence of exact hits, a step that weak convergence of the
  ratio alone would leave open.
* [Comparisons for fixed order](marked-atoms.md#scope-and-comparison)
  separate rational shifts and congruence counts from the linked
  minima here. [The small-scale comparison](edge25.md#5-scope-and-related-results)
  explains why the edge calculation makes no uniform shrinking-window
  claim.
* The mean and factor of two use elementary counting.
  [Eskin and Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2)
  enters the fluctuation laws through the $P+1$ index-$P$ sublattices.
  See [the comparison with short-relation results](atom-dimensions.md#9-comparison-and-scope).
  These comparisons leave priority open.

## Reproduction

Run from the repository root with Python 3.10 or later. The checks use
the standard library and remain active with optimization enabled.

~~~sh
python -B -O paper/directional/pairs/check_layer_atoms.py
python -B -O paper/directional/pairs/check_marked_farey.py
python -B -O paper/directional/pairs/check_marked_cdf.py
python -B -O paper/directional/pairs/check_edge25.py
python -B -O paper/directional/pairs/check_atom_dimensions.py
~~~

| Check | What to look for |
|---|---|
| [Layer examples](check_layer_atoms.py) | Direct ternary primitive counts agree with two-dimensional minima for 650 pairs at three primes. Separately, the plane search finds 41,879 pairs over four layers at ten primes above $10^7$. At $k=10$, 526 and 600 of 11,529 pairs have ratios 81 and $49/9$. |
| [Farey intervals](check_marked_farey.py) | 7,217 intervals with rational tests and 596 numerical area identities for $3\le N\le300$. |
| [Clipped regions](check_marked_cdf.py) | Compare the independent area calculation at 74 choices of level and multiplier. The maximum discrepancy is below $10^{-12}$. At 28 more widths, the inverted-strip integral agrees with clipped cells to within $10^{-12}$. The strict lower-edge probability divided by $\sqrt\epsilon$ approaches $0.030746374$. |
| [Edge](check_edge25.py) | Of 5,544 qualifying pairs at 564 primes below 4096, 4,751 have $R<25$. Equality occurs at 683, 1873, 2111, 3301 and 3539. The large-prime residue check covers 397 single-axis pairs. The common-plane bound is proved separately. |
| [Fixed shapes](check_atom_dimensions.py) | 528 multipliers and 128,152 parallel hits. The cube calculation gives full means and sample medians. For a fixed shape the parallel fraction does not include accidental length coincidences. |

## Lean coverage

In [the Lean package](../../../lean/), run

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [audit](../../../lean/Audit.lean) checks transitive dependencies
against propext, Classical.choice and Quot.sound. The following files
cover parts of the arguments.

| Stage | Lean statements |
|---|---|
| 7–8 | [LayerMultipliers](../../../lean/GrossCrossings/Directional/LayerMultipliers.lean) checks the congruences, coefficient pairs and strict ordering. [LayerChart](../../../lean/GrossCrossings/Directional/LayerChart.lean) links simultaneous shortest lifts to the ratios and evaluates the weights given the chart normalization. |
| 9 | [MarkedClasses](../../../lean/GrossCrossings/Directional/MarkedClasses.lean) and [MarkedRay](../../../lean/GrossCrossings/Directional/MarkedRay.lean) handle the parallel representatives. [MarkedRegion](../../../lean/GrossCrossings/Directional/MarkedRegion.lean) and [MarkedArea](../../../lean/GrossCrossings/Directional/MarkedArea.lean) handle the large-offset chart and integral. [FareyDescent](../../../lean/GrossCrossings/Directional/FareyDescent.lean) proves sufficiency of the finite denominator test. |
| 10, 12 | [AtomicHeight](../../../lean/GrossCrossings/Directional/AtomicHeight.lean) and [AtomicPrimitive](../../../lean/GrossCrossings/Directional/AtomicPrimitive.lean) count relations, including the coprime shell $4\varphi(h)-2\mathbf1_{h=1}$. [AtomicTypical](../../../lean/GrossCrossings/Directional/AtomicTypical.lean) derives convergence in probability **given** the uniform approximation (9) and short-relation witnesses. |
| 12 | [AtomicMoment](../../../lean/GrossCrossings/Directional/AtomicMoment.lean) proves convergence of the supercritical series and passage to its limit given convergence at each height and a common bound. [AtomicTail](../../../lean/GrossCrossings/Directional/AtomicTail.lean) checks that two-sided bounds of order $t^{-2/d}$ imply finiteness of the weighted tail integral exactly when $ds<2$. |
| 11 | [EdgeCusp](../../../lean/GrossCrossings/Directional/EdgeCusp.lean) computes the normalized cusp limit, proves the plane and axis inequalities under the stated numerical hypotheses and recovers the residue for equality. |

The arithmetic identification of marked packets, equidistribution,
the full area decomposition, optimality of the Farey cutoff, the
uniform counting estimate, the non-cusp analysis and the classification
and realization of equality cases remain paper arguments. The Python
checks do not supply axioms to Lean.
