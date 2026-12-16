# Verification guide for typical pairs

Use Python 3.10 or later, with the standard library only. From
`paper/directional/pairs` run the following.

```sh
python -B -O check_plane_layers.py
python -B -O check_completed_pairs.py
python -B -O check_mean.py
```

These scripts use explicit failure checks that remain active under
`-O`. No generated table is required. The second script uses the
[recognition code](../../recognition/verify.py) for the two censuses.

## Finite arithmetic

1. [Plane classes](check_plane_layers.py). Enumerate reduced proper
   classes directly and compare with a divisor count for class numbers.
   Test the congruences and completion labels in
   [Sections 1–2](fixed-planes.md#1-completion-labels). Expected totals
   are 577 parameter pairs, 54,816 proper classes, 4,733 completable
   classes of content one and 860 of content four, and 8,927 labels up
   to simultaneous sign. Use `--case 15 101 --rows` to inspect a single
   layer. This step counts labels before lattice isometries.
2. [Completed lattices](check_completed_pairs.py). Reconstruct all
   2,811 and 5,140 types for $p=65537$ and $p=120011$, respectively.
   Compare the relevant completions by explicit basis changes and check
   both first differences for the selected planes, 306 unordered pairs
   in total. At $p=39346847$, check all 28 pairs of the eight constructed
   types. This last example does not enumerate all types at that prime.
   Use `--details` for the witnesses. See [the breakdown by plane
   and first norm](many-completions.md#an-eight-type-example-and-a-finite-check).
3. [Mean](check_mean.py). Enclose two products, their infinite tails
   and $\pi$ by rational intervals. Compare the [expected bounds](mean.md).
   This evaluates a limiting constant. No convergence rate from a finite
   prime sample is inferred.

## Dependence

From the same directory run

```sh
python -B -O check_shift_covariance.py
python -B -O check_edge_shift.py
```

The [covariance check](check_shift_covariance.py) uses 148 disjoint
cells from the slope law and treats the remaining terms by bounds.
It gives $3070<10^9\cdot 8\operatorname{Cov}(Z,\mathcal S)/(9\pi)<3162$.
The [edge check](check_edge_shift.py) uses rational enclosures through
$k=256$ and bounds the infinite remainder. It gives
$1604<10^7\cdot24\pi(\mathbb E Y_+-\mathbb E Y_-)/63<5481$.
See [the reduction to these intervals](joint-extreme-shift.md). The
probabilistic and analytic arguments, including the two moving
threshold results, are on paper.

## Formal results

Use the [pinned Lean project](../../../lean/README.md) and
[axiom audit](../../../lean/Audit.lean). In `GrossCrossings.Directional`
the following provide several independent entry points.

| Module | Checked implication |
|---|---|
| [ManyCompletions](../../../lean/GrossCrossings/Directional/ManyCompletions.lean) | `Many.first_excess` gives the least norm and both counts, `Many.inequivalent` excludes an integral isometry, and `Many.infinitely_many` uses Dirichlet's theorem for fixed $6\le k<a$. The prime examples 1663 and 133853 include every direction between the displayed labels. |
| [CompletionLabels](../../../lean/GrossCrossings/Directional/CompletionLabels.lean) | `Many.label_card` counts the labels as $2^{\omega(k)-1}$, including even and nonsquarefree $k>1$, by counting idempotents modulo $k$. |
| [Rigidity](../../../lean/GrossCrossings/Directional/Rigidity.lean) | `short_basis_rigidity` recovers the isometry from the three represented basis norms under the shortness conditions. See [sign consistency](../../../lean/GrossCrossings/Directional/RigiditySign.lean) and [transport](../../../lean/GrossCrossings/Directional/RigidityTransport.lean). |
| [SaturatedExtension](../../../lean/GrossCrossings/Directional/SaturatedExtension.lean) | Basis extension and polar transport for saturated pairs, using [the integer minors](../../../lean/GrossCrossings/Directional/SaturatedBasis.lean). |
| [PairTail](../../../lean/GrossCrossings/Directional/PairTail.lean) | Given projection and basis data, three-norm rigidity and no earlier excess, the geometric alternatives for $H^3\ge27p^2$ and $H<\min(h_X,p)$. |
| [EarlySaturation](../../../lean/GrossCrossings/Directional/EarlySaturation.lean) | A saturated transfer is forced if $4kg\le H$ under the stated comparison hypotheses. Here $g$ is the squared norm of a centered projected lift. |
| [DeepPair](../../../lean/GrossCrossings/Directional/DeepPair.lean) | For $p>2^{30}$, $d>p^{1/6}$ and $h_X>2p^{29/30}$, the projected data and first excess imply a shared saturated plane with $6\le k<p^{1/30}$. The rigidity and extension inputs are proved in the modules above. |
| [HaarSupport](../../../lean/GrossCrossings/Directional/HaarSupport.lean) | The support bound, equality configuration and quantitative localization under the projected area and shift conditions. |
| [WalshPhase](../../../lean/GrossCrossings/Directional/WalshPhase.lean) | For a finite block of signs, the factorization, cosine and Gaussian bounds, including arbitrary powers of a finite Walsh polynomial. |

The Lean theorems use explicit matrices. The correspondence with
maximal orders, the class numbers and their distribution, equidistribution
of shapes, the Haar integration and the infinite-product Fourier argument
are paper inputs or paper proofs. Neither the scripts nor the Lean checks
certify the full asymptotic law.
