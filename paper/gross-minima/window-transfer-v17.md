# Gross lattice samples at the onset of three short directions

Let $p\ge7$ be prime. For each geometric supersingular isomorphism class
$[E]$ take
$$
 L_E=(2p)^{-1/3}\Lambda_E,
$$
where $\Lambda_E$ is its Gross lattice and reduced norm is squared length.
Use the empirical probability $\nu_p$ on shapes obtained by giving the
classes equal weight or by normalizing $1/|\mathrm{Aut}(E)|$. Keep all
multiplicities. Uniform sampling of maximal-order types is a different
question. Write $\mu$ for Haar probability projected to shapes, and
$\lambda_i$ for the successive **lengths**. Put
$$
 h=3\log b,\qquad A_h=\{\lambda_3\le e^{h/3}\},\qquad
 m(h)=h^{7/2},\qquad c_3=\frac{64\sqrt{2}\,\pi}{105\zeta(3)}.
$$

The arithmetic input is [Pham, Theorem A and (1.6)–(1.8)](https://arxiv.org/pdf/2611.18167v1#page=3)
for the two measures above. We use its constants $d\ge1$ and $\kappa>0$.
The normalization follows from Proposition 2.1 of the same preprint.
No specific values of the Sobolev order and saving are assumed.

## 1. Fixed thresholds, including the full domain

By [Pham, Theorem B(1)](https://arxiv.org/pdf/2611.18167v1#page=4)
the three lengths converge jointly to their Haar law. Every fixed length
threshold has null boundary by the primitive-vector mean formula. In
particular, for $1<b^3<2/\sqrt3$ the
[plane count](window-geometry-v17.md) gives
$$
 \lim_{p\to\infty}\nu_p\{\lambda_2\le b\}
   =\frac{b^6}{2\zeta(3)}-2\mu(A_h).
 \tag{1}
$$
The same equality of limits holds at either endpoint by continuity.
The pointwise identity at the upper endpoint can fail on individual lattices.
One can substitute the [last-minimum integral](window-density-v17.md)
on the right. For arbitrary fixed thresholds the
[full three-dimensional distribution](window-full-v17.md) applies instead.

For the angles as well as the lengths, use Theorem A on **shapes**.
Choose successive minimizing lines by order of length and take the
cosines modulo the sign changes of the three vectors. Equivalently,
average any bounded continuous probe over independent fair choices of
the three signs. At ties of lines at a minimizing step set the angles
to zero, or use any bounded measurable convention taking values in the
cosine cube.

To justify this, work in local lattice coordinates $g\mathbb Z^3$.
For distinct nonparallel nonzero integer vectors $v,w$ the equation
$\|gv\|^2=\|gw\|^2$ cuts out a Haar-null set. Indeed it is a nontrivial
linear equation in the Gram matrix, homogeneous under positive scaling,
so it remains null on determinant one by radial disintegration of the
smooth positive density. Take the countable union. Near any fixed basis,
a fixed bounded length range involves only finitely many candidate vectors
by a uniform bound on the inverse. A slightly enlarged ball already
contains a full basis of real space and hence all minimizing candidates
near the given lattice. Away from the exceptional set, the minimizing
lines in these coordinates are locally fixed. The sign-averaged probe
is continuous there and descends through the open quotient to shapes.
Convergence of its integrals follows from weak convergence and almost
everywhere continuity. The same holds for each fixed continuity set of
the joint law, including an arbitrary positive-probability conditioning
event with null boundary by division. This proves the fixed-domain claim
without assuming that the finite samples have no ties.

## 2. An effective moving window

Suppose $p\to\infty$, $h=h_p\downarrow0$, and
$$
 R=p^{-\kappa}h^{-d-7/4}\longrightarrow0,\qquad
 \delta=R^{1/(d+1/2)}.
 \tag{2}
$$
For example $h=p^{-\alpha}$ works for $0<\alpha<4\kappa/(4d+7)$.
Then
$$
 \nu_p(A_h)=c_3m(h)\big(1+O(h+\delta)\big).
 \tag{3}
$$
Given $A_h$, label the three short lines in uniform order and choose
independent uniform signs for their primitive vectors. This means a
finite average of an observable at each shape. There is no random
choice of extra lattice points. Write $\ell_i$ for the lengths and set
$$
 x_i=\log(b/\ell_i)/h,\qquad
 z_{ij}=\cos\theta_{ij}/\sqrt{2h},\quad i<j .
$$
Let $\Pi$ be uniform **in the five coordinates** $(x_1,x_2,z)$ on
$$
 x_1,x_2\ge0,\qquad x_1+x_2+|z|^2\le1,\qquad
 x_3=1-x_1-x_2-|z|^2
$$
with the last equation defining the sixth coordinate. Uniformly over
axis-parallel boxes $Q$ in all six coordinates, including any choice of
faces, we have
$$
 \left|\nu_p\big((x,z)\in Q\mid A_h\big)-\Pi(Q)\right|
       \ll \sqrt h+\delta .
 \tag{4}
$$
The same bound holds if one sorts the lengths and permutes the angles
accordingly, using the corresponding sorted limit and keeping the sign
average. On a tie one can use any ordering of tied lengths.
The bound for lengths alone improves to $O(h+\delta)$.

### Arithmetic comparison on a shrinking compact region

Pass to the space of lattices before quotienting by rotations. Near the
cubic lattice use the positive definite determinant-one Gram matrix $G$
of an ordered signed basis. In a sufficiently small neighborhood of $I$,
two such matrices represent the same shape only by signed permutations.
Indeed $U^t G U$ near $I$ forces each integer column of $U$ to have
squared Euclidean norm strictly below two. Conversely, $A_h$ for small
$h$ is covered by this chart. Independent short vectors have determinant
of absolute value one since $b^3<2$. Their lengths belong to $[b^{-2},b]$.
The correlation matrix has determinant at least $b^{-6}$ and any of its
off-diagonal entries has square at most $1-b^{-6}$ by the volume bound
using the corresponding pair. Thus all such bases have Gram matrix
$I+O(\sqrt h)$. These estimates also show that at most one unordered
set of three unoriented short lines occurs.

In this chart put $C_{ii}=1$, $C_{ij}=\sqrt{2h}\,z_{ij}$ symmetrically
for $i<j$. On bounded rescaled sets we can use the five free coordinates
above. The determinant equation gives exactly
$$
 x_3=1-x_1-x_2+\frac{\log\det C}{2h}
     = 1-x_1-x_2-|z|^2+O(\sqrt h).
 \tag{5}
$$
On every fixed bounded box of these coordinates the lifted Haar measure
of a set is at most a constant times $m(h)$ times its five-dimensional
volume, counting each chart once. To see this, use two log lengths
and the three cosines as unscaled smooth coordinates near $I$. The
third log length is eliminated with a constant derivative in the log
determinant. The Haar density there is smooth and bounded, and rescaling
costs $h^2(2h)^{3/2}$. The finite permutation quotient affects only a
bounded constant.

In particular each strip of width $O(\delta)$ at an endpoint of an
$x_i$ or $z_{ij}$ interval has Haar mass $O(m(h)\delta)$ in this chart.
For $x_3$ use its exact slope $-1$ in $x_1$. The same argument works for
the sorting faces $x_i=x_j$. It applies even to collapsed boxes and
uniformly as the endpoints vary.

Construct smooth upper and lower approximations to the indicator of
$x_i\ge0$ and the specified box by products of smooth steps of width
$\delta$ on opposite sides of each face. For sorting, insert the sorting
inequalities and permute the tests, assigning ties to one permutation
before bracketing. Alternatively discard a $\delta$-strip about every
sorting face for the lower bound and add it for the upper bound.
A fixed smooth cutoff in the five scaled coordinates, equal to one
on the entire event and an open margin, may be used in both bounds.
It creates no derivative loss outside the strips. Indeed the relaxed
inequalities $x_i\ge-\delta$ imply $\ell_i\le e^{h(1/3+\delta)}$,
so the length and correlation estimates above keep *all* their solutions
inside the margin for a sufficiently large fixed cutoff box. Average
over the finite signed permutation group. The resulting functions
descend to shapes and have smooth compactly supported lifts. Extension
by zero is smooth since their supports stay inside the chart.
The gap between the approximations has Haar integral $O(m(h)\delta)$.

For any positive derivative order $j\le d$, in Pham's fixed Lie algebra
directions the lifts have derivatives $O((h\delta)^{-j})$ on the strips
and zero elsewhere. The unscaled log lengths and cosines have bounded
derivatives of all required orders on the compact chart, and each
rescaled coordinate costs at most $O(h^{-1})$ per derivative. Products
obey the stated bound by the chain rule. Height is bounded on this
compact set. The degree-zero term costs $O(m(h)^{1/2})$ in the weighted
$L^2$ norm, and the positive orders each cost
$O((h\delta)^{-d}(m(h)\delta)^{1/2})$. The latter bound absorbs the former
since $d\ge1$ and $0<h,\delta<1$.

Apply Theorem A separately to these two smooth shape tests. For $F$
the finite sign and permutation average of the joint event, we obtain
$$
 |\nu_p(F)-\mu(F)|
 \ll m(h)\delta+p^{-\kappa}(h\delta)^{-d}(m(h)\delta)^{1/2}
 \ll m(h)\delta .
 \tag{6}
$$
The last step uses (2). This also applies to $F=1_{A_h}$. In particular,
a sorting tie in the arithmetic sample has probability $O(m(h)\delta)$
inside $A_h$ by the same strip estimates. A change of tie convention
is harmless.

By the [Haar onset formula](window-density-v17.md),
$\mu(A_h)=c_3m(h)(1+O(h))$. This proves (3) and eventual positivity.
Divide (6) by the arithmetic denominator and use (6) for the denominator
as well. The [Haar angular law](window-angles-v17.md) gives (4).
In its fixed-domain coordinates the length variables are exact, the
cosine coordinates differ by $O(\sqrt h)$, and the scaled density differs
relatively from a constant by $O(h)$. Each limiting coordinate has
bounded density by slicing, including $x_3$ by the same slope argument.
A finite union bound over faces gives the claimed box rates.

## 3. Resolving the correction in the second minimum

Measuring $\nu_p(A_h)$ and resolving the difference of two order-one
terms in (1) require different error scales. Put
$$
 \eta=p^{-2\kappa/(d+1)}\log(2p),\qquad
 \rho=\eta^{(d+1)/(3d+1)} .
$$
For $h\downarrow0$ satisfying $\rho=o(m(h))$ we also have
$$
 \frac{e^{2h}}{2\zeta(3)}-\nu_p\{\lambda_2\le e^{h/3}\}
   = 2c_3m(h)\big(1+O(h+\rho/m(h))\big).
 \tag{7}
$$
This is an additive estimate before dividing by $m(h)$. It does not
follow by inserting $\nu_p(A_h)$ into (1).

Indeed, in the [comparison lemma in Section 4](gross-minima.tex)
use the test $1_{\lambda_2\le b}$ and its two radius shifts $be^{\pm\rho}$.
The lemma needs only the distortion inequalities and boundedness of the
test, so the shifts may cross 1. Take $H=(p^\kappa\rho^d)^{1/(d+1)}$,
which tends to infinity. The comparison error is
$O(\eta\rho^{-2d/(d+1)})=O(\rho)$. Under Haar probability the shell has
mass $O(\rho)$, since a change in the indicator requires an increase of
at least one in the nested plane counts, whose mean is exactly
$b^6/(2\zeta(3))$ at every radius by
[the plane integral, equation (6)](../directional/pairs/three-minima.md#3-counting-with-multiplicity).
Thus the arithmetic second-minimum probability differs from its Haar
value by $O(\rho)$. Apply the pointwise count after Haar integration at
each $b$ and then the Haar onset formula. This proves (7). The sufficient
power range for (7) is $0<\alpha<4\kappa/(7(3d+1))$ for $h=p^{-\alpha}$.
No sharpness in either arithmetic range is claimed.

## 4. Formal scope

[WindowTransfer](../../lean/GrossCrossings/Directional/WindowTransfer.lean)
checks the balance in (6), the power range in (2), integration on strips,
the finite conditional probability bound, and the transfer of limits.
The theorem `moving_boxes` gives a common error estimate and eventual
positivity of the conditioning probability, even for a box varying with
the sample. For (7), `correction_limit` takes a Haar count identity, a
Haar last-minimum asymptotic and an additive discrepancy negligible at
scale $m(h)$.

[WindowTransferTests](../../lean/GrossCrossings/Directional/WindowTransferTests.lean)
connects the strip estimates to the result. The theorem `samples` starts
with lower and upper tests at the chosen width for the event and its
intersections with all boxes. Their gap is supported on strips of volume
$O(m(h)\delta)$. Each weighted derivative either has bounded size on
volume $O(m(h))$ or size $O((h\delta)^{-d})$ on strips. The theorem
sums the squared integrals, applies the supplied smooth-test inequalities
and transfers the reference asymptotic and conditional box bounds to the
sample. Its input spaces for the weighted derivatives and for the shape
law can be different.

[WindowTransferCorrection](../../lean/GrossCrossings/Directional/WindowTransferCorrection.lean)
derives the discrepancy required in (7) from the displaced cumulative
comparison and the exact plane means at each of the three radii.
The theorem `second_minimum` uses monotonicity of the plane counts,
the three-plane condition at full rank, at most one plane otherwise,
and the Haar last-minimum asymptotic. It proves the limit with the
factor two throughout the stated power range.

The specific Gross samples, the Gram chart, construction of the smooth
tests, the support and derivative estimates in this chart, the inputs
from Pham and the reference Haar laws still require the mathematical
arguments cited or given above. The Lean statements cover the indicated
implications.

For fixed thresholds,
[WindowTransferFixed](../../lean/GrossCrossings/Directional/WindowTransferFixed.lean)
and [WindowTransferOrbit](../../lean/GrossCrossings/Directional/WindowTransferOrbit.lean)
use the three absolute cosines and the product of the signed cosines.
These determine precisely the sign orbit, including zero cosines.
[WindowTransferLabels](../../lean/GrossCrossings/Directional/WindowTransferLabels.lean)
combines the [tie exclusion](../../lean/GrossCrossings/Directional/WindowTies.lean)
and [local label theorem](../../lean/GrossCrossings/Directional/WindowTripleLabels.lean).
The inputs to `WindowFixed.Chart.joint_law` include an open basis-to-shape
quotient with minimizing triples representing the chosen observation at
each lift, the primitive-frame mean **before** projecting to shapes, and
weak convergence of countably supported shape samples. It proves weak
convergence of the joint observable without assuming measurable labels.
Here the tie convention selects an actual minimizing triple.
`Chart.conditional_law` handles positive-probability continuity windows.
[WindowTransferRadii](../../lean/GrossCrossings/Directional/WindowTransferRadii.lean)
proves that all three pairs in such a triple are primitive and that no
fixed length threshold has positive limiting mass.

[WindowTransferAngles](../../lean/GrossCrossings/Directional/WindowTransferAngles.lean)
proves the same absence of atoms for each absolute cosine. Here is the
argument. Fix $x\ne0$ and $0\le t<1$. For a given $y$, the equation
$$
 \langle x,y+s x\rangle^2=t^2\|x\|^2\|y+s x\|^2
$$
is quadratic in $s$ with leading coefficient $(1-t^2)\|x\|^4>0$.
Its zero set on each such line is null, so disintegration along $x$
and then Fubini give a null set of pairs. At $t=1$ equality would force
dependence. Apply the frame mean to the three primitive pairs, then pass
to shapes. Consequently every fixed box in the three lengths and three
absolute cosines is a continuity set, even when some widths are zero.
This last statement concerns those six coordinates alone.
[WindowTransferBoxes](../../lean/GrossCrossings/Directional/WindowTransferBoxes.lean)
combines these ingredients in `Chart.six_thresholds`. It proves the
joint CDF limit at every six-tuple and the corresponding limit for
all fixed closed boxes, under the chart, projection, frame mean and
weak convergence hypotheses.
