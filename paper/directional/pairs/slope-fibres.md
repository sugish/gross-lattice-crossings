# Which unrestricted slopes allow the smallest unequal-minimum gap?

For each prime $p$, let $B(p)$ be the largest first primitive excess
over all ordered pairs of distinct Gross lattice types. Let $U(p)$
be the maximum over pairs with different minima. Put

$$
 C=\sqrt{\frac{64}{13\sqrt3}},\qquad
 \Delta(p)=Cp^{3/4}-U(p),\qquad D_0=\frac4{13\sqrt3}.
$$

For a cluster value $s$ of $B(p)/p$, let $\mathcal A(s)$ consist of
the units $\alpha\bmod24$ for which $B(p)/p\to s$ along some sequence
of primes $p\equiv\alpha\bmod24$ tending to infinity. The two maxima
are taken at the same prime. They may use different pairs.

**Theorem.** The table gives $\mathcal A(s)$ for all 39 slopes
$s\ge7/40$. Every cluster value $1/6\le s<7/40$ has
$\mathcal A(s)=\{1\}$. These assertions are unconditional.

For any sequence with $B(p)/p\to s$ in a fixed admissible class
$\alpha$, the lower limit of $\Delta(p)/\sqrt p$ is at least
$D_0$ if $\alpha\equiv3\bmod4$ and $29D_0/8$ otherwise. Under
Schinzel and Sierpiński's Hypothesis H each bound is attained as a
limit. The last column takes the smaller available bound when the
class is free. Exactly 23 of the 39 slopes allow $D_0$.

At the coarser scale $p^{7/12}$ one can
[reach zero in every listed residue and slope](delay-amplified.md#4-every-slope-survives)
unconditionally.

<!-- fibres:start -->
| All possible $\alpha$ | Slopes $s$ | Lower bound, sharp under H |
|---|---|---|
| 1, 5, 7, 11, 13, 17, 19, 23 | 8/23, 16/55, 3/11, 8/31, 12/47, 16/71 | $D_0$ |
| 5, 11, 17, 23 | 4/13, 4/15, 16/63 | $D_0$ |
| 7, 19 | 5/21 | $D_0$ |
| 5, 11, 13 | 3/14 | $D_0$ |
| 1, 7, 13, 19, 23 | 4/19 | $D_0$ |
| 19 | 5/24 | $D_0$ |
| 1, 7, 13 | 8/39, 32/167, 36/191, 44/239 | $D_0$ |
| 1, 7, 13, 23 | 12/59, 16/79 | $D_0$ |
| 1, 23 | 24/119 | $D_0$ |
| 7 | 1/5, 17/93 | $D_0$ |
| 23 | 28/143 | $D_0$ |
| 17 | 7/33 | $29D_0/8$ |
| 1, 13 | 8/43, 48/263, 20/111, 56/311, 23/129, 64/359, 68/383 | $29D_0/8$ |
| 1 | 52/287, 12/67, 3/17, 76/431, 84/479, 7/40 | $29D_0/8$ |
| 13 | 9/50, 11/62 | $29D_0/8$ |
<!-- fibres:end -->

The [limiting law of the unrestricted slope](../spectrum/README.md)
assigns mass $281/524288$ to the slopes for which only the larger
bound is available, including the entire lower tail. This is a mass
of slopes. It does not measure how often a prime nearly attains a
square-root bound.

## Proof

Put $x=1/(6s-1)$ for $s>1/6$. By the
[finite reduction](../spectrum/proof.md), the cutoff at $7/40$
is $d\le720$. For each $\alpha$ the relevant data besides this
residue are a finite list of signs $e_q=(-6p/q)$ for primes $q\ge5$.
Every such list occurs on reduced residue classes by CRT, hence
along infinitely many primes by Dirichlet. Conditional on $\alpha$
the signs are independent fair signs in this finite residue count.

For $d<300$ regenerate the primitive profiles for every unit residue
modulo $d$. A score $4m/d>1/6$ contributes at $x=d/(24m-d)$.
The generator checks that each score above $1/6$, including its
absence, depends only on $\alpha$ and the signs at $q\mid d$,
$q\ge5$. For $300\le d\le720$ use the
[large-axis criterion](../spectrum/proof.md#3-a-shorter-test-for-large-fixed-axes).
Each primitive block $d=24b-w^2$, $1\le w\le6$, $b\ge6$, contributes
at $x=d/w^2$ when the local condition at two and three holds and
every sign at $q\mid d$, $q\ge5$, is positive. The
[local calculation](../spectrum/tail.md#1-strict-tests-and-local-signs)
covers prime powers. Keep $x\le20$ in both lists.

For a fixed $\alpha$ let $A_{<x}$ and $A_{\le x}$ denote the fractions
of sign choices avoiding all the listed events before and through
$x$, respectively. Each event prescribes a conjunction of signs.
To avoid an event prescribing only one sign, force its opposite.
Otherwise split on a remaining prime and average the two branches.
An event with all its signs satisfied leaves no survivors.
The exact joint mass of this slope and residue is
$(A_{<x}-A_{\le x})/8$. A positive difference is equivalent to the
existence of a winning assignment, since only finitely many signs
occur. This includes ties at the same score and excludes every higher
score. Conversely the finite cutoff gives a strict limiting gap
below $7/40$ for all remaining classes, so every sequence tending to
a listed slope eventually lies in its displayed residues.

All assignments surviving through $x=20$ have $\alpha=1$.
Their total mass is $3/2^{28}$. This proves the residue assertion for
every lower cluster value as well. Adding that mass to the 16
unrestricted atom masses in the last four rows gives $281/524288$.

The lower bounds follow from the [geometric estimate](unequal-sharp.md)
and the [parity obstruction](unequal-parity.md). To prove sharpness
under Hypothesis H, choose one winning sign assignment for the given
$s,\alpha$. Prescribing $e_q$ is equivalent to prescribing $(p/q)$
since $(-6/q)$ is fixed and nonzero. The constructions for
[$\alpha\equiv3\bmod4$](unequal-odd-classes.md) and
[$\alpha\equiv1\bmod4$](unequal-parity.md) allow every such finite
list at the required bound. Extra sign prescriptions are allowed
exactly when compatible with at least one winning assignment.
For example $8/23$ works in all eight classes, but it requires
$(p/23)=-1$ by the [first local test](../spectrum/README.md#the-eight-largest-values).
For $1/6<s<7/40$ the same argument
uses the finite cutoff at $s$ and the same local signs. For $s=1/6$
use $\alpha=1$ and impose successively longer initial lists from the
[endpoint criterion](../spectrum/tail.md#6-which-primes-approach-the-lower-endpoint).
At step $j$ choose a larger prime with normalized gap within $1/j$
of $29D_0/8$. This proves simultaneous convergence.

The distinction already appears among the larger slopes. The
slope $8/23$ allows either parity class modulo four, whereas
$7/33$ forces $p\equiv17\bmod24$ eventually. A [finer bound](unequal-parity-cubic.md)
applies to this last class. No prime-values conjecture is needed
to decide the possible residue classes.

## Reproduction

From the repository root run the [checker](check_slope_fibres.py)
with Python 3.9 or later. It reads this table, the existing
[39 atom masses](../spectrum/atoms.csv) and the three standard-library
modules [check_law.py](../spectrum/check_law.py),
[check_spectrum.py](../spectrum/check_spectrum.py) and
[check_weights.py](../spectrum/check_weights.py).
It regenerates the local scores in memory.

~~~sh
python -B -O paper/directional/pairs/check_slope_fibres.py
~~~

~~~text
219 short + 76 long events, 39 slope masses verified
119 positive residue-slope pairs, 23 + 16 slopes
counts in residue order: 27 10 16 10 23 10 9 14
residual at 1 mod 24: 3/268435456, second group including tail: 281/524288
~~~

[SlopeFibres.lean](../../../lean/GrossCrossings/Directional/SlopeFibres.lean)
replays the finite sign tests in
[HeadMass.lean](../../../lean/GrossCrossings/Directional/HeadMass.lean)
one residue at a time. It checks the support, count of 119 positive
combinations, split into 23 and 16, and mass $281/524288$.
The reduction from actual lattice pairs to those tests and the
claims about prime sequences are on paper.
