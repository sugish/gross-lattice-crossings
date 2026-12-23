# One deterministic choice of torsion points per Gross shape

Can the [three-dimensional transition](three-guide.md) survive when a
lattice comes with one fixed list of points? Yes, for a suitably chosen
list. There is also a sharp obstruction from the finite number of shapes.
We give a finite selection rule using the entire arithmetic sample at
one prime. The choice is independent of the radius. The asymptotics
are uniform on fixed compact intervals of positive parameters.
The [local construction](three-phase.md) uses a single Gram matrix and
has a smaller proven range. A [shortest-axis rule](three-axis.md) behaves
quite differently.

## 1. Statement and scope

Use either law on geometric supersingular classes in
[the Gross transfer](three-transfer.md#1-arithmetic-measure-and-input)
at prime characteristic $p$. In fact the **same** assignment works for
both laws. At each shape choose, up to a common isometry, a point of each exact order
$q_1,q_2,\ldots$, the odd primes in order. Write
$$
 M=2^{m-1},\quad P_m=\prod_{i\le m}q_i,\quad
 a_m=M^{-2}\prod_{i\le m}\frac{q_i^2-1}{q_i^3-1},\quad
 \kappa_3=4\pi/3,\quad C=\frac{\pi^2+16}{2\zeta(3)}.
$$
With the first $m$ points, let $Y$ count signed sums, up to simultaneous
sign reversal, within distance $u=(x/(\kappa_3 M))^{1/3}$ of zero.
Use falling factorials. Let $F_r$ be the average of $(Y)_r$ with the
fixed choices, and $F_r^*$ its average with uniform independent
points given the lattice. All estimates below on $x$ hold uniformly on
each fixed compact subinterval of $(0,\infty)$.

**Theorem.** There is a deterministic rule such that, whenever
$p,m\to\infty$ and
$$
                            p a_m\longrightarrow\infty,                \tag{1}
$$
the following statements hold.

* The perfect score has probability $(1+o(1))C(x/\kappa_3)^2a_m$.
  The strict-majority probability also has its independent-mark
  equivalent in [equation (10)](three-transfer.md#5-relative-accuracy-for-rare-scores).
* For some $c>0$, **simultaneously for $1\le r\le M$**,
$$
        F_r=F_r^*+O(e^{-cm})+o((M)_r a_m).                            \tag{2}
$$
  In particular, for $\lambda_m=2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$,
$$
 \lim \frac{\log F_r}{m}=\max(0,\log(\lambda e/2)).
$$
  Below $2/e$ one has $F_r=x^r+O(e^{-c' m})$ for some $c'>0$.
  At $\lambda=2/e$, from either side,
$$
 F_r=x^r+O(e^{-c' m})+(1+o(1))C(x/\kappa_3)^2(M)_r a_m .            \tag{3}
$$
  Above $2/e$ the last term alone is an equivalent. The same rule
  works at all of the critical offsets, without choosing a new list
  for a new moment.

Conversely (1) is **necessary for the perfect-score equivalent at
every fixed $x>0$**, even with a separate deterministic assignment
for each $(p,m)$. For the exponential rates alone we prove a separate
obstruction in Section 5. Necessity of (1) for just the critical
moment expansion is not claimed.

The construction operates on finitely many integral Gram matrices,
their multiplicities and automorphism weights. It may be very expensive.
It is a selection theorem. Points specified in advance by an embedding
or other natural arithmetic map would require a separate argument.
In particular, the result does not follow by approximating the full
conditional law of the point tuple in total variation.

### The independent inputs

Use the estimates in [Sections 4–6](three-transfer.md#4-independent-marks-and-growing-moments)
and the [Haar two-term expansion](three-window.md#1-the-two-contributions).
They are paper results, with [Pham's Theorem A](https://arxiv.org/pdf/2611.18167v1#page=4)
as the external arithmetic input. The ordinary and exceptional terms have
scales $x^r$ and $(M)_r a_m$. The prime number theorem gives
$$
 \log a_m=-\log P_m-2\log M+O(1),\qquad
 \frac1m\log(M^r a_m)=\log(e\lambda_m/2)+o(1)                         \tag{4}
$$
when $\lambda_m$ stays in a compact subinterval of $(0,\infty)$.
Indeed $\log P_m=m(\log m+\log\log m-1+o(1))$ by partial summation
of $\log q_i=\log i+\log\log i+o(1)$. Thus (1) implies
$m=o(\log p)$, well inside (7) of the transfer note.

For clarity we need a slightly stronger reading of that note above
the transition. For $\lambda_m\to\lambda>2/e$ finite, the comparison
in its Section 4 has error $O(\exp((G_\lambda-c_1)m))$ with
$G_\lambda=\log(e\lambda/2)>0$. Apply the Haar expansion at the two
displaced radii as in Section 6. By (4) and $(M)_r\sim M^r$ both the
comparison error and $x^r$ are little-oh of the exceptional term.
This proves $F_r^*/(M)_r\sim C(x/\kappa_3)^2 a_m$. Bounds separated
from the transition on compact ranges of $\lambda_m$ follow by taking
convergent subsequences. For the subcritical **exponential** error on
such a compact range, a failure of every positive exponent would yield
a sequence with errors larger than $e^{-m/n}$ for $n\to\infty$ and
$m/n\to\infty$, contradicting the sequence-wise bound after extraction.

## 2. A finite maximal estimate

Let $i$ range over a finite population with weights $w_i\ge0$ of sum
one and $w_*=\max_i w_i$. Independently for each $i$, choose from a
finite menu a nonnegative nondecreasing step function $f_i$ on $[0,j]$.
Its distribution can depend on $i$. With $\Delta(t)=\sum_i
w_i(f_i(t)-\mathbb E f_i(t))$,
$$
 \mathbb E\sup_{t\le j}|\Delta(t)|^2
       \le 16 w_*\sum_i w_i\mathbb E f_i(j)^2.                       \tag{5}
$$

**Proof.** Only finitely many argument values need testing. Subtract
an independent copy inside the supremum by Jensen's inequality. Swap
the two copies independently at each site. The triangle inequality
and $(a+b)^2\le2a^2+2b^2$ bound the result by four times
$\mathbb E\sup_t|\sum_i\epsilon_i w_i f_i(t)|^2$ with independent fair signs.
For fixed curves and signs replace each curve by a random single jump of
size $f_i(j)$ whose conditional mean is the curve. For a positive endpoint
use cumulative probabilities $f_i(t)/f_i(j)$ at the ordered test values,
allowing an initial jump. Drop zero curves. This only increases the bound
by convexity. Order the jumps independently of the signs, splitting ties
arbitrarily. The supremum is bounded by the maximal absolute partial sum
of independent signed weights. Doob's $L^2$ inequality bounds its second
moment by $4\sum_i w_i^2 f_i(j)^2$. Average and use $w_i\le w_*$.
This proves (5).

This argument uses classical symmetrization and
[Doob's inequality](https://arxiv.org/abs/1202.0447).
Compare [Anton–Tourky](https://arxiv.org/abs/2312.01265) and
[Clerico–Flynn–Rebeschini](https://arxiv.org/abs/2502.01244) on
monotone processes. The important feature here is the endpoint
**second moment**, which can be as small as the perfect-score probability.

## 3. An arithmetic choice with no random seed

Group the classes by isometry type of the unscaled Gross lattice.
The group size is at most two. The three minima determine the maximal
order type by [Goren–Love, Theorem 1.4 and the discussion on page 2](https://arxiv.org/pdf/2307.16828#page=2).
The type corresponds to a Frobenius orbit by
[Deuring's correspondence](../../recognition/sharp-recognition.tex#L41-L46).
For $p\ge7$ the automorphism orders are $2,4,6$ and the total
inverse-automorphism mass is $(p-1)/24$
([Pham, (3.2)](https://arxiv.org/pdf/2611.18167v1#page=7)).
Consequently each group weight is between $c_0/p$ and $C_0/p$
for absolute positive constants under either sampling law.
We retain the actual weights, not equal weights on the types.

Let $K$ be the largest integer with $p a_K\ge1$, or zero if there is none.
At each type use a Gram representative minimizing the trace among
integral bases and then lexicographically minimizing the entries.
This is a finite search below the trace of any input basis. Sort
representatives by these data. For each representative the menu is
all tuples of nonzero residue triples at $q_1,\ldots,q_K$ in these
coordinates, sorted lexicographically. Different identifications with
the same matrix give isometric marked objects, which give the same scores.
One may continue the tuple beyond $K$ by any fixed nonzero choices.

Here are explicit instructions for choosing one tuple at each site.
First use the product of the uniform menu measures as a **reference**
on assignments. For each $2\le m\le K$ use the least positive $R$ such
that $M^R a_m>(3/4)^m$. Ignore the finitely many initial indices for
which $R<2$ or $2R>M$. For the prefix of length $m$ consider the curves
$$
 \begin{array}{ll}
 (Y)_k,\quad 1\le k<R &\text{with weights }1/k^2,\\
 Z_R,\ Z_{R+1},\ \mathbf 1_{Y=M},\ \mathbf 1_{Y>M/2}
  &\text{each with weight }1,\qquad Z_k=(Y)_k/(M)_k .
 \end{array}
$$
Their argument is $t=(Mu^3)^2$, so $t=(x/\kappa_3)^2$. For each curve
and each integer $1\le j\le K$, use the squared supremum discrepancy
on $[0,j]$ from (5), divided by
$w_*\sum w_i\mathbb E f_i(j)^2$. Omit zero denominators since the entire
curve then vanishes on the reference support. Multiply by the indicated
curve weight and by $1/(j^2(K-m+1)^2)$. Sum over the curves, $j,m$ and
the two weighting laws. Take the lexicographically first minimizer.

All decisions use finite rational data. Indeed, if $D$ is the squared
distance on the unscaled lattice of a rational point to zero, the
corresponding jump occurs at $M^2 D^3/(2p)^2$. A positive definite Gram
matrix bounds the integer search for this distance. Endpoints and jump
values suffice, including simultaneous jumps. No estimate for a prime
count or Sobolev exponent enters this rule.

By (5) the expected objective is bounded by an absolute constant since
the weights are summable. A minimizing assignment satisfies, with
$D_m=K-m+1$,
$$
       \|\Delta\|_{[0,j]}\ll jD_m\,b(f)
                   \sqrt{\mathbb E^* f(j)^2/p},                      \tag{6}
$$
where $\mathbb E^*$ includes the weighted choice of type, and $b(f)=k$
for the low curves and $1$ otherwise. In particular, the construction
is simultaneous in the prefix. Since
$a_m/a_{m+1}=4(q_{m+1}+1/(q_{m+1}+1))\ge12$ we have
$D_m^4\le 2\cdot12^{K-m}\le2p a_m$ and
$$
             D_m/\sqrt{p a_m}\ll (p a_m)^{-1/4}.                    \tag{7}
$$
The elementary fourth-power bound follows by checking $D_m=1,2$ and
using $(1+1/D_m)^4\le(3/2)^4$ thereafter.

## 4. Why two consecutive scores suffice

Fix $j$ large enough for the desired compact interval. From the
definition of $R$ and (4), $R=O(\log m)$ and
$$
 \frac{3}{4e}+o(1)\le\lambda_{R-1}\le\frac{3}{2e}+o(1),
 \qquad
 \frac{3}{e}+o(1)\le\lambda_{R+1}\le\frac{6}{e}+o(1),                \tag{8}
$$
where $\lambda_k=2^{k-1}/(m\log m)$. Indeed $M^{R-1}a_m$ lies
between $(3/4)^m/M$ and $(3/4)^m$, with the lower endpoint excluded.
Inserting $\log a_m$ first gives the size and bounded offset of $R$
from $\log_2(m\log m)$, so (4) applies.

**Low orders.** For $k<R$, $(Y)_k\le(Y)_{R-1}+(R-1)!$ and
$(Y)_k^2\le M^k(Y)_k$. By the subcritical independent law in (8) the
second moment is at most $M^{R-1}\exp(o(m))$ at the endpoint $j$.
Use (6), (7) and $M^{R-1}a_m\le(3/4)^m$. The discrepancy is at most
$\exp((\frac12\log(3/4)+o(1))m)$, uniformly over all low orders.

**Two pivot orders.** The independent law at $R+1$ and the perfect
probability give
$$
 \mathbb E^*Z_{R+1}\sim\Pr^*(Y=M)\sim C(x/\kappa_3)^2a_m.
$$
For $Y\ge2R$, $Z_R\le Y/M$ and
$Z_{R+1}=Z_R(Y-R)/(M-R)\ge Z_R Y/(2M)$. For $Y<2R$ use
$Z_R\le(Y/M)^R$. Hence
$$
 Z_R^2\le2Z_{R+1}+(2R/M)^{2R},\qquad (2R/M)^{2R}=o(a_m).
$$
The last estimate follows from $R\log M=\log(1/a_m)+O(m)$.
At the endpoint $j$, each of the four remaining curves has second
moment $O_j(a_m)$, using also the majority equivalent. Equations (6)
and (7) give discrepancy $O_j(a_m(p a_m)^{-1/4})=o(a_m)$ for each.
This absolute accuracy for $Z_R$ matters even when its main term is
larger than $a_m$.

**All higher orders.** For $R+1\le r\le M$,
$\mathbf 1_{Y=M}\le Z_r\le Z_{R+1}$. The expectations of the two
ends agree to $o(a_m)$ for both the independent and the selected
laws. This proves (2). Apply (4) and the independent estimates to get
the stated conclusions, including (3). Below the transition the
additional term $(M)_r a_m$ is exponentially small. At the boundary
it can have either relative size.

## 5. Obstructions from the size of the sample

Suppose the equivalent holds for every fixed $x>0$.
If $p a_m$ stays bounded by $L$ along a subsequence, choose a fixed
$x>0$ so small that $2C(x/\kappa_3)^2 L<c_0$. The predicted equivalent
is then less than half the least positive atom. Every deterministic
perfect-score probability is zero or at least $c_0/p$. This proves
the necessity assertion. In particular the first-order boundary for the
joint profile is $m\log m\sim\log p$, with the finer test (1) needed
at equality. The independent model alone can go considerably further.

Even without the perfect-score assertion, a rule giving the exponential
rates at **two consecutive supercritical orders** $r,r+1$ on the same
sample must satisfy
$$
               \log p\ \ge\ (1-o(1))m\log m.                        \tag{9}
$$
Indeed, assume $\lambda_m\to\lambda>2/e$ is finite. Subtract the rates
to get $F_{r+1}/F_r=\exp((\log 2+o(1))m)$. This quotient is a weighted
average of $Y-r$ over samples with $Y\ge r$. Some sample therefore has
$Y-r$ at least this large. Its contribution to $F_r$ is at least
$(c_0/p)(F_{r+1}/F_r)^r$. Now $r\sim\log m/\log 2$ and
$\log F_r=O(m)$, proving (9). In particular, no deterministic rule
recovers the whole rate law in the full logarithmic range of the
independent experiment. For a sequence without a limiting ratio one
can take $r$ just above a fixed supercritical target and pass to a
convergent subsequence of the resulting ratios.

## 6. What the finite checks test

[The small selector](check_three_selector.py) exhausts a related finite
optimization on the six types at $p=59$. It uses equal type weights,
two prefixes and three scores with equal objective weights, extending
the radius to the last jump. It checks the optimization and the handling
of simultaneous jumps. It is not the asymptotic sample in the theorem.
[The menu replay](check_three_marks.py) independently compares all
mixed-radix codes with the product of residue choices on two of the
forms. Neither computation is used to prove a limit.

## 7. Which implications have been formalized?

The [simultaneous estimate](../../../lean/GrossCrossings/Directional/ThreeSimultaneous.lean)
combines (5) with the bound 48 on the total test weight. It proves (6)
with factor 28 for all the listed tests and all real arguments in
each interval, for any minimizer on the positive support. The input
curves are nonnegative and monotone. The two sets of site weights
each have an explicit upper bound. The Gross application must supply
the menus, weights, and curves and show that the given weights are
normalized and bounded by a constant times $1/p$.

[The pivot window](../../../lean/GrossCrossings/Directional/ThreePivot.lean)
uses the logarithmic prime-product asymptotic in Section 1.
[Low orders](../../../lean/GrossCrossings/Directional/ThreeLowOrders.lean)
use the independent endpoint estimate and the discrepancy budget.
[The pivot square](../../../lean/GrossCrossings/Directional/ThreePivotSquare.lean)
passes from the next normalized score to a second moment.
[The high-order squeeze](../../../lean/GrossCrossings/Directional/ThreeSandwich.lean)
needs the reference gap and both endpoint errors. The two obstructions
in Section 5 are formalized [for atoms](../../../lean/GrossCrossings/Directional/ThreeAtoms.lean)
and [for consecutive rates](../../../lean/GrossCrossings/Directional/ThreeRatio.lean).

[ThreeTransition.sample_limit](../../../lean/GrossCrossings/Directional/ThreeTransition.lean)
combines the [uniform estimate](../../../lean/GrossCrossings/Directional/ThreeAllOrders.lean)
with the [critical order range](../../../lean/GrossCrossings/Directional/ThreeOrderRange.lean),
the [rare contribution](../../../lean/GrossCrossings/Directional/ThreeRareOrders.lean)
and its [exponential rate](../../../lean/GrossCrossings/Directional/ThreeExceptionalRate.lean).
For a positive finite limiting ratio $\lambda$ it gives relative error
$o(1)$ in the two-term formula and
$\lim m^{-1}\log F_r=\max(0,\log(\lambda e/2))$. It also recovers the
[leading coefficient](../../../lean/GrossCrossings/Directional/ThreeSelectedLimit.lean)
when $\lambda>2/e$. The theorem takes the prime-product asymptotic,
the sample-size and pivot conditions, the low-order bounds from (6),
three endpoint error budgets, the reference gap and the independent
two-term estimate as inputs. Verifying those inputs for the arithmetic
sample still requires the paper argument.
