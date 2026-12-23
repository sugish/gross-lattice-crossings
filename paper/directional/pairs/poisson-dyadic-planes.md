# Rare counts among the completions of a Gross plane

This is a transfer of the [Haar tail estimate](poisson-dyadic-tail.md).
The experiment samples one unoriented plane uniformly and counts how many
of its completions pass a threshold. There is no factorial weighting.
The iterated limit uses the fixed-level correspondence. A simultaneous
limit needs an error small compared with the tail probability itself.

## 1. Statement and inputs

Let $K$ be the product of the first $m$ odd primes $\ell_i$, and
$M=2^{m-1}$. This $K$ is the layer index called $k$ in the
[plane model, §§1–3](poisson-planes.md#1-sample-and-result).
Take a prime $p>3$ with $p\nmid K$. Choose content $g=1$, or take
$g=4$ when $Kp\equiv3\bmod4$. Use the retained planes of that model,
with second squared minimum $e<p/K$. For each completion $X$ write
$h_X$ for its first positive primitive representation difference against
any other completion of the plane. Put
$$
 Y_x=\#\left\{X:\frac{\pi M}{2\sqrt{Kp}}\left(h_X-\frac pK\right)\le x\right\},
 \qquad u_x=\sqrt{\frac{x}{\pi M}} .
$$
By [the distance identity (1)](poisson-planes.md#2-from-planes-to-marked-shapes-at-fixed-level)
this counts labels hitting the closed disk of radius $u_x$ on the
unit-area torus. The count is invariant under a change of label origin.

Keep the hypotheses on $m,r,k$ in the Haar estimate, in particular the
first critical window and its central range of $k$. Write
$$
  2^{k-1}<n\le 2^k,\qquad \tau=n/2^k,\qquad
  b_k=[t^k]\prod_{i=1}^m\frac{\ell_i+t}{\ell_i+1},\qquad
  L_k=\frac6{\pi^2}\frac{b_k}{M2^k}.
$$
Use the following input for $1/2\le x\le2$, uniformly over the specified
thresholds and for each of the two Haar shift laws below,
$$
  H_x:=\Pr_{\rm Haar}(Y_x\ge n)
       =(1+o(1))x^2\tau^{-3}L_k.                              \tag{H}
$$
By [the moving-center argument](poisson-dyadic-tail.md#8-moving-beyond-the-central-standard-deviations)
one can take any $k/m\to\theta=\log2-\log(1+d_*)$ while retaining
the critical relation between $m$ and $r$. This growth condition
alone would not justify (H).
Here $(1+d_*)\log(1+d_*)-d_*\log d_*=\log2$.

Let $P_{p,K,g}(x,n)$ denote the probability of $Y_x\ge n$ in the
retained Gross sample. Then
$$
  \lim_{m\to\infty}\ \lim_{\substack{p\to\infty\\g\ {\rm available}}}
       \frac{P_{p,K,g}(x,n)}{x^2\tau^{-3}L_k}=1
       \qquad (1/2\le x\le2).                                 \tag{1}
$$
For simultaneous limits the same ratio tends to one uniformly for
$x$ in each compact subinterval of $(1/2,2)$ under the conditions
in §3. This includes $x=1$. At the endpoints a simultaneous argument
would need (H) on a slightly larger interval.

**Scale.** In this range $L_k=K^{-\theta+o(1)}$. Indeed
$\log K\sim m\log m$ and $\ell_m=O(m\log m)$ by the prime number
theorem. Selecting just the first $k$ indices and bounding the
remaining failure probabilities from below by $1/2$ gives
$b_k\ge 2^{-(m-k)}(\ell_m+1)^{-k}$. Each summand is at most $1/k!$,
so $b_k\le2^m/k!$. These bounds give the same leading logarithm.
In particular the loss from conditioning on the determinant component,
$c_1=4M$ or $c_4=2M$, is $K^{o(1)}$.

## 2. Fixed layer first

For each fixed $K$ use [the fixed-level proof](poisson-planes.md#2-from-planes-to-marked-shapes-at-fixed-level),
which applies [Einsiedler–Lindenstrauss–Michel–Venkatesh, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
to the full torus packet. The fixed determinant restriction and passage
to marked shapes give Haar probability with a uniform exact-order mark
modulo the label symmetries. Retention discards a vanishing fraction,
and each retained unoriented plane accounts for two proper classes.
By [primary decomposition](poisson-planes.md#3-the-full-orbit-and-the-second-limit)
the inputs have independent uniform exact orders $\ell_i$. In basis
coordinates the independent common shift is uniform on nonzero
two-torsion for $g=1$ and is zero for $g=4$.

For fixed $x>0$ the threshold has Haar probability zero of being hit
exactly. Indeed for each candidate lift of each label, the squared
length on the space of determinant-one Gram matrices is a nonconstant
real analytic function of shape. There are only countably many lifts,
all nonzero since the mark has order greater than one. Thus for each
$n$ the count event is a continuity set. Convergence is even uniform
in $x$ on the compact interval at fixed $K$, by monotonicity and
continuity of the limiting distribution function, with only finitely
many $n$ to consider. The inner limit in (1) therefore has numerator
$H_x$. Now apply (H).

## 3. Simultaneous limits

Use the two measures of [the level argument, §§4–5](poisson-level.md#4-conditioning-and-the-population).
Before conditioning, suppose the torus probability and Haar probability
differ on smooth compactly supported marked tests by at most
$C\mathcal E\mathcal D_j$, uniformly in the support, with fixed derivative
order $j$. Here the tests include the determinant restriction $E_g$,
extended by zero. Its mass under each measure is $1/c_g$. Write
$\nu^*,\mu^*$ for the corresponding conditional probabilities, before
the geometric retention event $R$ in the arithmetic sample.
On the entire marked space define the measurable event
$$
 R=\left\{2\sqrt{Kp}\left(s^{-2}+\beta^2s^2\right)<p/K\right\},
$$
where $(s,0),(\beta s,1/s)$ is a reduced basis up to isometry.
The expression in parentheses is the second squared minimum of
the unit-area lattice, independent of boundary choices. Thus this
definition agrees with retention on the arithmetic support.

**Sufficient conditions.** Along the chosen sequence suppose
$$
 \frac{\sqrt p}{K^{3/2}M}\longrightarrow\infty,\qquad
                         c_g\mathcal E=o(L_k).                 \tag{2}
$$
For uniformity over a range of $k$, use the minimum of $L_k$ in (2)
over that range. At the jump the smaller scale is $L_{k+1}$.
Thus applying (1) at both thresholds gives the ratio $8\,2^{-r}$
up to relative $o(1)$ in the iterated limit, and also under (2)
when imposed for both thresholds.

Choose $\lambda\to\infty$ so slowly that
$\lambda^2 M=o(\sqrt p/K^{3/2})$ and a smoothing radius
$\epsilon\downarrow0$ so slowly that
$D_m=c_g\mathcal E\epsilon^{-j}=o(L_k)$.
For example, for the power savings of §4 one can take $\lambda=M$
and $\epsilon=1/M$.

**Relative cusp bound.** Here $s$ is the shortest length. For either
shift law and $\lambda\ge2$, for $m$ sufficiently large,
$$
 \mu^*(Y_x\ge n,\ s\le u_x/\lambda)\le \lambda^{-2}H_x.        \tag{3}
$$
Indeed on this part of the cusp use the reduced basis
$(s,0),(\beta s,1/s)$, with $|\beta|\le1/2$. Replace $s$ by $\lambda s$
while keeping $\beta$ and all basis coordinates of the marks and
shift fixed. The map is injective off null boundaries and stays in the
cusp since $\lambda s\le u_x<1$. Every old hit has a lift with vertical
distance at most $u_x$. Its vertical distance becomes at most
$u_x/\lambda$. Rounding horizontally by the new first lattice vector
gives horizontal distance at most $\lambda s/2\le u_x/2$. Thus the
new point still hits. The conditional coordinate law is the same
at both shapes. Haar density is $6s\,ds\,d\beta/\pi$, so the image
has $\lambda^2$ times the mass. This proves (3). This argument uses
the actual two shift laws. A shape-dependent choice of shift would
require a separate check.

**Sandwich.** Put $x_\pm=xe^{\pm2\epsilon}$ and
$C=\{s\ge u_{x_-}/\lambda\}$. Use the positive real convolution
$S_\epsilon$ of [the truncation argument](poisson-level.md#population-and-truncation),
which distorts lengths by factors between $e^{-\epsilon}$ and
$e^\epsilon$. A point smoothing into $C$ has inverse squared shortest
length $O(\lambda^2 M)$, so it lies in $R$ by (2) and the height
formula there. With $F_x=1_{\{Y_x\ge n\}}$, on the arithmetic support
$$
 S_\epsilon(1_C F_{x_-})\le1_R F_x\le S_\epsilon F_{x_+}.
$$
The first inequality uses inclusion of all contracted hits in the
original disk. The second uses inclusion of all original hits in the
expanded disk. Only bounded indicator tests occur. For the upper
comparison one may first impose any finite height cutoff and pass to
infinity by monotone convergence, since the derivative estimate
$O(\epsilon^{-j})$ is independent of that cutoff.

Haar stationarity, (3) and the smooth comparison now give
$$
 (1-\lambda^{-2})H_{x_-}-O(D_m)
 \le \nu^*(1_R F_x)\le H_{x_+}+O(D_m).
$$
The same lower comparison with $1_C$ gives
$\nu^*(R)\ge1-O((M\lambda^2)^{-1}+D_m)$ by Haar cusp area.
This guarantees nonemptiness. Only a relative $o(1)$ loss in the
denominator is needed. Divide by $\nu^*(R)$ and apply (H) at both
$x_\pm$. The main terms change by factors $e^{\pm4\epsilon}$, and
$D_m=o(L_k)$ gives the desired relative error. The single factor
$c_g$ in $D_m$ accounts for conditioning both probabilities on
components of the same mass.

## 4. Choices of level and kernel

**Using the stated external theorem.** Since $K$ is squarefree, the
[marked level estimate](poisson-mark-level.md#4-uniform-estimate-and-growing-moments)
allows $\mathcal E=(Kp)^{-\delta}(4K)^{4\beta}$ for fixed
$\delta,\beta>0$. It uses [Venkatesh (2010), §7.1, Theorem 7.1](https://arxiv.org/pdf/math/0506224#page=47)
for the full quadratic torus before conditioning. The cited source
omits its proof. The [review of the input](level-review-v09.md)
explains the role of the principal level. In particular no numerical
value of either exponent is assumed.

For $K\le p^\eta$ the two strict inequalities
$$
 0<\eta<1/3,\qquad \eta(4\beta+\theta)<\delta(1+\eta)           \tag{4}
$$
suffice. Indeed with $\epsilon=1/M$, $D_m/L_k$ is at most a constant
times $K^{4\beta+\theta-\delta(1+1/\eta)+o(1)}$. The exponent $\theta$
comes from the reciprocal probability. There is no factor $M^r$
from a factorial statistic. As a concrete example, take any admissible
prime $p\ge K^m$ at step $m$. This works eventually for every fixed
pair of positive exponents in the cited estimate. For content four
choose $p\equiv-K\bmod4$. Both odd residue classes contain arbitrarily
large primes.

**Separate numerical targets.** Suppose instead that the
[spectral audit, §9, (S′)](poisson-spectrum.md#9-a-second-audit-using-the-prime-part-of-the-quadratic-twist)
is justified with the [marked stabilizer of §7](poisson-spectrum.md#7-numerical-implications-to-check-separately).
It has $q=4K$, $\kappa=K$ and index at most $q^2$. The event is
invariant under that stabilizer because it uses the whole orbit.
Take the smoothing kernel invariant under conjugation by rotations.
For fixed arbitrarily small $\xi>0$ this gives a proposed cost
$$
 \mathcal E\ll_\xi(Kp)^\xi
  (K^{5/4}p^{-1/16}+K^{3/2}p^{-1/8}+K^{19/16}p^{-1/16}).
$$
Thus $\eta<1/(20+16\theta)$ would suffice. The first term is
restrictive. Strictness allows $\xi$ to be chosen small.

If the proof of (S′) works with the $L^2$ Sobolev norm
$\|(1+\Delta)^a\Phi\|_2$ immediately before its replacement by a
supremum norm in [§6](poisson-spectrum.md#6-summing-the-spectrum),
one obtains a further saving. Before smoothing, each event test
$c_g1_{E_g}1_{\rm cut}F_{x_\pm}$ has squared Haar norm at most
$c_gH_{x_\pm}$. Derivatives fall on the real kernel, so by Haar
invariance and the triangle inequality the smoothed Sobolev norm
is $O_a(\epsilon^{-2a}\sqrt{c_gH_{x_\pm}})$. The mass test costs
$O_a(\epsilon^{-2a}\sqrt{c_g})$ and needs only an $o(1)$ discrepancy.
With $\epsilon=1/M$ the event errors relative to $L_k$ now cost at
most $\mathcal E K^{\theta/2+o(1)}$. This would allow
$\eta<1/(20+8\theta)$, including $\eta=1/24$. Indeed $d_*>1/4$ by
substitution in the defining increasing function, so
$\theta<\log(8/5)<1/2$. Both numerical ranges depend on the
unverified spectral steps. Neither follows from the starred sup
norm in Venkatesh's statement.

## 5. What the Lean comparison takes as input

The [relative transfer lemmas](../../../lean/GrossCrossings/Directional/SignFiberDyadicTransfer.lean)
use the opposite measure letters to the level argument. Their
arithmetic measure is $\nu^*$ here and their Haar measure is $\mu^*$.
Use `Sample Ω (m-1)` for $m$ inputs, the unrestricted length
set, $B=x^2\tau^{-3}L_k$ and $b=1$. In `iterated`, index the
admissible primes at each fixed layer by an increasing sequence.

For `relative` and `Certificate.relative_bound`, use log-radius
shift $\epsilon$, lower-test cutoff $c=u_{x_-}/\lambda$ and
upper-test cutoff $d=0$. The upper test is justified by exhaustion
as in §3. The height formula gives `keep` on the full marked
space since $s\ge e^{-\epsilon}c$ implies $s^{-2}=O(\lambda^2 M)$
and $s^2$ is bounded. The condition `cover` follows from $d=0$. For labelwise distortion transport a chosen origin
of the label orbit with the real action. All primary components
move with the same frame, and changing the reduced basis only changes
their coordinates. Averaging over origins leaves both indicators
unchanged. The three smooth errors can all be taken to be $O(D_m)$.
Use $\Delta=O((M\lambda^2)^{-1}+D_m)$ for the missing mass and
$\mathrm{lost}\le\lambda^{-2}H_{x_-}$ for the lost event.
Thus $(\mathrm{lost}+O(D_m))/B\to0$ while $\Delta\to0$.
These are the different costs in `simultaneous`.

There is also an example satisfying the stronger sufficient condition
in `simultaneous_uniform`. At $x=1$, take $p\ge K^m$,
$\epsilon=1/M$ and $\lambda=\sqrt{K/M}$. The lower height bound
required for retention costs $O(K)$ in inverse squared shortest
length, and the entire omitted Haar mass is $O(1/K)=o(B)$.
In contrast, choosing $\lambda=M$ does not give that last estimate
from cusp area alone. This is why (3) is useful.

The [dilation proof](../../../lean/GrossCrossings/Directional/SignFiberDyadicCut.lean)
derives the lost-mass inequality from a product decomposition in
the cusp. Its specialization at cutoff $M^{-2}$ gains a relative
factor $M^{-2}$, and the theorem `simultaneous_fourth` uses that
gain. Identifying this product measure with the actual marked Haar
measure, verifying the arithmetic identification and the effective
tests, and proving (H) for that measure remain outside these Lean proofs.
