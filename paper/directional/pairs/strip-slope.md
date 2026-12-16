# Slopes and the logarithmic size of the deficit at the same primes

Write $Z_p=B(p)/p$ and $\Delta(p)=Cp^{3/4}-U(p)$ as in the
[slope classification](slope-fibres.md). The unrestricted and
unequal-minimum maxima need not use the same pair. They use the same
prime. By [the geometric bound (1)](unequal-sharp.md), $\Delta(p)>0$
eventually.

**Input below the transition.** Use the **fixed reduced-class**
version of the [two-interval bound (1)](strip-double.md). Precisely,
for every fixed unit class $a\bmod Q$ and $15/26<\beta<7/12$,
we need, with $L=\log P$ and any fixed $c>0$,

$$
 \#\{P<p\le2P:\ p\equiv a\bmod Q,\ \Delta(p)\le cP^\beta\}
 \gg_{Q,\beta,c} P^{4\beta-11/8}/L^3 .
 \tag{1}
$$

Here $p$ always denotes a prime and $t=3/4-\beta$ in the strip
estimate. A bound summed over all classes would not suffice.

**Consequence.** Fix any reduced class $b\bmod m$ and any cluster
value $s$ of $Z_p$ **within** that class. For each
$15/26\le\beta\le5/8$, every sufficiently large block $(P,2P]$
contains a set of

$$
 P^{g(\beta)+o(1)}\quad\text{such primes},\qquad
 g(\beta)=\min(4\beta-11/8,\ \beta+3/8),
$$

on which, uniformly,

$$
 p\equiv b\bmod m,\qquad Z_p=s+o(1),\qquad
 \Delta(p)=p^{\beta+o(1)} .
$$

For $s>1/6$ one may require $0\le B(p)-sp\ll_s1$.
Thus within this exponent interval the joint cluster set of
$(Z_p,\log\Delta(p)/\log p)$ is the product of the permitted slopes
and the interval. In particular **every** compatible combination of slope and residue
modulo 24 occurs with $\Delta(p)\le p^{15/26+\epsilon}$ for every
fixed $\epsilon>0$, with at least $P^{97/104-o(1)}$ witnesses per
large block. This includes $s=1/6$ in residue 1.

**Proof.** First impose a fixed tolerance $\eta>0$ at the lower
endpoint. In the [finite cutoff, Section 4](../spectrum/proof.md#4-exact-decision-weights-and-convergence)
take threshold $s$ if $s>1/6$ and $1/6+\eta$ otherwise.
Refine a sequence realizing $s$ to one unit class modulo the least
common multiple of $m$ and the cutoff modulus. In the first case
its finite score must be $s$ and the bounded correction follows
throughout the refined class for large primes. In the second case
the score is strictly below the threshold, giving $0<Z_p-1/6<\eta$
throughout the class eventually by the cutoff and the
[lower bound](../limits/ramified.md).

Now fix $15/26<\beta\le5/8$ in this refined class. Below $7/12$
use (1). At $7/12$ use [amplification, Section 4](delay-amplified.md#4-every-slope-survives).
Above $7/12$ use [the class count after (4)](delay-independence.md#4-conditioning-on-a-small-deficit)
with $V=P^\beta$, which satisfies $P^{7/12}L^{1/3}=o(V)$ and
$V=o(P^{5/8}L)$ even at $\beta=5/8$. The last two bounds give
$\gg P^{g(\beta)}/L^2$ for $\Delta(p)\le P^\beta$.
In all cases discard $\Delta(p)\le P^\beta/\sqrt L$. By the
[uniform upper bound (3)](unequal-sharp.md) the discarded count
even without a congruence is

$$
 \ll P^{g(\beta)}
 \begin{cases}
 L^{-4},&\beta\le7/12,\\
 L^{-5/2},&\beta>7/12 .
 \end{cases}
$$

This costs a vanishing fraction and forces the required logarithmic
size from both sides. The same upper bound gives at most
$P^{g(\beta)+o(1)}$ whenever $\Delta(p)\le P^{\beta+o(1)}$.

Finally let $\eta=1/j$ where needed. For $\beta=15/26$ use fixed
$\beta_j\downarrow15/26$ from inside the strip, otherwise keep
$\beta_j=\beta$. Choose increasing thresholds $P_j\to\infty$
so that for all $P\ge P_j$ the step-$j$ bounds give at least
$P^{g(\beta_j)-1/j}$ primes and
$|\log\Delta(p)/\log p-\beta_j|<1/j$. Use step $j$ throughout
$[P_j,P_{j+1})$. Continuity of $g$ proves the claim. This needs
no uniformity in a growing modulus and gives no prescribed speed
for $Z_p\to1/6$, no fixed multiplier at $15/26$, and no attainment
of the [square-root constants](slope-fibres.md).
