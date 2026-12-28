# From frequency estimates to prime endpoint bounds in Lean

The [two-test argument](prime-endpoint-v20.md) has two conclusions.
For the full box the lower bound concerns error about the prescribed
main term. For the blocks selected modulo three it concerns variance
about the empirical mean of the high frequencies. The Lean theorems
derive both conclusions from explicit estimates on the other two
frequency ranges. They do not establish those estimates for the boxes
of the paper.

## What to supply

The entry points are `Family.unrestricted` and `Family.modThree` in
[EndpointLimitFamily.lean](../../lean/GrossCrossings/Directional/EndpointLimitFamily.lean).
All definitions below are in `GrossCrossings.Directional.EndpointLimit`.
For each real $P$ and integer $n$ supply a finite set of rows
$(a,b,u,x,y)$ with $D=ab-u^2$ positive and odd, weights $w$ and
cutoffs $z\le Q$. The rows, weights and cutoffs may vary between
the short intervals in $(P,2P]$. In the application use the prescribed
primitive blocks, parity and support in each interval and
$w=\phi((x,y)/U)$. Both tests use exactly the same rows.

Take $w\ge0$ on the prime samples and constants $A\ge0$, $A^2<B$.
For $w,w^2$ respectively let $m$ be $A,B$ in the full family.
For the restricted family multiply each by
$(2/13)\mathbf1_{p\equiv2\bmod3}$.
For each test and family the two input estimates, with some $C\ge0$
and $\delta>0$ for all large $P$, are
$$
 |L(p)-m(p)|^2\le C P^{-\delta}\quad(P<p\le2P,\ p\text{ prime}),
 \qquad
 \sum_{n\in I}|M(n)|^2\le C P^{-\delta}\#I .
$$
Here $L,M$ are the low and middle Fourier sums. The second estimate
is over all integers in each set of a finite disjoint partition of
$(P,2P]\cap\mathbb N$. The restricted theorem also assumes the
proportion of primes in $(P,2P]$ congruent to $2$ modulo $3$ tends
to $1/2$.

## What Lean proves

1. [Integer rows](../../lean/GrossCrossings/Directional/EndpointLimitRows.lean).
   The divisibility test $D\mid 2n+bx^2-2uxy+ay^2$ equals the sum of
   three Fourier bands by character orthogonality. The bands split at
   $z,Q$ using $D/\gcd(D,j)$ for each $j\bmod D$. The restriction
   $a=b=-1$, $u\ne0$ modulo three forces the reduced congruence
   $2p=(x+uy)^2$ modulo three. The finite local calculation gives
   $(2/26)\cdot3\cdot(6/9)=2/13$ on the active class and zero on
   the other prime class. This checks the local factor separately
   from the uniform low-frequency estimate.

2. [Removing the two bands](../../lean/GrossCrossings/Directional/EndpointLimitBands.lean).
   Summing over the partition gives at most $2CP^{1-\delta}$.
   An [elementary lower bound on the dyadic prime count](../../lean/GrossCrossings/Directional/ArrivalRealPrimes.lean)
   reduces the prime mean square to $O(P^{-\delta}\log P)$.
   Combining the two error bounds proves (P4) simultaneously for the
   test and its square.

3. [Perturbation and limits](../../lean/GrossCrossings/Directional/EndpointLimit.lean).
   For a real target $x$, complex observation $g$, arbitrary complex
   centre $m$ and $0<q<1$, the proof uses
   $$
   q(x-\Re m)^2\le |g-m|^2+\frac{q}{1-q}|g-x|^2 .
   $$
   This permits centres varying with the sample, including the empirical
   means. The lower limit takes values in the extended reals, so the
   argument needs no a priori upper bound on the second moments.

4. [Simultaneous tests](../../lean/GrossCrossings/Directional/EndpointLimitPair.lean).
   With $r(c)>0$ defined by $(cA+r(c))^2=cB-r(c)$, the finite
   inequality (P3) yields (P1), a lower bound $r(1)^2$ for the lower
   limit of the **sum of two uncentered second moments** of the high
   frequencies. For the selected blocks one class has no hits. The
   two-class contrast yields (P2), a lower bound $r(2/13)^2/4$ for
   the lower limit of the **sum of two empirical variances** of the
   restricted high frequencies.

Neither theorem asserts positive empirical variance of the original
unrestricted counts. The prime progression asymptotic, the two
frequency estimates for the particular shrinking boxes and their
identification with the geometric lattice statistic remain separate
from these Lean results.

## The prime progression input

In [EndpointLimitPNT.lean](../../lean/GrossCrossings/Directional/EndpointLimitPNT.lean),
`PNTThree` asserts that for every fixed $a\in\mathbb N$ coprime to
$3$, as the real variable $x$ tends to infinity,
$$
 \frac{\log x}{x}\,
 \#\{p\le x:\ p\text{ prime},\ p\equiv a\pmod3\}
 \longrightarrow \frac{1}{\varphi(3)}=\frac12 .
$$
Given this statement, `share_from_pnt` subtracts the counts at $P$
from those at $2P$ for $a=1,2$. For $P>3$ these two classes partition
the primes in $(P,2P]$. Their sum supplies the denominator, without a
separate prime number theorem or any estimate on shorter intervals.
The resulting limit supplies the proportion required by `Family.modThree`.

In the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib.lean#L5793-L5813),
`PNTThree` remains a hypothesis. The [upstream theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html#Nat.tendsto_card_prime_modEq_mul_log_div_atTop)
in [WeakPNT.lean](https://github.com/leanprover-community/mathlib4/blob/721a56f76fb1d797cc754c3c565eaed9e71ac5d6/Mathlib/NumberTheory/LSeries/WeakPNT.lean)
specializes to this statement at $q=3$. The present build checks the
implication from `PNTThree` and does not import that upstream module.
