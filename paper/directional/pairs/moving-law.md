# Can sparse samples detect a prime gap law?

Fix $c>0$. Among the primes keep only

$$
 \mathcal A_c=\{p:(B(p)/p-1/6)\log p<c\}.
$$

The proportion kept tends to zero. Use the same [normalized deficit](gap-inversion.md)
on the full set and the sparse sets,

$$
 V_p=\frac{26}{7}\frac{Cp^{3/4}-U(p)}{2M\lambda p^{5/8}\log(\lambda p^{1/8})},
 \qquad M=\frac4{\sqrt3},\quad C=\sqrt{16M/13},\quad\lambda=\sqrt{C/M}.
$$

Here $B$ and $U$ are the maxima over all pairs and over pairs with
unequal minima, respectively. Discard finitely many initial primes so
that $V_p\ge0$. All samples below are uniform on the indicated primes.

## Two choices of the cutoff suffice

**Theorem.** Fix any two distinct positive constants $c_1,c_2$ and
a probability measure $\nu$ on $[0,\infty]$. As $P\to\infty$ the
following assertions are equivalent.

1. $V_p$ converges in law to $\nu$ on the primes $p\le P$.
2. $V_p$ converges in law to $\nu$ on $p\le P$ in $\mathcal A_c$ for
   both $c=c_1$ and $c=c_2$.

In fact the first assertion implies convergence on **every** fixed
sample $\mathcal A_c$. For the converse we use two samples to handle
a possible exceptional real zero. We do not claim two are necessary.

Thus the usual conjecture that consecutive prime gaps divided by
the logarithm of the left prime have a mean-one exponential law
is equivalent to the same exponential prediction for $V_p$ on
both sparse samples. This follows by [gap inversion](gap-inversion.md),
which also gives the general correspondence of laws, including
possible mass at infinity. The equivalence is unconditional and
ineffective. No exponential law is asserted here.

These are **initial segments**. The [comparison on blocks](regular-blocks.md)
is different. With a moving cutoff it omits a density-zero set of
dyadic blocks. Section 4 below gives a separate one-sample result
under a uniform gap for real zeros.

## 1. A single possible decrease in the real-zero factor

Take $0<c_1<c_2$. Put $v_c(y)=\log y/(6c)$,
$W_c(y)=2^{-N_{v_c(y)}}$ with [inclusive cutoffs](../spectrum/windows.md#moving-the-cutoff-between-integers).
This weight is nonincreasing, is $P^{-o(1)}$ at $P$, and varies
by a bounded factor on $[P,2P]$. In fact, uniformly for integral
$j\ge0$ with $P/2^j$ sufficiently large,

$$
 W_c(P/2^j)/W_c(P)\ll_c 2^{j/2}.                                  \tag{1}
$$

The difference of the two counts is bounded by the number of primes,
with repetitions, in four intervals of total length $34j\log 2/(6c)$.
Every interval of length $H$ contains at most $\epsilon H+O_\epsilon(1)$
primes, uniformly in its origin. Count integers coprime to a fixed
product $m$ of the first primes with $\varphi(m)/m<\epsilon$, and
add the primes dividing $m$. Choose $\epsilon$ sufficiently small
in terms of $c$.

We work between $P^{4/5}/2$ and $2P$. Use **one modulus** for both
constants and this entire range. Take $Q$ to be $24$ times all primes
from $5$ through $100(1+v_{c_1}(2P))$. It is eight times an odd
squarefree integer with $P^+(Q)\ll\log Q$ and
$\log Q\sim(100/(6c_1))\log P$. By [the cutoff description](joint-windows.md#1-holding-the-residue-conditions-fixed)
both cosets in every test pull back to cosets modulo $Q$ of the same
indices. All primes being counted are units. Take the exceptional
region of [the polynomial-height estimate](twisted.md) once, large
enough in height for the entire argument.

Let $R_v$ denote the [common square modulus](../spectrum/all-primes.md#1-which-zeros-can-decrease-the-count)
with the cutoffs taken at real $v$. It increases by divisibility.
If the exceptional primitive character exists, let $d$ be its
conductor and $1-\delta$ its real zero. Define

$$
 \Omega_c(y)=
 \begin{cases}
  1-P^{-\delta} & \text{if the exception exists and }d\mid R_{v_c(y)},\\
  1 & \text{otherwise}.
 \end{cases}                                                       \tag{2}
$$

Each $\Omega_c$ is nonincreasing with at most one drop. The position
of that drop in the **variable $v$** is the same for the two tests.
The lower bound $\Omega_c(y)\ge P^{-o(1)}$ follows from Siegel's
bound, as in [the prime estimate](simultaneous-all.md).

Consider any block $(Y,2Y]$ in the indicated range. Outside cutoff
bands containing $O_c((\log P)^4)$ integers it splits into $O_c(1)$
intervals $I$ with fixed cosets. Denote by $d_I$ the sum over the
two branches $E$ of $(1-s_E Y^{-\delta})/h_E$, with $h_E$ the
index and $s_E$ the coefficient of the exceptional character in the
expansion of $h_E\mathbf1_E$, zero if absent. Omit the exceptional
term throughout when necessary. Then for $y\in I$,

$$
 d_I\asymp_c W_c(y)\Omega_c(y).                                   \tag{3}
$$

Indeed the first branch selects the squares modulo $R_v$ and
nonsquares modulo seven. Its reciprocal index is $2^{-9}W_c(y)$.
The second has at most this reciprocal index and lies in the common
squares. If $d\mid R_v$, both signs are positive and
$1-Y^{-\delta}\asymp1-P^{-\delta}$ since $\log Y\asymp\log P$.
Otherwise the first coefficient is zero or negative. A character contributing
on the first branch then has to involve seven, giving the negative sign.
The factor on that branch is between one and two, and that on the
second branch is at most two. This proves (3).

## 2. Local comparison with the same residue test

Let $\pi(J)$ and $A_c(J)$ count all primes and selected primes
in an interval $J$. Subscript $t$ adds the condition $V_p\le t$.
For each finite $t\ge0$, uniformly for $J\subseteq I$,

$$
 \begin{aligned}
 A_c(J)&=d_I\pi(J)+o(d_I Y/\log Y),\\
 A_{c,t}(J)&=d_I\pi_t(J)+o(d_I Y/\log Y).                         \tag{4}
 \end{aligned}
$$

Apply [integer grid comparison](regular-blocks.md#2-an-integer-grid-and-arbitrary-unions-of-cells)
to each fixed branch on the **entire block** before restricting
to $J$. It compares all unions of $O(Y^{1/8}/\log Y)$ intervals,
including their intersections with $J$. The
[threshold argument](regular-blocks.md#3-comparing-all-thresholds)
works on each branch, since the construction errors save a power
and the boundary bands have uniformly small probability.
Replacing the deficit divided by $p^{5/8}\log Y$ by $V_p$ only
requires a constant rescaling and a relative $O(1/\log Y)$ change
of threshold, covered by the same bands. Uniformity in $Y$ follows
from the [compact range of modulus exponents](simultaneous-all.md#1-the-prime-estimate),
since $\log Q/\log Y$ stays in a fixed compact subset of $(0,\infty)$.
Equivalently one may pass to a subsequence where this ratio converges.
Formula (4) is an absolute estimate on the scale of the block, even
for a very short $J$.

## 3. The two transfers

Fix a finite continuity point $t$ of $\nu$ and set $b=\nu([0,t])$.
Use the discrepancies $\pi_t-b\pi$ and $A_{c,t}-bA_c$.

**From all primes to one sample.** Suppose the first assertion
holds. On every subinterval of $(Y,2Y]$ the full discrepancy is
$o(Y/\log Y)$ by subtracting initial segments. By (4) the selected
discrepancy on $I$ is $o(d_I Y/\log Y)$. Even if $I$ is very short,
we have

$$
 d_I Y/\log Y\ll_c A_c((Y/2,Y])\quad (Y\ge P^{4/5}).            \tag{5}
$$

Indeed on every piece of that previous block the density is at
least a constant times $d_I$ by monotonicity in (3). Sum the first
estimate in (4) there. To avoid any issue with an error from a
larger density, take one of its boundedly many pieces of length
$\gg_c Y$, and use the prime number theorem there.

Use successive blocks $(Y,2Y]$ with $Y=P/2,P/4,\ldots$ while
$Y\ge P^{4/5}$. Their previous blocks are disjoint. By (5) the
sum of the errors is $o(A_c((0,P]))$. The cutoff bands and the
omitted $O(P^{4/5})$ integers are negligible by the
[all-interval lower bound](../spectrum/all-primes.md).
This proves the forward implication.

**From two samples to all primes.** Fix
$0<\epsilon<\min(1/5,1-c_1/c_2)$. The two intervals

$$
 [v_{c_i}(P^{1-\epsilon}),v_{c_i}(P)]\qquad(i=1,2)
$$

are disjoint. Thus there is a choice $c=c_i$, allowed to depend on
$P$, for which $\Omega_c$ is constant, say $\Omega$, on
$[P^{1-\epsilon},P]$. On this range we have
$d_I\asymp_c W_c(Y)\Omega$ in each block. Hence

$$
 A_c((0,P])\asymp_c W_c(P)\Omega P/\log P.                       \tag{6}
$$

For the upper bound sum (4) over successive blocks entirely within
the range, using (1) to sum $\sum_{j\ge0}2^{-j/2}$ and
$\log Y\asymp\log P$. The remainder is $O(P^{1-\epsilon})$,
negligible since $W_c(P)\Omega=P^{-o(1)}$. The last block
$(P/2,P]$ gives the lower bound.

By the second assertion, subtraction of initial segments gives
selected discrepancy $o(A_c((0,P]))$ on every subinterval of
$(P/2,P]$. This is uniform even for the varying choice between
the two constants. Divide (4) by $d_I\asymp_c W_c(P)\Omega$ on
each piece of that block. By (6) the ordinary discrepancy is
$o(P/\log P)$ there. Sum the bounded number of pieces. This gives
the desired convergence on $(P/2,P]$ for **all** large $P$.
Summing a fixed number of last dyadic blocks and then letting that
number tend to infinity gives convergence on initial segments.

This proves the equivalence at every finite continuity point,
which determines weak convergence on the compactified half-line.

### Agreement is automatic

Even if the two sparse laws are only known to **exist** on the
compactified half-line, they must agree. Take three fixed exponents
$u=0.85,0.90,0.95$ and a sufficiently small fixed $\eta>0$ so the
intervals $[(1-\eta)u,u]$ are disjoint and lie above $4/5$.
For each $P$ at least one choice $X=P^u$ has **both** factors
$\Omega_{c_i}$ constant on $[X^{1-\eta},X]$. Each can spoil at
most one interval by (2). Apply the proof of (6) to both samples
up to $X$, with the same common modulus as before. It still has
logarithm comparable to $\log X$. In $(X/2,X]$ choose a piece of
length $\gg_{c_1,c_2}X$ on which both tests are fixed, by taking
the common refinement. At a common continuity point of the two
limits, (4) on this piece and subtraction of initial segments
give the same ordinary proportion up to $o(1)$ for both values of
the limiting distribution functions. They therefore agree at all
common continuity points, which suffices.

### A consequence for large deficits on initial segments

For **every** fixed $c>0$ and $\theta>101/160$, the fraction of
$p\le P$ in $\mathcal A_c$ satisfying $\Delta(p)\le p^\theta$
tends to one. More generally, any of the
[short-interval inputs](regular-short.md#1-the-input-and-its-consequences)
with exponent $\beta$ gives this for $\theta>5/8+\beta/8$.
This requires no real-zero gap beyond the estimates in Sections 1–3.
Indeed apply the integer-cell argument there in each block
$(Y,2Y]$ with each fixed branch, then restrict to its piece.
The number of exceptions with $\Delta(p)>Y^\theta$ on that
piece is $o(d_I Y/\log Y)$, since its two branches have total
density $d_I$. Sum using (5). In particular, a small exceptional
set of integers in the short-interval input suffices even though
the selected primes have relative density zero.

## 4. What one additional zero estimate gives

**Extra input (G).** For some $\gamma>0$, every real zero
$\beta\in(0,1)$ for a nonprincipal primitive real Dirichlet character
of sufficiently large conductor $d$ satisfies
$(1-\beta)\log d\ge\gamma$. Only conductors dividing a common
square modulus $R_v$ are needed. The full statement is given in
[Banks, Theorem 1.1](https://arxiv.org/pdf/2610.15483#page=2),
[Kerr, Theorem 1](https://arxiv.org/pdf/2610.21099#page=1)
and [Guo, Theorem 1.1](https://arxiv.org/pdf/2610.30476#page=2).
There is also an [external Lean theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean#L10-L19).
We use (G) as a separate input here. We have not imported that
development or rerun its build.

**Corollary using (G).** For any **one** fixed $c>0$, all three
of the following are equivalent for the same $\nu$.

* Convergence on all primes up to $P$.
* Convergence on $\mathcal A_c$ up to $P$.
* Convergence on $\mathcal A_c$ in $(P,2P]$ for all real $P$.

Indeed $\log d\ll_c\log P$ makes $\Omega_c\gg_c1$ on our entire
range, absorbing the finitely many small conductors separately.
This gives (6) for each $c$ without choosing between two constants.
Section 3 applies to that one sample, since (3) still gives comparable
weights even across a drop. Subtracting initial segments also
gives the block statement, as the block carries a positive fraction
of the total mass by (3), (4), (6).

Conversely write $D(X)=A_{c,t}((0,X])-bA_c((0,X])$ and
$F(X)=W_c(X)X/\log X$. Convergence in the selected blocks gives
$D(2X)-D(X)=o(F(X))$ and (6) gives $D(X)=O(F(X))$.
For $1\le x\le y\le 2$, telescope $D(yP)-D(xP)$ at both ends
through $J$ halvings. For each fixed $J$ the first $J$ differences
are $o(F(P))$ uniformly by (1), and the final discrepancy is
$O_c(2^{-J/2}F(P))$ with constant independent of $J$ once
$P\ge 2^{2J}$ is sufficiently large. Let $P$ and then $J$ tend to
infinity. Dividing by the piece densities in (4) now gives the
ordinary block law as in Section 3.

The [short-interval implications](regular-short.md) for the moving
sample also hold on all real blocks under (G). Indeed on any piece
the exceptional count on that fixed branch on the full block is
$o(d_I P/\log P)$ as an upper bound after summing its two branches.
By (3) all $d_I$ are comparable to $W_c(P)$ under (G), so adding
the bounded number of pieces proves the assertion. This step
does not require any convergence of gap laws.

[MovingTransfer](../../../lean/GrossCrossings/Directional/MovingTransfer.lean)
checks the common cut, the choices among two and three intervals,
the dyadic telescoping and uniform passage to subintervals
under the geometric bounds. The prime counts and (G) are outside
this local formalization.
