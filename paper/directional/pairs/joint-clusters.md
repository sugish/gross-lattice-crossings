# A two-dimensional cluster set at the lower endpoint

The [slope spectrum](../spectrum/) has just one accumulation point,
$1/6$. Magnify the distance to that endpoint and keep a second
statistic from the same prime. Write

$$
 A_p=(B(p)/p-1/6)\log p,\quad
 V_p=\frac{26}{7}\frac{Cp^{3/4}-U(p)}
 {2M\lambda p^{5/8}\log(\lambda p^{1/8})},
 \qquad M=\frac4{\sqrt3},\quad C=\sqrt{16M/13},\quad\lambda=\sqrt{C/M}.
$$

Here $B$ is the largest first primitive excess for ordered pairs of
distinct types, and $U$ restricts to pairs with different minima.
These two maxima need not come from the same pair.

**Cluster set.** The finite cluster points fill $[0,\infty)^2$.
The [proof using a periodic covering](elementary-clusters.md)
gives $P^{1-o(1)}$ primes in every fixed open rectangle in the quadrant
in every sufficiently large block $(P,2P]$. It needs no lower-density
theorem on large gaps. There is also a
[quantitative growth statement](long-gap-growth.md).

**Relative frequency with the large-gap input below.** For every $0\le a<b<\infty$ and
$0\le u<v<\infty$,

$$
 \liminf_{P\to\infty}
 \frac{\#\{p\le P:a\le A_p<b,\ u<V_p\le v\}}
      {\#\{p\le P:A_p<b\}}>0.                                    \tag{1}
$$

This statement concerns support. It does not assert a limiting
joint probability distribution or exponential prime gaps.

**External dependency.** For (1) over the full vertical range we use that
for each fixed $t>0$ a positive lower proportion of consecutive
prime gaps exceed $t$ times the logarithm of the left prime.
See [OpenAI, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026)
and the [external Lean statement and proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/PrimeGaps/Main.lean#L157-L160).
We have not imported or rebuilt that external proof.
Sections 1 and 2 need no such input. They transfer any known
positive lower proportion and prove (1) for all sufficiently small
$v$ by the elementary upper-bound sieve. No step requires (G) of
the [moving-law note](moving-law.md).

## 1. Two nested samples have different sizes

Write $\mathcal A_c(P)=\{p\le P:A_p<c\}$.
For $0<a<b$ there is some $\kappa>0$ such that for large $P$,

$$
 |\mathcal A_a(P)|\le
 \exp(-\kappa\log P/\log\log P)\,|\mathcal A_b(P)|.                 \tag{2}
$$

Use the [common modulus and weights](moving-law.md#1-a-single-possible-decrease-in-the-real-zero-factor)
for $a,b$. Write $m_c(y)=W_c(y)\Omega_c(y)$ with $P$ fixed.
This is a nonincreasing function of $y$, bounded by one.
Use successive dyadic blocks $(Y,2Y]$ starting with $Y=P/2$
and stopping at the last $Y=Y_0\ge P^{4/5}$.

We record the comparison needed for both claims. For either
$c=a,b$ and $E$ equal to the full half-line or to $(u,v]$,
write $S_c(E)$ for the number of $p\in\mathcal A_c(P)$ with
$V_p\in E$. There are constants $0<k_c<K_c$ such that

$$
 \begin{aligned}
 k_c T_c(E)-o(|\mathcal A_c(P)|)&\le S_c(E)
       \le K_c T_c(E)+o(|\mathcal A_c(P)|),\\
 T_c(E)&=\sum_{Y_0<p\le P}m_c(p)\mathbf1_{V_p\in E}.              \tag{3}
 \end{aligned}
$$

Indeed intersect each block with the fixed-test pieces. On each
piece the selected count is its branch density times the ordinary
count, up to the absolute errors of
[the local comparison (4)](moving-law.md#2-local-comparison-with-the-same-residue-test).
For an interval of values subtract the two threshold counts.
Its branch density is comparable to $m_c(p)$ throughout the piece.
The errors sum to $o(|\mathcal A_c(P)|)$ by
[the previous-block bound (5)](moving-law.md#3-the-two-transfers).
Cutoff bands have $O_c((\log P)^5)$ integers in total, and the
discarded initial segment costs $O(P^{4/5})$, both negligible.

For $y>Y_0$ up to $P$ we have $\Omega_a(y)\le\Omega_b(y)$.
Indeed the common square modulus at the larger test parameter
$v_a(y)$ is divisible by that at $v_b(y)$. Also, uniformly there,

$$
 \log\frac{W_b(y)}{W_a(y)}
 =\left(\frac{17\log2}{24}(1/a-1/b)+o(1)\right)
                         \frac{\log y}{\log\log y}
$$

by the [fixed-progression prime counts](../spectrum/all-primes.md#1-which-zeros-can-decrease-the-count).
Use (3) for the whole half-line, absorbing its errors into the
left sides, to obtain (2). For $a=0$ the smaller sample is bounded
by the [eventual lower bound](../limits/).

## 2. Transfer of positive lower proportions

Suppose that for a fixed $E=(u,v]$ there is $\delta>0$ such that
at least $\delta\pi(X)$ primes up to $X$ satisfy $V_p\in E$ for
all sufficiently large $X$. Then the same holds with a possibly
smaller positive constant on $\mathcal A_b(P)$. Indeed by finite
summation by parts,

$$
 T_b(E)\ge\delta T_b([0,\infty))-O(Y_0).
$$

To see this directly, extend $m_b$ constantly to the left of $Y_0$.
On the ordered primes up to $P$ this weight is a nonnegative
combination of initial-segment indicators with total coefficient
at most one. Each segment contributes nonnegative discrepancy
apart from a bounded initial error. Undoing the extension costs at
most $O(Y_0)$. Formula (3) now proves the claim. Subtracting at
most $|\mathcal A_a(P)|$ and using (2) or the boundedness at $a=0$ proves (1) for this $E$.

Without the large-gap input, the [prime-pair sieve](gap-frequency.md)
already gives an absolute $v_0>0$ that works for all
$0\le u<v\le v_0$. In fact every subsequential limit of the ordinary
law on $[0,\infty]$ has $F'(0+)=1$ and a common Lipschitz bound on
the derivative. Thus $F(v)-F(u)\ge(v-u)/2$ for $v_0$ sufficiently
small, and the endpoints are continuity points.

## 3. The full quadrant

With the stated large-gap input, the
[positive lower proportion in each interval](gap-frequency.md#3-strict-inequalities)
holds for every finite $0\le u<v$. Only the lower bound there
is used. This proves (1). Shrinking these rectangles to any
prescribed point, including either axis, and choosing successively
larger primes proves inclusion of the quadrant. Eventual
nonnegativity of both coordinates gives the reverse inclusion.

In particular for every fixed $b>0$ the samples $\mathcal A_b(P)$
concentrate at $A_p=b$ from below by (2), while every nonempty
open interval of positive $V_p$ retains a positive lower share
with the stated input. These are relative counts on a shrinking
part of the original slope spectrum.


## 4. A strict upper bound without the large-gap input

For $H=(u,v]$, write $\ell=v-u$. The upper limit of the ratio
in (1) is strictly less than $\ell$. This uses the small-gap theorem
of [Goldston, Pintz and Yıldırım, Theorem 1](https://arxiv.org/pdf/1103.5886#page=1).

Here is why comparability of the weights suffices even for a strict
bound. Put $L_H(J)=\ell\pi(J)-\pi_H(J)$ for the ordinary discrepancy
on an interval of primes, where $\pi_H$ imposes $V_p\in H$.
By [the ordinary strict upper bound](gap-frequency.md#3-strict-inequalities)
there is some $\epsilon>0$ such that $L_H((0,X])\ge\epsilon\pi(X)$
eventually. Also uniformly on subintervals $J\subseteq(Y,2Y]$,

$$
 L_H(J)\ge-o(Y/\log Y).
$$

Indeed subtract [the two prefix formulas (2)](gap-inversion.md#1-why-the-weight-from-the-prime-index-can-be-removed)
at the ends of $J$ and at thresholds $v,u$. Writing
$Y_q=(q^+-q)/\log q$ for the normalized next gap, this gives

$$
 \pi_H(J)=\frac8{\lambda^8\log Y}
 \sum_{(q/\lambda)^8\in J} q^7\log q\,
 [\min(Y_q,v)-\min(Y_q,u)]+o(Y/\log Y).
$$

The two endpoint errors are uniform since both endpoints are in
$[Y,2Y]$. The same formula with the bracket replaced by one counts
$\pi(J)$ to the same precision, by partial summation and the prime
number theorem. The bracket lies in $[0,\ell]$.

On each piece $I$ keep $m_b$ constant, subdividing at all cutoff
changes as in Section 1. Since $d_I\ge k_b m_b$ there,

$$
 d_I L_H(I)\ge k_b m_b L_H(I)-o(d_I Y/\log Y).
$$

Apply the same weighted prefix argument to the ordinary signed
sequence $\ell-\mathbf1_H(V_p)$, whose prefix average is eventually
at least $\epsilon$. Summing the last inequality and using (3)'s
local error estimates gives
$\ell|\mathcal A_b(P)|-S_b(H)\ge k_b\epsilon T_b([0,\infty))-o(|\mathcal A_b(P)|)$.
This proves the strict upper bound since (3) compares the total
masses. Imposing $A_p\ge a$ can only decrease the numerator.

[WeightedPrefix](../../../lean/GrossCrossings/Directional/WeightedPrefix.lean)
verifies the summation-by-parts identity and transfer of lower bounds
for signed prefix sums and events, including a bounded initial loss.
The prime distribution, gap theorems and lattice comparisons remain
external inputs or paper arguments.
