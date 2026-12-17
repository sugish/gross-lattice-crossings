# A positive second-moment test that excludes the prime column

Take the [original rounded rows](strip-balanced-model.md), with
$K\gg R/(\log P)^{A_0}$ rows, and put
$$
 X=2P,\qquad D=X^{.376},\qquad Y=X/D=X^{.624},\qquad
 L=\log P,\qquad H_Y=\sum_{\substack{v\le Y\\v\ {\rm odd}}}1/v .
$$
For all positive $u,v$ put
$A_r(u,v)=A_{r,uv}\mathbf1_{(uv,q(r))=1}$ with the unnormalized
[row weights](strip-balanced-i.md). This extends
[the unshifted matrices](high-delay-rectangles.md) beyond their
balanced blocks. For odd $v\le Y$ put
$$
 d_v=\frac1{\mathcal M}\sum_r\sum_{p\ {\rm prime}}
                  (\log p) A_r(p,v).
$$
In particular $d_1$ is the logarithmically weighted prime mass
divided by the input mass. No congruence multiplier is used.

**Proposition.** For every fixed $A>0$,
$$
       \sum_{\substack{v\le Y\\v\ {\rm odd}}}d_v
                    =2H_Y+O_A(L^{-A}).                           \tag{1}
$$
For primes in the original rows it would suffice to prove, for
some fixed $\eta>0$ on an unbounded sequence of blocks,
$$
        \sum_{\substack{3\le v\le Y\\v\ {\rm odd}}} v d_v^2
                  \le 4H_Y+4-\eta .                              \tag{2}
$$
This is an **open upper bound**. The sum uses pairs of entries
with a shared cofactor, both in the same and in different rows.
Each tested integer $pv$ is composite. In particular (2) contains
neither the prime column nor any mixed comparison term.

Indeed the exact expansion over odd $3\le v\le Y$ gives
$$
 \sum_v v d_v^2=4H_Y+4-4d_1+
    \sum_v v(d_v-2/v)^2+
    4\left(\sum_{\substack{v\le Y\\v\ {\rm odd}}}d_v-2H_Y\right).  \tag{3}
$$
Thus (2) implies $d_1\ge\eta/4-o(1)$, sufficient for
$\gg\mathcal M/L$ prime inputs and the
[transfer to lattice witnesses](strip-balanced.md#3-transfer-to-primes-and-to-lattices).
This is a direct alternative sufficient condition. It does not
assert the lower bound on the signed high-conductor sum.

## 1. The first moment and the moving endpoint

First replace the primes by von Mangoldt weights $\Lambda(u)$.
The sum over all $v$ at any input $n$ is $\log n$ by the divisor
identity. The omitted range $v>Y$ automatically has $u\le D$.
By [maximal Type I](strip-typei-nonzero.md) the omitted mass in
a row can be computed with $B_{r,n}$ in place of $A_{r,n}$,
with power-saving error relative to $M_r$. Indeed the weight
$\Lambda(u)$ costs at most $\log X$. Imposing the unit condition
on the actual entries costs a further power saving by
[the nonunit estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors),
since the sum of all divisor weights is $\log n$.

For odd $u\le D$, the condition $uv\equiv3\bmod4$ selects a
single class of $v$ modulo four. Smooth summation in this class,
also with the sharp endpoint $v>Y$, gives
$$
 \sum_{v>Y}B_{r,uv}
   =\frac{M_r}{u}\int W(t)\mathbf1_{u<(Z_r+Y_rt)/Y}\,dt
       + O(M_r/Y_r).
$$
Even $u$ contribute zero. The total error $O(M_r D L/Y_r)$
saves a power. Uniformly for $n=Z_r+Y_rt$ on this support, the
ordinary prime number theorem with its classical error gives
$$
 \sum_{\substack{u<n/Y\\u\ {\rm odd}}}\frac{\Lambda(u)}u
 =\log D+\log(n/X)-\gamma-\log 2+O_A(L^{-A}).
$$
Here $\gamma$ is Euler's constant. The unrestricted constant is
$-\gamma$ by partial summation and the constant term of
$-\zeta'/\zeta$ at $1$, and removing powers of two subtracts
$\log 2$. The strict endpoint costs $O(L/D)$.
In particular one must retain $\log(n/X)$.

The full mass in that row is $M_r(\log Z_r+O(P^{-\delta}))$
for some $\delta>0$, since $Y_r/Z_r\ll P^{-.250125}$ and
nonunits have negligible mass. The integral of the moving
endpoint correction is $\log(Z_r/X)+O(P^{-.250125})$.
Subtracting and normalizing now gives
$\log Y+\gamma+\log2+O_A(L^{-A})=2H_Y+O_A(L^{-A})$.

## 2. Dropping higher powers before taking the square

It remains to bound the first moment for $u=p^k$, $k\ge2$,
with $p^k>P/Y=D/2$. We need no estimate for a square involving
these powers. Logarithmic factors are harmless in the following
power savings.

* For $p\le P^{.32}$, discard $p\mid q$ by the unit condition.
  In each row the [individual modulus bound](high-count.md#1-a-square-root-error-at-each-modulus)
  gives total mass at most
  $$
     \ll M_r P^{.32-.376+o(1)}
           +P^{.32+.1249375+o(1)}=o(M_r L^{-A}),
  $$
  since $M_r\asymp P^{.499625}$ and there are $O(L)$ exponents
  per prime.
* For $P^{.32}<p\le P^{.4}$ count multiples of $p^2$ in the row
  interval of length $O(Y_r)$. Distinct inputs give distinct
  integers and have bounded weight. This costs
  $O((Y_r P^{-.32}+P^{.4})L^2)$ per row.
* For $p>P^{.4}$ count across all rows, which have disjoint
  support. There are $O(P^{.6})$ multiples up to $X$ in total
  by summing $X/p^2$, whereas
  $\mathcal M\ge P^{.624625-o(1)}$.

This proves (1) for the prime-only columns used in (2).

## 3. Removing the equal-prime diagonal

Put $d_{v,p}=(\log p)\mathcal M^{-1}\sum_r A_r(p,v)$.
The disjoint windows and injectivity within each window give
$d_{v,p}\ll L/\mathcal M$. The diagonal in (2) therefore satisfies
$$
 \sum_{\substack{3\le v\le Y\\v\ {\rm odd}}}v\sum_p d_{v,p}^2
 \ll \frac{YL^2}{\mathcal M}\le P^{-.000625+o(1)}
$$
by (1). Thus in the proposed test one can count only **distinct**
ordered primes and absorb this error into the fixed margin.
This also works with an additional nonnegative weight bounded by
$P^{o(1)}$ and upper endpoint $X^{.624+\delta}$ for fixed
$0\le\delta<.000625$: the total of all $d_{v,p}$ over any range
is $O(L)$ by the logarithmic divisor identity. This observation
alone does not discard distinct primes from the same row.

[CrossCMPrime.lean](../../../lean/GrossCrossings/Directional/CrossCMPrime.lean)
checks the finite identity (3) and the implication given the first
and second moment hypotheses. The first moment estimate is on paper.
