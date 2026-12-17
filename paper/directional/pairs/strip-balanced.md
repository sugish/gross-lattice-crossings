# What would suffice at the square-root scale?

Write $\Delta(p)=Cp^{3/4}-U(p)$, with $C=\sqrt{64/(13\sqrt3)}$
and $U(p)$ the maximum first strict primitive excess over ordered
pairs with unequal minima. The [geometric bound](unequal-sharp.md)
gives $\liminf_{p\ {\rm prime}}\Delta(p)/\sqrt p\ge D_0=4/(13\sqrt3)$.
The [unconditional prime count](strip-beyond-primes.md) reaches
exponent $0.5749875$. This note concerns the gap to $1/2$.

**Status.** For $\theta=0.376$ the rounding estimate (R) below
is proved. The [maximal divisor estimate](strip-typei-nonzero.md)
includes every rounding mode and all positive moduli through
$(2P)^{0.376}$. It leaves the balanced product estimate (B)
as a sufficient hypothesis. A [single signed sum](strip-least.md)
also suffices, with a [finite list of fixed logarithmic boxes](strip-least-boxes.md)
if the cutoff is lowered to $0.3759$. Neither the required lower bound on
the signed sum nor (B) has been proved.
The [character calculation](strip-balanced-characters.md#5-a-test-using-only-congruences)
and [an average over positions](strip-character-shift.md)
remove all terms with $\operatorname{cond}(\chi^2)\le P^{0.3745}$
from the one-sided test at a power-saving cost. The estimate for
the remaining large conductors is open.
The endpoint $0.376$ is above the necessary starting exponent
$0.375375$ in Section 4.

### The remaining one-sided question

In the notation of the [explicit congruence formula](strip-balanced-characters.md#5-a-test-using-only-congruences),
is there an unbounded sequence of real $P$ on which
$$
 F_{\rm high}\ \ge\ -0.925 B_P,\qquad
 B_P=\sum_{p\ {\rm prime}} b_p\sim 2P/\log P\ ?
$$
A positive answer would suffice. The [current reduction and lower bound](high-conductors.md)
describe the part that still needs cancellation. Here are three steps to check the target.

1. [Which factors enter?](strip-least.md#2-an-exact-identity-on-integers)
   The least prime pairs terms of a Möbius sum, including ties.
   The only upper tail consists of three primes.
2. [What needs estimating?](strip-least-boxes.md)
   Fix the tolerance at $1/20000$. The resulting log intervals
   and signs are fixed while $P$ grows. The conductor projection
   above preserves the required estimate to within $o(B_P)$.
3. [Why does the constant suffice?](strip-least.md#4-two-ways-to-isolate-the-remaining-estimate)
   The resulting prime weight is at least $0.00052B_P$ on
   sufficiently large successful blocks. [Section 3](#3-transfer-to-primes-and-to-lattices)
   converts any fixed positive proportion to lattice witnesses.

The [support obstruction](strip-support.md#4-what-survives-in-the-large-conductors)
concerns coefficients chosen after seeing the entries. The
[redistribution example](strip-least-switch.md) concerns other
sequences satisfying many of the same estimates. Neither decides
the displayed question for these rows. Even a positive answer
would leave [exact attainment of the upper curve](unequal-third.md)
as a separate problem.

## 1. The two tests

Put $R=P^{1/8}$, $x=2P$, $H=R^{2-\eta}$, $\eta=1/1000$.
Use the [prime rows](strip-balanced-supply.md) and fix the
[weights and comparison sequence](strip-balanced-model.md#1-rows-and-weights).
In particular
$$
 q=(13r^4+2r^2-3)/12,\qquad N=3q^2+4q(j-l)-4j^2,
 \qquad 4H<j<5H,\quad H<l<2H.
$$
Here $r$ is prime, $3q^2\in[1.2P,1.8P]$, and $q$ has no prime
factor at most $R^\kappa$ for a sufficiently small fixed $\kappa>0$.
Take all such rows with $r\equiv1\bmod36$.
Let $V=W_1(j/H)W_2(l/H)$, and let $C_r(j)$ be the indicator
of $\|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le R^{-\eta}$.
Let $c_r$ be its exact mean over a period, and
$\mathcal M=\sum_{r,j,l} VC_r(j)$.
The sequence $a_n$ counts $N=n$ with weight $PVC_r(j)/\mathcal M$.
The sequence $b_n$ matches its position on the real line and
its class $3\bmod 4$. Put $w_n=a_n-b_n$.
The [modulo nine calculation](strip-balanced-model.md#2-two-local-obstructions)
explains why the choice of rows matters.

Fix rational $0.3754\le\theta\le0.38$ and $D=x^{0.3745}$.
Here are the two tests on a block $(P,2P]$.

* **Rounding.** With $\mu$ the Möbius function, ask for
$$
 \mathcal E_\theta=
 \sum_{r,j,l}V(C_r(j)-c_r)
       \sum_{\substack{d\mid N\\D<d\le N^\theta}}\mu(d)
 \ \ge -1.8\,\mathcal M/\log P.                                      \tag{R}
$$
* **Balanced products.** For sufficiently large fixed $A$ depending
  only on $\theta$, ask for
$$
 \left|\sum_{P^\theta<u\le\sqrt x}\sum_v \xi_u\kappa_v w_{uv}\right|
   \le P(\log P)^{-A-1}                                               \tag{B}
$$
for all complex coefficients $|\xi_u|\le\tau(u)^A$,
$|\kappa_v|\le\tau(v)^A$. Here $\tau$ counts divisors.

**Conditional implication.** In every sufficiently large block
where (R) and (B) hold there are
$\gg R^{5-3\eta}/(\log R)^6$ distinct primes $p\equiv3\bmod4$
for which
$$
          \Delta(p)=D_0\sqrt p+O(\sqrt p\,R^{-\eta}).                 \tag{1}
$$
In particular (B) alone at $\theta=0.376$ on an unbounded
sequence of blocks would give equality in the liminf. These conditions are
sufficient. The [exact arithmetic criterion](unequal-secondary-sieve.md#1-a-criterion-using-two-varying-parameters)
does not require so many witnesses.

## 2. Why the rounding test is enough for the Möbius sum

Write $H_\theta(n)=\sum_{d\mid n,\ d\le n^\theta}\mu(d)$.
For some $\delta>0$ we have unconditionally
$$
 \sum_n w_n H_\theta(n)=\frac P{\mathcal M}\mathcal E_\theta
                           +O(P R^{-\delta}).                        \tag{2}
$$
Indeed the portion with $d\le D$ has this error bound by the
[single-row estimate](strip-balanced-i.md). For fixed $d$ the
remaining condition $d\le(dm)^\theta$ is an interval in $m$.
The absolute errors can therefore be summed over $d$, then
over rows with the common normalization $P/\mathcal M$.

Above $D$, decompose $C_r(j)=c_r+(C_r(j)-c_r)$. For the constant
term use [the estimate without rounding](strip-typei-zero.md)
through $x^{0.38}$ with the same interval convention. Multiply
both sides of the comparison in row $r$ by $c_r$.
Its comparison mass differs from $M_r=\sum_{j,l}VC_r(j)$ by
$O(rH)$, by complete periods and partial summation. Replacing
one by the other costs at most $O(rH R^{o(1)})$ before normalization
since the positive comparison window of unit mass has bounded
total sum and $|H_\theta(n)|\le\tau(n)$. This error saves a power
relative to $M_r\asymp R^{4-3\eta}$. The nonconstant part gives
exactly the displayed sum (R). This proves (2).

**The full rounding estimate through 0.376.** Fix
$0.3754\le\theta\le0.376$. By the [nonconstant-mode calculation](strip-harmonic.md)
and [its application](strip-typei-nonzero.md), the first argument of
this section works all the way through $x^\theta$.
For some $\delta'>0$, uniformly in the chosen rows,
$$
 \sum_n w_n H_\theta(n)\ll PR^{-\delta'},\qquad
 \mathcal E_\theta\ll\mathcal M R^{-\min(\delta,\delta')}.
$$
The second estimate follows by (2). This proves (R) with a power
saving. The extension to $0.38$ in the constant mode does not by
itself give (R) at $0.38$.

## 3. Transfer to primes and to lattices

The [comparison calculation](strip-balanced-model.md#3-prime-product-regularity)
gives $B_P=\sum_p b_p\sim2P/\log P$ and the required upper
bound for the ordered triple integral. For $\theta<0.38$ use
the smaller triple region inside the same convex region for
$0.38$. Its coordinates are still above $0.24$ and below $0.38$.
By (2), (R) gives $\sum_n w_nH_\theta(n)\ge-(0.9+o(1))B_P$.
Condition (B) implies the bilinear hypothesis of the
[direct transfer](strip-balanced-transfer.md#1-inputs-and-conclusion).
The bound on twice the triple integral is
$(3\theta-1)^2/(6(1-2\theta)\theta^2)$, increasing in $\theta$.
It is at most $1225/12996$ here. Hence the transfer gives
$\sum_p a_p\ge0.005 B_P$ for large $P$.
For $\theta\le0.376$ in our range, the full rounding estimate
improves $0.005$ to $0.905$ under (B).
Only the ordered triples and the prime mass are needed from
the comparison calculation.

Removing $P/\mathcal M$ leaves $\gg\mathcal M/\log P$
in prime weight. Rows are disjoint and each input in a row gives
a different integer. The input weights are bounded. By the
row supply and the estimate on $M_r$ this gives the claimed
number of primes before geometric exclusions.

Apply [the first quadratic box](strip-quadratic.md#1-the-two-boxes)
with $m=4j$, $D_{\rm geom}=4l$ and $d=4q$. The proof there uses
$r=o(H)$, $H=o(r^2)$, $H/r^2\ll R^{-\eta}$ and a rounding error
at most $R^{-\eta}+O(1/r)$, all valid with the common scale $R$.
In particular $Z_r\le1.8P$ gives $(r/R)^8\le1.8\cdot48/169+o(1)<1$.
Thus with $k=r^2$ the rounding error times $k/H$ is at most
$1+o(1)$. The lower bound $(64/3-8/3-13/3-o(1))kH>0$
for the exterior norm minus $ke$ is preserved, with $e=d-D_{\rm geom}$.
Discard at most $O(Hr)$ inputs per row, which is
$o(M_r/\log P)$. The remaining prime discriminants give actual
maximal orders and the first excess satisfies
$Cp^{3/4}-h_X=D_0\sqrt p+O(\sqrt p\,R^{-\eta})$.
Since $U(p)\ge h_X$, this gives the upper estimate in (1).
For the other side use [the upper curve, (1) and (3)](unequal-third.md).
This proves the implication.

## 4. A necessary restriction on the balanced range

The support size of $a_n$ is at most
$R^{5-3\eta+o(1)}=P^{\sigma+o(1)}$, $\sigma=0.624625$.
In (B) a starting exponent at or below $1-\sigma=0.375375$ is impossible
for this model. This extends the [dense comparison obstruction](unequal-prime-routes.md#a-support-obstruction-to-a-dense-type-ii-comparison)
to the actual moving windows.

The [column and sign argument](strip-support.md) includes equality
and gives a quantitative lower bound for the discrepancy. Here is a
shorter proof for a strict inequality. Choose $0.37<z<0.375375$ above the proposed starting
exponent and take $u$ odd in $[P^z,2P^z]$. The total mass
$\sum_{u,v} b_{uv}$ on these rows is $\gg P$, since for each $u$
there is one allowed class of $v$ modulo four and $Y_r/u$
grows by a power. Delete all $v$ dividing any integer in
the support of $a$. This deletes at most $P^{\sigma+o(1)}$
indices. For fixed relevant $v\asymp P^{1-z}$ the total
comparison weight over $u$ is $O(P/v)$ by the same window
bound, since $Y_r/v$ also grows by a power. Thus the lost
mass is $O(P^{\sigma+z+o(1)})=o(P)$. The surviving indicator
coefficients annihilate $a$ but retain $\gg P$ of $b$, a
contradiction. This argument only excludes the indicated
uniformity in arbitrary coefficients.

Even above the support threshold, Type I alone has a separate
limitation. The [prime-mass construction](strip-least-switch.md)
preserves the comparison on every nontrivial tested divisor and on
triples, yet has no primes. It can place every changed composite
in one prescribed semiprime band. This is a statement about
restricted tests. The original $U(p)$ remains outside this construction.

## 5. What is optimal, and what is open?

The transfer also leads to exact [lower](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
and [upper](strip-balanced-upper.md) constants in a region of
the Ford–Maynard problem. Those constants apply to their full
class of sequences. The lower constant jumps from zero at the
point where the Type I range reaches the start of Type II.
This helps explain why the gap between $0.3745$ and $0.375375$
matters. The full Type I bound through $0.376$ now crosses the gap.
The tests meet on a nonempty interval, although proving (B) there
remains a separate problem.

Even (1) does not assert that the
[exact upper curve](unequal-third.md) is attained infinitely often.
That question still requires simultaneous primality of an index and
a particular degree-eight polynomial value. For the numerical tests
and the scope of formal verification see [the guide](CHECKS.md#the-square-root-scale).
