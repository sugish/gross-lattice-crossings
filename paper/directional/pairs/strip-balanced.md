# What would suffice at the square-root scale?

Write $\Delta(p)=Cp^{3/4}-U(p)$, with $C=\sqrt{64/(13\sqrt3)}$
and $U(p)$ the maximum first strict primitive excess over ordered
pairs with unequal minima. The [geometric bound](unequal-sharp.md)
gives $\liminf_{p\ {\rm prime}}\Delta(p)/\sqrt p\ge D_0=4/(13\sqrt3)$.
The [unconditional prime count](strip-beyond-primes.md) reaches
exponent $0.5749875$. This note concerns the gap to $1/2$.

We isolate two estimates for integers given by an explicit formula.
One is a **one-sided bound on a single Möbius sum**. In particular
it only sees the deviation of a rounding test from its mean.
The other concerns products with smaller factor between $P^{0.38}$
and $\sqrt{2P}$. We prove the reduction, including the other
analytic inputs. Both estimates remain hypotheses here.

## 1. The two missing estimates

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
In particular the two tests on an unbounded sequence of common
blocks would give equality in the liminf. These conditions are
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
$O(R^{-\eta})$, all valid with the common scale $R$.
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
In (B) a starting exponent below $1-\sigma=0.375375$ is impossible
for this model. This extends the [dense comparison obstruction](unequal-prime-routes.md#a-support-obstruction-to-a-dense-type-ii-comparison)
to the actual moving windows.

Indeed choose $0.37<z<0.375375$ above the proposed starting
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

## 5. What is optimal, and what is open?

The transfer also leads to exact [lower](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
and [upper](strip-balanced-upper.md) constants in a region of
the Ford–Maynard problem. Those constants apply to their full
class of sequences. The lower constant jumps from zero at the
point where the Type I range reaches the start of Type II.
This helps explain why the gap between $0.3745$ and $0.375375$
matters. The proof here uses the single signed test (R) in place of
a full Type I bound in the gap.

Even (1) does not assert that the
[exact upper curve](unequal-third.md) is attained infinitely often.
That question still requires simultaneous primality of an index and
a particular degree-eight polynomial value. For the numerical tests
and the scope of formal verification see [the guide](CHECKS.md#the-square-root-scale).
