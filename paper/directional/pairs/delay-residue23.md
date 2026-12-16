# The exact 121 correction excludes the first two upper curves

The [directional bound](../README.md#the-result) gives
$23B(p)\le8p+121$. What does equality imply for the largest first
excess $U(p)$ among ordered pairs with **unequal** minima?

Write $x=(48p/169)^{1/8}$, $C=\sqrt{64/(13\sqrt3)}$,
$D_0=4/(13\sqrt3)$ and

$$
 J_p=\frac{Cp^{3/4}-D_0\sqrt p-(11/6)x^3-U(p)}{x^2}.
$$

**Unconditional separation.** For all sufficiently large primes
with $23B(p)=8p+121$,

$$
 J_p\ \ge\ \frac{245}{156}+\frac{25}{52x}-O(1/x^2)
 \ >\ \frac{245}{156}.
$$

The [integer version](#a-strict-threshold-and-an-integer-bound)
uses only rounding and a prime test at the nearest integer to $x$,
together with an exact polynomial evaluation.

This is a loss of $4/3$ in the fourth coefficient relative to the
[unrestricted upper curve](unequal-third.md). Merely attaining
$\lfloor(8p+121)/23\rfloor$ leaves the smallest fourth coefficient $37/156$
locally possible. We give exact pointwise bounds and equality tests
below. Whether either new bound for $U(p)$ is attained infinitely often remains open.

## 1. Two notions of equality

Use the [fourth-term polynomials](unequal-fourth.md)

$$
 \begin{aligned}
 q(R)&=(13R^4+2R^2-3)/12,\qquad d(R)=4q(R),\\
 P_{t,D}(R)&=3q(R)^2+(R+t-D)q(R)-((R+t)/2)^2,\\
 12L_{t,D}(R)&=12R^2d(R)-10R^3+(22t-16D+13)R^2\\
 &\qquad -(2+6t)R+4D-10t-7,\\
 156\gamma_{t,D}&=52D-130t-249 .
 \end{aligned}
$$

Take $t=\pm1$ and $D$ a positive multiple of four, excluding $(1,4)$.
For large real $p$ let $R_{t,D}(p)$ be the large positive real root
of $P_{t,D}(R)=p$, and put $H_{t,D}(p)=L_{t,D}(R_{t,D}(p))$.

For all sufficiently large primes the following implications hold.

| Restriction | Upper bound | Equality in that bound precisely when |
|---|---|---|
| $23B(p)=8p+121$ | $U(p)\le H_{1,12}(p)$ | $R_{1,12}(p)$ is prime and $11\bmod92$ |
| $B(p)=\lfloor(8p+121)/23\rfloor$ | $U(p)\le H_{1,8}(p)$ | $R_{1,8}(p)$ is prime and $51\bmod92$ |

At equality the maximizing ordered pair for $U(p)$ is unique up to
type. In the first row, excluding equality gives the further bound
$U(p)\le H_{1,16}(p)$. In particular

$$
 \begin{aligned}
 H_{1,8}(p)-H_{1,12}(p)&=(4/3)x^2+O(x),\\
 H_{1,12}(p)-H_{1,16}(p)&=(4/3)x^2+O(x).
 \end{aligned}
$$

To see the local distinction, the first row requires $p\equiv5\bmod23$.
The second allows 5 and 22. Indeed for nonsquares the correction
$23B(p)-8p$ is a square $h^2$ with $1\le h\le11$, hence the floor
is attained exactly when $h=10$ or 11. Squares cannot attain it for
large $p$. In the following table the entries are **all** unit roots
$r\bmod23$ giving the indicated value of $P_{t,D}(r)$.

| $(t,D)$ | $156\gamma$ | 5 | 22 |
|---|---:|---|---|
| $(1,8)$ | 37 | none | 5 |
| $(-1,4)$ | 89 | none | 1, 2, 14 |
| $(1,12)$ | 245 | 11 | 20 |
| $(-1,8)$ | 297 | none | 5 |
| $(1,16)$ | 453 | 18 | 4, 6 |

Combine these roots with $r\equiv-t\bmod4$. The passage from a
local test to an upper bound is proved next. In particular, the
liminf in the first row equals $245/156$ **if and only if** infinitely
many primes $r\equiv11\bmod92$ give a prime $P_{1,12}(r)$.
For the second row the analogous statement uses $37/156$,
$r\equiv51\bmod92$ and $P_{1,8}(r)$.

## 2. A finite test for any fixed modulus

Fix $M$ divisible by 24 and a nonempty set $\mathcal C$ of units
modulo $M$ congruent to 3 modulo four. More general residue conditions
can be lifted to a common multiple with 24 and intersected with this
restriction. Primes congruent to 1 modulo four have $J_p\to+\infty$
by the [parity bound](slope-fibres.md) and cannot affect a finite
fourth coefficient.

Retain the labels $(t,D)$ above for which some unit $v\bmod48M$
satisfies

$$
 v\equiv-t\bmod4,\qquad
 48P_{t,D}(v)\equiv48c\bmod48M
 \quad\text{for some }c\in\mathcal C. \tag{1}
$$

Here $48P_{t,D}$ has integer coefficients. This test is periodic in
$D$ modulo $M$ since $q(v)$ is integral. Apply the exclusion of
$(1,4)$ separately. For each sign there is at least one allowed
progression of $D$. Take $v\equiv-t\bmod4$, $v\equiv t\bmod9$
and $v\equiv1$ at primes $\ell\ge5$ dividing $M$. Then $q(v)$ is
coprime to $M$ by $12(q(v)-1)=(v^2-1)(13v^2+15)$, and
$P_{t,0}(v)\equiv3\bmod4$. Thus $D q(v)\equiv P_{t,0}(v)-c\bmod M$
has a solution divisible by four. Add multiples of $M$ to avoid
any excluded index.

Order the retained labels by increasing $\gamma$, writing
$\gamma_i,R_i,P_i,H_i,t_i$ for their data, starting at $i=1$.
The [two disjoint progressions](unequal-fourth.md) ensure no ties.

**Theorem.** For fixed $i$, take sufficiently large primes $p$ with
$p\bmod M\in\mathcal C$, excluding those for which any $R_j(p)$ with $j<i$
is a prime congruent to $-t_j\bmod4$. Then

$$
 U(p)\le H_i(p),
 \qquad U(p)=H_i(p)
 \quad\Longleftrightarrow\quad
 R_i(p)\ \text{is prime and}\ R_i(p)\equiv-t_i\bmod4. \tag{2}
$$

The maximizing pair is unique at equality. Off equality,
$H_i(p)-U(p)\ge(\gamma_{i+1}-\gamma_i)x^2-O_i(x)$
with the modulus and residue set fixed.

**Proof.** Each $P_i$ is eventually strictly increasing. For fixed
$t,D$, the algebraic [expansion](delay-cubic-order.md#3-uniform-expansion)
holds for real $R\to\infty$ with $p=P_{t,D}(R)$. In fact

$$
 \frac{13x^6-x^4}{3}
 =\frac{13}3R^6+\frac23 R^4+R^3+(t-D-59/39)R^2+O_D(R).
$$

Subtract $L_{t,D}(R)$ and use $x=R+O(1/R)$ to get

$$
 Cp^{3/4}-D_0\sqrt p-H_i(p)
 = (11/6)x^3+\gamma_i x^2+O_i(x). \tag{3}
$$

If $U(p)\ge H_i(p)$ then $J_p\le\gamma_i+O_i(1/x)$.
Apply [exhaustion at a bounded fourth term](unequal-fourth.md#2-exhaustion-at-bounded-fourth-term)
with bound $(\gamma_i+\gamma_{i+1})/2$. Every such large prime
comes from a label below this bound and a prime index $r$ with
$r\equiv-t\bmod4$. Since $r\to\infty$, it is a unit modulo $48M$
eventually, so (1) holds. The earlier labels have been excluded.
Consequently $r=R_i(p)$, and [the maximizing-pair formula](unequal-fourth.md#1-constructing-the-maximizing-pair)
gives equality and uniqueness. The same formula gives the reverse
implication. Apply (2) at $i+1$ and subtract using (3) to get the gap.

This proof uses no prime-values hypothesis. For each retained label
a subsequential limit $J_p\to\gamma_i$ is equivalent to infinitely
many simultaneous primes $r,P_i(r)$ with the stated restrictions.
Indeed bounded $J_p$ leaves only finitely many labels, and (3)
separates them. This also verifies the two liminf criteria in Section 1.

### A strict threshold and an integer bound

The side of approach matters when the cutoff is exactly $\gamma_i$.
Write $t=t_i$, $D=D_i$ and

$$
 \beta_i=\frac{26t-1}{52},\qquad
 \rho_i=\frac{144t-60D+29}{156}<0 .
$$

The sign of $\rho_i$ follows from $D\ge8$ for $t=1$ and $D\ge4$
for $t=-1$. In the setting of (2), including the earlier exclusions,
put

$$
 A_i(p)=\frac{13x^6-x^4}{3}
 -\frac{11}{6}x^3-\gamma_i x^2-\beta_i x-\rho_i,\qquad
 n=\lfloor x+1/2\rfloor .
$$

For all sufficiently large such primes,

$$
 U(p)\le\lfloor A_i(p)+1/2\rfloor .
$$

The following conditions are equivalent.

1. Equality holds in this integer bound.
2. $n$ is prime, $n\equiv-t_i\bmod4$ and $P_i(n)=p$.
3. $U(p)=H_i(p)$.
4. $J_p\le\gamma_i+\beta_i/x$.

In particular $J_p>\gamma_i$ eventually if $t_i=1$. If $t_i=-1$,
then $J_p\le\gamma_i$ eventually selects exactly the equality cases,
and there $J_p<\gamma_i$.

**Proof.** Write $R=R_i(p)$ and $u=t-D$. Comparing powers in
$169x^8=48P_i(R)$ gives

$$
 x^2=R^2+\frac1{13}+\frac1{13R}
 +\frac{13u-20}{169R^2}-\frac1{169R^3}
 -\left(\frac{u}{169}+\frac{77}{4394}\right)\frac1{R^4}
 +O_i(R^{-5}).
$$

Indeed the fourth power of the displayed polynomial in $R,R^{-1}$
agrees through $R^2$, and division of the $O_i(R)$ remainder by the
sum of the four products of degree three in the two positive quantities
costs a factor $O(R^{-6})$. In $(13x^6-x^4)/3$ the linear and constant
terms in $R$ are $R/39+(26u-313)/1014$. Also
$x^3=R^3+3R/26+3/26+O_i(1/R)$. Subtracting the terms of (3),
the coefficient of $R$ left over is
$1/39+(1+3t)/6-11/52=\beta_i$, and the constant is

$$
 (26u-313)/1014-(4D-10t-7)/12-11/52-\gamma_i/13=\rho_i.
$$

As $R=x+O_i(1/x)$ this gives $H_i=A_i+O_i(1/x)$.
If $R$ is integral then $R=n$ eventually. Conversely $P_i(n)=p$
forces $n=R$ by eventual monotonicity. Thus (2) gives the equivalence
of conditions 2 and 3 above. In the equality case $U(p)$ is integral,
rounding $A_i$ recovers it, and

$$
 J_p=\gamma_i+\frac{\beta_i}x+\frac{\rho_i}{x^2}+O_i(x^{-3}).
$$

This gives condition 4 strictly since $\rho_i<0$. Otherwise
$H_i-U(p)$ grows at least as a positive constant times $x^2$, so
the rounded bound is strict and condition 4 fails. The final
assertions follow from the sign of $\beta_i$ and the same gap.

## 3. What survives without a prime-values conjecture?

For every retained label there are unconditionally
$\gg_{t,D,M} X^{1/8}/(\log X)^2$ **distinct** reduced discriminants
$X<N\le2X$ with $N\bmod M$ in $\mathcal C$, obtained at prime
indices, with $\Omega(N)\le12$. For these
[actual pairs of orders](delay-cubic-attainment.md#2-fixing-the-fourth-coefficient)
we have $J(N,h_X)=\gamma_i+O_i(N^{-1/8})$, where $J(N,h_X)$ uses
the first excess of this pair in place of $U(p)$. At composite $N$
we claim neither maximality nor any value of $B(N)$ or $U(N)$.

Here is the check needed to adapt the [fixed-progression sieve](delay-kao.md#1-the-input-sequence).
Take $r=v+48Mn$ with $v$ as in (1). This replaces the particular
residues modulo 288 used there. We have $288\mid48M$,
$P_i(v)\in\mathbb Z$, $(vP_i(v),48M)=1$ and
$P_i(v+48Mn)-P_i(v)\in M\mathbb Z[n]$ by clearing 48.
At every prime $\ell\nmid48M$, the two values $r=\pm1\bmod\ell$
are available, and their values of $48P_i$ differ by $48(2-t_i)$,
a unit there. Thus the product has no fixed prime divisor.
These are the local conditions used in that proof. The
[irreducible octic](unequal-irreducible.md) remains irreducible
under the affine substitution. The sieve at prime indices in this
fixed progression now applies unchanged. Eventual monotonicity and
the leading coefficient $169/48$ give the dyadic count as there.

Under [Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208), the same
conditions on the linear polynomial and the octic, both with positive
leading coefficients, give infinitely many simultaneous primes.
Thus every retained label occurs in the prime problem under H.
The upper bounds and exclusion tests of Sections 1 and 2 do not
require this conditional assertion.

## 4. All classes modulo 23

Take all units $p\equiv3\bmod4$ with prescribed $p\equiv c\bmod23$.
The first retained labels are as follows.

| $156\gamma_1$ | $(t,D)$ | $c$ |
|---:|---|---|
| 37 | $(1,8)$ | 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 22 |
| 89 | $(-1,4)$ | 9, 20 |
| 245 | $(1,12)$ | 5, 11, 14, 17, 21 |

All labels can be tested by taking $r$ through the 22 units modulo
23. Indeed $13y^2+2y-3$ has discriminant $160\equiv-1\bmod23$,
so $q(r)$ is always a unit. For each $r,t,c$ exactly one $D\bmod23$
works. The condition repeats under $D\mapsto D+92$.
Among the 46 classes of labels in a period (23 per sign, starting
at 8 and 4 respectively), 31 are compatible with 5, 30 with 22
and 40 with at least one of the two. These are counts of labels,
not prime densities.

For the lifting to $M=552=24\cdot23$, the only extra restriction on
a prescribed unit $\alpha\bmod24$ is $\alpha\equiv3-D\bmod8$.
In fact $q(r)\equiv1\bmod8$ for $(r,6)=1$ by the identity in
Section 2. Since $4\mid m=r+t$ we have $m-(m/2)^2\equiv0\bmod8$.
At three choose $r$ a unit with $m-D\ne0\bmod3$. The three lifts of
$r$ modulo nine give all residues of $q(r)$ modulo three, since
the derivative of $13r^4+2r^2-3$ is nonzero modulo three there.
Thus $P_{t,D}(r)\equiv(m-D)q(r)-(m/2)^2\bmod3$ can realize
either unit. The choices at two, three and 23 combine by CRT.
For example at $c=17$ the first label has $156\gamma_1=245$
if $\alpha=7,23$, but $156\gamma_1=1129$ if $\alpha=11,19$.

## 5. Certificates and examples

[Lean](../../../lean/GrossCrossings/Directional/DelayResidue23.lean)
proves the exclusions at 5, the first compatible roots at 5 and 22,
and the $245/156$ bound for an allowed label at exact equality
from the two cleared integer polynomial identities. It does not prove
the analytic expansion or exhaust all maximizing pairs.

Run [the integer checker](check_delay_residue23.py) from this directory.

~~~sh
python -B -O check_delay_residue23.py
~~~

It compares direct enumeration modulo $48\cdot552$ over one period
of $D$ with the local tests for all 88 pairs $(c,\alpha)$, and
verifies the two additional coefficients by rational power series
on these representatives. Periodicity applies to the residue tests
alone. The symbolic expansion above covers every fixed label.
The same script checks the prime examples below. Entries for $J(p,L)$ give lower
endpoints, with interval width $10^{-12}$.

| $r$ | $(t,D)$ | $p=P_{t,D}(r)$ | $23B(p)-8p$ | $J(p,L)$ |
|---:|---|---:|---:|---:|
| 79867 | $(1,12)$ | 5828870944959888420664838458685014824991 | 121 | 1.570518839586 |
| 3547 | $(1,8)$ | 88213486177275399626326418147 | 100 | 0.237314873293 |

Each $p$ has a Pocklington certificate. In each step the certified
distinct prime divisors of $p-1$ have product exceeding $\sqrt p$.
The power and gcd tests force this product to divide the order of
two modulo every prime factor of $p$, proving primality. The checker
also tests the geometry of [the constructed pair](delay-cubic-order.md)
and bounds the real eighth root by rational endpoints. The correction
for $B(p)$ uses the directional theorem. We know $U(p)\ge L$ at these
two inputs. We do **not** claim $U(p)=L$ there, since (2) has no
explicit starting point.
