# Deterministic torsion points from the first Gross minimum

The [shape transfer](three-transfer.md) draws fresh torsion points
after sampling a lattice. Here a single integer of the sampled lattice
selects the entire tuple of residue vectors. We give a local rule:
it requires no ordering of the population and no auxiliary random draw.
The comparison uses a smaller range of $m$ than independent sampling.
It concerns this particular encoding, with no assertion that points
provided by an embedding have the same law.

## 1. Statement and arithmetic rule

[The finite code in Lean](../../../lean/GrossCrossings/Directional/ThreeMenus.lean)
checks the bijection and exact averages on a complete integer period.
The distribution of actual minimum norms needs the comparison below.

Use either distribution $\nu_p$ of geometric classes in
[Section 1 of the shape transfer](three-transfer.md#1-arithmetic-measure-and-input),
with the same external effective equidistribution input (1) and
constants $d,\kappa$. The lattice $L=(2p)^{-1/3}\Lambda_E$ has
covolume one. Write $s=\lambda_1(L)$ and
$d_1=(2p)^{2/3}s^2$, the least positive reduced norm on $\Lambda_E$.
For the first $m$ odd primes $q_i$ put
$$
 P=\prod_i q_i,\qquad N=\prod_i(q_i^3-1),\qquad M=2^{m-1},
 \qquad (4\pi/3)u^3=x/M.
$$
Fix a bijection of $0,\ldots,N-1$ with the tuples in
$\prod_i(\mathbb F_{q_i}^3\setminus\{0\})$, for instance lexicographic
order with least nonnegative representatives. Fix
$$
 0<c<\min\{2/9,\,2\kappa/(7d+1)\},
 \qquad 3c+\alpha<b<\min\{2/3,\,(2\kappa-(d+1)c)/(2d)\}
 \tag{1}
$$
with $\alpha>0$. Such choices exist. Define the integer block length
and code by
$$
 D=\max\left(1,\left\lfloor\frac{(2p)^{2/3}}{Np^\alpha}\right\rfloor\right),
 \qquad j=\lfloor d_1/D\rfloor\bmod N.                          \tag{2}
$$
In the basis of Section 2, let $x_i$ be the point of $\mathbb R^3/L$
with the selected coordinate triple divided by $q_i$. The rule fixes
the marked isometry class. Choosing a different realization of the
same Gram matrix changes none of the scores. Let $Y_u$ count
sign choices modulo common reversal with
$\mathrm{dist}(\sum_i \sigma_i x_i,0)\le u$. The translation is zero.

**Theorem.** As $m,p\to\infty$ with $m\log m\le c\log p$, this
experiment satisfies (8)–(11) and the higher-order equivalent in
[Sections 4–6](three-transfer.md#4-independent-marks-and-growing-moments)
with their respective order hypotheses. In particular, for
$2^{r-1}/(m\log m)\to 2/e$ we have
$$
 \mathbb E_{\nu_p}(Y_u)_r
 = x^r+O(e^{-c' m})+
  (1+o(1))\frac{\pi^2+16}{2\zeta(3)}(M)_r\,u^6
                  \prod_i\frac{q_i^2-1}{q_i^3-1}                 \tag{3}
$$
for some $c'>0$, uniformly on compact $x$-intervals in $(0,\infty)$.
Here $(j)_r$ is the falling factorial. Only the class is sampled.
Independence conditional on its shape would be false for this rule.

## 2. A basis and an unfolding with one marked vector

Choose a shortest vector $v$ and write $\pi$ for orthogonal
projection onto $v^\perp$. Since $v$ is primitive,
$W=\sqrt{s}\,\pi L$ is a unimodular plane lattice. A homomorphism
$\xi:W\to\mathbb R/\mathbb Z$ records the coefficient along $v$ of
each lift, modulo one. Thus for $w\in W$ its lifts are
$$
 s^{-1/2}w+(\xi(w)+n)v,\qquad n\in\mathbb Z,
$$
using any representative for $\xi(w)$.

Take a Gauss reduced basis $w_1,w_2$ of $W$, with
$$
 a=\frac{\langle w_1,w_2\rangle}{|w_1|^2}\in[0,1/2],\qquad
 y=|w_1|^{-2},\qquad a^2+y^2=|w_2|^2/|w_1|^2\ge1 .
$$
These conditions are achieved by taking a shortest primitive vector,
reducing a complementary generator modulo it, and choosing signs.
When the inequalities are strict the pair is unique up to simultaneous
sign. Indeed a multiple of projection index at least two is longer
than $w_1$ since $y\ge\sqrt3/2$, and at index one the minimizing
lift is unique up to sign. Lift both vectors using coefficients in
$[-1/2,1/2]$, choosing their simultaneous sign to make the first
coefficient nonnegative. The ordered basis consists of $v$ followed
by these two lifts. Generically it is unique up to overall negation,
which leaves every hit unchanged. At ties take the lexicographically
least Gram matrix among the finitely many allowed bases. Equal Gram
matrices give identical scores by isometry. This defines a Borel
score on shapes, as all candidate bases can be enumerated by integer
changes of basis.

For Haar probability $\mu$, unfold a primitive marked vector $v$
modulo sign. For rotation-invariant tests of the marked lattice
invariant under $v\mapsto-v$, the integration measure is
$$
 \frac{2\pi}{\zeta(3)}s^2\,ds\,d\mu_2(W)\,d\xi,                 \tag{4}
$$
where $\mu_2$ is planar Haar probability and $d\xi$ is Haar probability
on the two-dimensional character torus. To see this, apply the
[primitive dual unfolding](poisson-fixed-fraction.md#3-counting-short-hyperplanes)
to $L^*$, retaining its shear variable, as in
[Strömbergsson, Section 2.1, (2.10)–(2.12)](https://arxiv.org/pdf/1104.0108#page=7).
The dual hyperplane lattice is $\sqrt{s}\,W^*$.
If the dual vector pairing to one with $v$ has perpendicular component
$\sqrt{s}\,z$ modulo $\sqrt{s}\,W^*$, then
$\xi(w)=-\langle z,w\rangle\bmod 1$ by integral pairing.
Thus the shear is exactly the stated uniform character, and duality
preserves planar Haar measure. The factor $2\pi$ is half the sphere
area. Modulo rotations and reflection the reduced planar coordinates
have density proportional to $da\,dy/y^2$ on the stated domain,
by the same Haar coordinates in dimension two.

The marked vector is shortest precisely when
$$
 s^3\le\inf_{0\ne w\in W}\frac{|w|^2}{1-\|\xi(w)\|_{\mathbb R/\mathbb Z}^2}.
 \tag{5}
$$
This follows by minimizing each lifted length. Consequently, for
fixed $W,\xi$ the allowed $z=s^2$ form a single interval $(0,Z]$,
with an absolute upper bound on $Z$ by Minkowski's theorem. A tie with
another line can occur only at its endpoint and has Haar measure zero.
Restricting (4) by (5) therefore integrates each unmarked lattice once.
When $s$ varies on this interval the basis changes by the linear map
of factors $s'/s$ along $v$ and $(s'/s)^{-1/2}$ transversely, outside
a null set of planar or shear ties. In particular its residue coordinates
can be held fixed throughout the interval.

## 3. Stability away from switching sets

For sufficiently small $\delta>0$, there is a Borel exceptional set
$\mathcal B_\delta$ with
$$
 \mu(\mathcal B_\delta)\ll\delta\log(2/\delta)                  \tag{6}
$$
such that for $L$ outside this set and every determinant-one map $T$
with $\|T^{\pm1}\|\le e^\delta$, the chosen basis on $TL$ is the
image of that on $L$ up to overall sign. This assertion concerns the
basis before computing the code.

First exclude $\lambda_2(L)\le e^{2\delta}s$. The primitive frame
argument in [Section 2](three-transfer.md#2-height-cutoff-and-smoothing)
gives a pair of lengths $s$ and $\lambda_2$ extendible to a lattice
basis. By [Strömbergsson–Södergren, Theorem 2.5](https://arxiv.org/pdf/2211.05454#page=7)
the probability is bounded by a constant times
$\int_0^{O(1)}s^2\int_s^{e^{2\delta}s}t^2\,dt\,ds=O(\delta)$.
Off this set the shortest line is preserved. We may use $Tv$ for
the transformed first vector.

The induced map of quotient planes distorts lengths by at most
$e^{\pm\delta}$, by minimizing distance to the marked line. Including
the change of normalization, the map $S:W\to W'$ has singular values
between $e^{-3\delta/2}$ and $e^{3\delta/2}$. Thus the parameters
computed on $Sw_1,Sw_2$ satisfy
$$
 |a'-a|\ll\delta |w_2|/|w_1|\ll\delta y,\qquad
 a'^2+y'^2\ge e^{-6\delta}(a^2+y^2).
$$
The first inequality follows from $\|S^*S-I\|\ll\delta$.
Exclude $a^2+y^2\le e^{6\delta}$ and
$\mathrm{dist}(a,\{0,1/2\})\le C\delta y$, with $C$ sufficiently
large. Then the transformed pair is still strictly reduced with
positive inner product. By (4), bounding $s$ above by a constant,
the first set costs $O(\delta)$ and the second costs
$$
 O\left(\int_{\sqrt3/2}^{\infty}\min(1,\delta y)y^{-2}\,dy\right)
 =O(\delta\log(2/\delta)).
$$

Finally the coefficient along $Tv$ of the transformed lift of $w_i$
differs from the old one by
$$
 \left|\frac{\langle T(s^{-1/2}w_i),Tv\rangle}{|Tv|^2}\right|
 \ll\delta s^{-3/2}|w_i|\ll\delta s^{-3/2}\sqrt y .
$$
Here $w_i\perp v$ and $\|T^*T-I\|\ll\delta$.
Exclude both shear coordinates within $C\delta s^{-3/2}\sqrt y$
of $0$ or $1/2$ modulo one. This prevents a change of rounding or
of the simultaneous sign. In (4) we may discard (5) while retaining
$s\ll1$, and the two unrounded coordinates are uniform modulo one
in any fixed planar basis. Test the exclusion before choosing the signs.
The excluded set is invariant under the allowed sign changes. Its mass
is at most
$$
 O\left(\delta\int_0^{O(1)}s^{1/2}\,ds
                \int_{\sqrt3/2}^{\infty}y^{-3/2}\,dy\right)=O(\delta).
$$
All bounds include arbitrarily small $s$ and large $y$. This proves
(6) without a compactness assumption on the sample.

## 4. Comparing a phase with a uniform code

For a nondecreasing $\Phi:\{0,\ldots,M\}\to[0,1]$ let $f_j(L,u)$
be its value on the score with code $j$ in our basis. Write
$$
 \bar f(L,u)=\frac1N\sum_j f_j(L,u),\qquad
 U=\sup_L\bar f(L,4u).
$$
This average equals the independent-point expectation conditional
on $L$. Put
$$
 \omega=\frac{(2p)^{2/3}}{ND},\qquad \delta=p^{-b},\qquad
 \beta=C_0\omega\delta,\qquad h=\delta+2\omega^{-1/2}.
$$
For now assume $\omega$ large and $N\beta<1/4$. On every shape use
the test $F(L)=f_j(L,u)$ with $j=\lfloor N\{\omega s^2\}\rfloor$,
agreeing with (2) at arithmetic points. Write
$I_j=[j/N,(j+1)/N)$ on the circle. A deformation as in Section 3
moves the phase by at most $\beta$, since $s$ is absolutely bounded
and changes by a factor between $e^{-\delta}$ and $e^\delta$.
Take $C_0$ large enough for this bound.

At a shape outside $\mathcal B_\delta$, define $F_+$ to be the sum
of $f_j(L,e^\delta u)$ over all intervals within distance $\beta$
of the phase, capped at one. Define $F_-$ by using
$f_j(L,e^{-\delta}u)$ on the part of $I_j$ at distance strictly
greater than $\beta$ from its endpoints, and zero elsewhere.
On $\mathcal B_\delta$ put $F_+=1,F_-=0$. Then
$$
 F_-(L)\le F(TL)\le F_+(L).
$$
Indeed near a regular comparison point the same coordinate lifts
are transported up to overall negation, so the radius changes by at
most the indicated factors. This direction of comparison leaves
room for ties even on the discrete sample.

We claim that
$$
 \begin{aligned}
 \mu(F_+)&\le\mu(\bar f(\cdot,e^h u))+O(R),\\
 \mu(F_-)&\ge\mu(\bar f(\cdot,e^{-h}u))-O(R),\\
 R&=\delta\log(2/\delta)+U(\omega^{-1/2}+N\beta).
 \end{aligned}                                                   \tag{7}
$$
By (6) the overrides on the exceptional set cost the first error.
In the interval estimates below, use the original enlarged and interior
tests everywhere, before those overrides.
For the other terms fix $W,\xi$ in (4). The measure in $z=s^2$
is proportional to $\sqrt z\,dz$ on $(0,Z]$. Split it into
intervals $[l/\omega,(l+1)/\omega)$ for integers $l\ge0$,
intersected with $(0,Z]$.

On each complete interval with $l\ge\sqrt\omega$, any two values
$z,z'$ give $|\log(s'/s)|\le1/(2l)$. By the diagonal map in
Section 2 each score in the upper sum is bounded by the same code's
score at $z'$ with radius $e^h u$. The reverse bound with $e^{-h}u$
holds on the lower interiors. The ratio of the largest to the smallest
density on this interval is $1+O(\omega^{-1/2})$. In unweighted
length, each enlarged code occupies the fraction $1/N+2\beta$,
and each interior the fraction $1/N-2\beta$. For fixed $z'$, integrate
the bounds in $z$ and divide by the interval's mass. This gives the
corresponding uniform-code averages at $z'$ with factors
$1+O(\omega^{-1/2}+N\beta)$, using the sum before capping for the
upper bound. Now average $z'$ on the same interval with its normalized
density. All those averages are bounded by $U$.

For an interval with $l\ge1$, even if truncated, the upper integral
is at most
$$
 O\left(U\omega^{-1}\sqrt{(l+1)/\omega}\right).
$$
Indeed fix one $z'$ in the interval, use the bound $s'/s\in
[1/\sqrt2,\sqrt2]$ and radius $4u$, then bound each enlarged code's
length by its full-period length $(1/N+2\beta)/\omega$.
This costs $O(U/\omega)$ for the possible final incomplete interval
and $O(U\omega^{-3/4})$ for $1\le l<\sqrt\omega$. For $l=0$ split
at $2^{-n}/\omega$, $n\ge0$. On each nonempty dyadic piece the same
full-period length bound applies, with density at most
$(2^{-n}/\omega)^{1/2}$, giving a total $O(U\omega^{-3/2})$.
The uniform-code integrals on all discarded intervals satisfy the
same bounds from their masses, and the lower test is nonnegative.
Integration over $W,\xi$ proves (7). Using $U$ here is essential
when comparing the probabilities of rare scores.

## 5. Error budget and the critical window

By the prime number theorem,
$\log P=(1+o(1))m\log m$ and $N\asymp P^3$.
Thus $P\le p^{c+o(1)}$, $\omega\sim p^\alpha$ by (1)–(2), and
$N\beta\ll p^{3c+\alpha-b+o(1)}$. Use the
[comparison lemma (4)–(5)](three-transfer.md#2-height-cutoff-and-smoothing)
with bound one and the tests of Section 4. The arithmetic smoothing
cost is $O(p^{-2(\kappa-db)/(d+1)}\log(2p))$. Both this exponent
of decay and $b$ exceed $c$. Consequently for some $\gamma>0$
depending only on the choices in (1),
$$
 \begin{aligned}
 \mu(\bar f(\cdot,e^{-h}u))-O((P^{-1}+U)p^{-\gamma})
 &\le \nu_p(F)\\
 &\le\mu(\bar f(\cdot,e^h u))+O((P^{-1}+U)p^{-\gamma}),
 \qquad h\ll p^{-\gamma}.
 \end{aligned}                                                    \tag{8}
$$
The constants are independent of $\Phi$. The factor $N$ enters
through the resolution of the phase, and there is only one
application of the shape estimate per side.

For logarithmic orders with $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$
take $\Phi(j)=(j)_r/(M)_r$. Here
$(M)_r=P^{1+o(1)}$ by taking logarithms, and
$(M)_r U\le\exp(O(m))$ by
[the fixed-lattice estimate (1)](three-threshold.md) at $4u$.
Thus the additive error after multiplication by $(M)_r$ is
$p^{-\gamma+o(1)}$. It is smaller than $e^{-Km}$ for every fixed
$K>0$ eventually. The [Haar law](three-law.md) at
$x_\pm=xe^{\pm3h}$ gives the exponent
$\max(0,\log\lambda+1-\log 2)$ by monotonicity between fixed
bracketing parameters. Below $2/e$ it gives $x^r+O(e^{-c'm})$.
At $2/e$ the [uniform Haar expansion](three-window.md) gives (3):
the change in $x^r$ is $O(x^r r h)$ and the second term changes by
a factor $e^{\pm6h}$. The comparison works on either side of the
window even when the two contributions have different orders.

For $Y_u=M$, $Y_u>M/2$ and the normalized factorial restricted to
$Y_u>M/2$, use the corresponding indicators or
$\Phi(j)=(j)_r\mathbf1_{\{j>M/2\}}/(M)_r$. The
[majority bound](three-transfer.md#5-relative-accuracy-for-rare-scores)
gives $U\le B_2=\prod_i(q_i^2-1)/(q_i^3-1)\asymp P^{-1}$
also at $4u$, independently of $1\le r\le M$. For the full normalized
factorial with $r-\log_2 m-2\log_2\log m\to+\infty$, $r\le M$,
[the conditional estimate (9)](poisson-high-moments.md) gives
$U\le P^{-1}\exp(o(m))$ by the same argument as in the majority
bound. In each case (8) costs $o(u^6 B_2)$ because
$u^6\asymp M^{-2}$ and $m=o(\log p)$. Squeezing at fixed dilations
of $u$ and then letting them tend to one gives the claimed
[Haar majority equivalents](poisson-plane-majority.md) for $r\to\infty$
and the full equivalent in the higher range. This completes the
proof.

The argument is a paper proof using the effective shape estimate.
It need not resolve lattice shapes at the scale of one integer:
$D\to\infty$ in (2). A fixed small modulus for $d_1$, an arbitrary
assignment of marks, or the larger range (7) of the independent
experiment would require further input.
