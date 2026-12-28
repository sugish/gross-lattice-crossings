# A forced positive contribution at nonzero shifts

The proposed [sufficient condition (G)](gap-covariance-v21.md#1-one-condition)
fails for a fixed admissible test throughout $5/6\le\beta\le6/7$.
The failure comes from pairs with three different diagonal values.
It persists with the actual denominators, multiplicities, signed
coefficients and both signs of the frequency difference.

## 1. Statement

Use $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$, $T=H^2U$,
$B=U^2$, $N=RB$, $X=R/h$, and $Q=BH^\tau$. Use exactly the
coefficients $Z_b(g)$, the diagonal $\mathcal D_0$ and the triangular
positive-shift sum $\mathcal V_J$ of (G). Thus $b=(D,E,d,e)$ with
$D\ne E$, $d\mid D$, $e\mid E$, $d,e>Q$, $a_b=(d,e)$, and the
weight of shift $r$ is $1-r/J$. Write $\lesssim,\gtrsim$ for
inequalities allowing a factor $R^{o(1)}$.

**Proposition.** Fix $5/6\le\beta\le6/7$, $0<\tau<1/3$. Take the
[box of (T1)](three-diagonals-v20.md#1-statement-and-normalization),
both vector coordinates odd and a fixed nonnegative smooth compactly
supported test equal to one on $[c,2c]^2$, with $c>0$ sufficiently
small. For every sufficiently large local scale, every integer
$|n_0-R^3/2|\le N+1$ and every $1\le J\ll X$,
$$
 \frac{\mathcal D_0+2\mathcal V_J}{J}
 \gtrsim \frac{R^4 h^2 H}{X}\asymp R^{4-4\beta}.                 \tag{A}
$$
Consequently for $J=\lceil R^\varepsilon X/H^2\rceil$,
$0<\varepsilon<2-2\beta$,
$$
 \frac{\mathcal V_J}{J}\gtrsim R^{4-4\beta}.                   \tag{B}
$$
In (G) the proposed upper exponent is $9-10\beta-\delta$ for
some $\delta>0$. The excess of the lower exponent is
$6\beta-5+\delta>0$, including at $\beta=5/6$. At $\beta=6/7$ the
comparison is $4/7$ against $3/7-\delta$.

## 2. Keeping a single shared diagonal for every cutoff

Here are the details extending [the proof of (T1)](three-diagonals-v20.md)
to the parameters of the proposition. In its notation there are
$\asymp T$ selected blocks of multiplicity one. Take their ordered pairs
$\mathcal A_1$ sharing the first diagonal but with distinct second
diagonals. We need
$$
 \sum_{\mathcal A_1}R^2\langle G_C,G_{C'}\rangle\gg R^2Th .       \tag{C}
$$
For the original small $\tau$ and $\beta<6/7$ this is precisely (T1).
The following argument covers all the stated $\tau$ and the endpoint.

In §§2–4 there take $\rho=1/1000$ in place of the lattice cutoff
exponent, and write $J_0=\sqrt U R^{-\rho}$, $V=h^{-1/2}R^\rho$,
$K=R^2/Q$ to avoid confusing $J_0$ with the shift length.
The selection and (T2)–(T3) apply unchanged. Indeed $H^2/U=o(1)$,
$hJ_0=o(1)$, $K/U\asymp R^{3\beta/2-1-\tau(1-\beta)}$ grows by a
power, $J_0^2=o(U)$, and $HUh\asymp R^{2-5\beta/2}=o(1)$.
The repeated matrices are the explicit solutions
$(v,v')=((x,y),(u,y))$ there, with one free odd $y$.

For (T4) replace its $E$ by
$$
 E_* = h\big[1+V/J_0+(1+V^2/K)^2\big] H^{1+2\tau}.
$$
Indeed for $U<d\le Q$, $k=D/d\ge K/2$, truncate the dual sum at $V$
as in §4. If all the retained lattice vectors lie on one line,
there are $O(1+V/J_0)$ points, and each inverse-phase label has at
most two. Equality of labels implies equality of integer norms since
$RV^2=o(D)$. A line meets such a level set at most twice. If there
are two independent vectors, the shortest has length at least $k/V$
by pairing it with an independent retained vector and using the index
$k$. Slicing along this shortest vector now gives $O(1+V^2/k)$
points. In the second case use the square of this count for all
collisions. Orthogonality therefore bounds each block's squared
coefficient mass at $d$ by
$\lesssim h^2[1+V/J_0+(1+V^2/K)^2]$. The same multiplicity and
spacing factors as in (T4) cost $\lesssim H^{1+2\tau}$ together.

For (T5) use [the joint bound (J1)](joint-phase-v21.md#1-statement)
with just one allowed partner diagonal pair. The off-diagonal cost
is $\lesssim Th\,U/H$ since $h\ll H^{-1}$ and $U/H\to\infty$.
The same-block cost is $\lesssim Th$ by full-grid orthogonality
and [the block collision estimate](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction).
There are no other equal-minor pairs in the selection. Hence
$\sum_{a,b}\|G_{ab}\|^2\lesssim Th\,U/H$.

If the difference of the two sums of squares in
[§6](three-diagonals-v20.md#6-the-cross-terms) for $G$ is below $Th$,
both sums are now $\lesssim Th\,U/H$. The error in deleting the
intermediate coefficients divided by $Th$ is consequently
$\lesssim E_*+\sqrt{E_*U/H}$. This tends to zero because
$$
 E_* U/H\ll
 R^{2\rho+1/2-3\beta/4+2\tau(1-\beta)}
 +R^{4\rho+1-3\beta/2+4\tau(1-\beta)}.
$$
Before the $\rho$ losses the two exponents are at most $-1/72$
and $-1/36$, respectively. This proves (C) in the remaining case.

## 3. Forcing a global shift lower bound

Let $\mathcal F$ contain all the tuples over $\mathcal A_1$. For
each such pair $m_D=m_E=1$. No equal high fractions occur since
a common reduced denominator would divide $0<|D-E|\ll B<Q$.
Thus by the [exact triangle identity](diagonal-v20.md#4-an-exact-spacing-identity)
and the definition of $Z$, (C) reads
$$
  \sum_{b\in\mathcal F} a_b^{1/4}\Re\sum_g Z_b(g)\gg R^2Th.
$$
In this family the weight cost satisfies
$$
 \sum_{b\in\mathcal F}\sqrt{a_b}\lesssim T^2/H.               \tag{D}
$$
Fix the source block and a divisor $l\mid D$ equal to $a_b$.
The partner must have the same first diagonal $a$, one of $O(H)$
second entries $b'$, and $x^2\equiv ab'\pmod l$ with $|x|\ll U$.
As $l\mid E$ and $(ab',x)=1$, these are unit roots at every prime
of the odd $l$. There are at most $2^{\omega(l)}$ classes and
$\lesssim 1+U/l\ll U/\sqrt l$ choices up to subpowers, since
$l\le|D-E|\ll U^2$. Summing over $l,d,e$ costs divisor factors.
The result is $\lesssim THU=T^2/H$.

Each gap occurs in exactly $J$ integer windows $(s,s+J]$, with
$O(X)$ possible starts for the common support. Apply Cauchy over
$b\in\mathcal F$ with (D), then over starts. Extend the **squared
moving sums** to all tuples by positivity. This yields
$$
 J^2 (R^2Th)^2
 \lesssim \frac{T^2}{H} X \sum_b\sum_s
    \left|\sum_{s<g\le s+J} Z_b(g)\right|^2
 =\frac{T^2}{H} X J(\mathcal D_0+2\mathcal V_J).
$$
This proves (A). Individual shift correlations may have either sign.
For the length in (G), [the diagonal estimate (2)](gap-covariance-v21.md#2-two-unconditional-bounds)
gives $\mathcal D_0/J\lesssim R^{9-10\beta-\varepsilon}$.
This is a power smaller than (A), proving (B).

## 4. What the contradiction rules out

The implication from (G) to the desired cancellation remains valid.
Its hypothesis fails even inside the proposed range, for example at
$\alpha=\beta/3=5/18$. Squaring separately for each tuple is costly.
The repeated matrices contribute on the scale $Th$ in the original
signed sum, while the comparison scale is $(Th)^2$. Their ratio
$1/(Th)$ decays for every fixed $\beta<6/7$. See the
[direct separation](harmonics-v22.md) and the
[weighted shift alternative](shift-v22.md). A power saving in the
remaining signed sum, and hence the sharp return exponent by this
route, is open.

[GapBarrier](../../lean/GrossCrossings/Directional/GapBarrier.lean)
proves the exact integer overlap, total and moving-square identities.
[GapForce](../../lean/GrossCrossings/Directional/GapForce.lean)
proves the subfamily inequality and the finite obstruction for complex
coefficients. Its `shifts` equals $J\mathcal V_J$.
[GapPowers](../../lean/GrossCrossings/Directional/GapPowers.lean)
checks the two strict margins in §2 and the limiting exponent comparison.
[GapObstruction](../../lean/GrossCrossings/Directional/GapObstruction.lean)
combines these steps in `Packets.no_G`. Given the signed family bound
(C), the weight bound (D), the diagonal bound and the window size
estimates, it excludes every positive power saving in (G).
The analytic block estimates and the construction in (C) remain paper proofs.
