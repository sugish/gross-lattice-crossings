# A lower bound for the two separate squares

This note tests the two Cauchy–Schwarz factors in
[the completion estimate](complete-sums-v21.md) at $k=\ell=1$.
The loss $X/T$ persists even if both numerators must be units, the
two determinants must be coprime and the partner must be $3\bmod4$.
We first let the partner range over candidate integers in an
interval. [Section 6](#6-keeping-the-actual-partner-support-on-the-larger-scales)
then recovers the same loss **on the actual partner support** for
$X\ge B\sqrt h\, R^\sigma$, including the full arc for small fixed $\sigma>0$.
The [sampling argument](partner-windows-v21.md) removes this extra
inequality, covering the whole range $R\le X\le R/h$.

## 1. Statement

Fix $1/2<\beta\le2/3$, a rectangular box of positive volume, a
parity, and a smooth compactly supported nonnegative test
$\phi\not\equiv0$. Write
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=R^2h,\quad
 T=H^2U,\quad \gamma=1-3\beta/2,\quad R\le X\le R/h.
$$
Constants in the endpoints for $X$ may be changed by fixed factors.
The notation $\lesssim$ allows $R^{o(1)}$ losses. For an occurring
primitive minor $D$ put
$$
 V_D(u)=V_{D,1}(u),\qquad
 |V_D(\bar j)|^2=D|A_D(j/D)|^2,\qquad
 P_D=D^{-1}\sum_{u\bmod D}^{*}|V_D(u)|^2.
$$
Here $V_D$ is the full dual sum of
[§2 of the completion estimate](complete-sums-v21.md#2-the-two-inputs-about-individual-coefficients)
and the star requires a unit. In particular $P_D$ uses only the
**full** denominator, with all blocks of that determinant summed.

Let $\mathcal I$ be an interval in $R^2+O(B)$ of length comparable
to $B$. Let $\mathcal G$ be an interval of positive integers in
$[1,CX]$ of length comparable to $X$, with $C$ fixed. One can for
instance take the integers in $[X/16,X/8]$. Consider
$$
 \mathcal B_1=
 \sum_D\ \sum_{u\bmod D}^{*}|V_D(u)|^2
 \sum_{\substack{g\in\mathcal G,\ E\in\mathcal I\cap\mathbb Z\\
    E\equiv3\bmod4,\ gu\equiv E\bmod D\\ (g,D)=(g,E)=1}}1 .
 \tag{1}
$$
Indeed $u=\bar j$, $Ej-Dj'=g\bmod DE$ determines $j'$ uniquely,
$(D,E)=1$ and $(j',E)=1$. The congruence and $(g,D)=1$ imply the
coprimality of $D,E$. The two conditions on $g$ are equivalent to
these requirements on the partner under the congruence. The gap
corresponds to a circular distance $g/(DE)$ since $g=o(DE)$.

**Theorem.** Uniformly in these ranges,
$$
 XBTh\lesssim \mathcal B_1\lesssim XBTh. \tag{2}
$$
The same holds with negative gaps, hence also for the second
separate square $\mathcal B_2$ with the roles reversed. The lower
bound already holds if the outer sum is restricted to sufficiently
rough $D$. Consequently the normalized estimate resulting from
these two enlarged squares has size
$$
 \frac{\sqrt{\mathcal B_1\mathcal B_2}}{R^2(Th)^2}
   = \frac XT R^{o(1)}. \tag{3}
$$
This matches the leading term of (C1) and (C2). Indeed the ratio of
the other term in $P_{1,1}$ of (C1) to $X/T$ is
$(1+B/X)R^\gamma/H^2\ll R^{-\beta/2}$.
At $X\asymp R/h$ the power of $R$ in (3) is $-2+7\beta/2$.
At and beyond $\beta=4/7$ the two enlarged squares cannot supply
a power saving. This is a lower bound on an upper-bound method.
It gives no such lower bound for the original signed correlation.

## 2. Mass on the full denominator

For sufficiently small fixed $\rho>0$, let $\mathcal R$ be the
occurring $D$ with no prime divisor below $z=R^\rho$. Then
$$
 \sum_{D\in\mathcal R}P_D\gg Th/(\log R)^2 . \tag{4}
$$
The first paragraph of the
[rough-block sieve](absolute-v21.md#2-a-large-set-of-full-denominators)
applies unchanged. For fixed diagonal entries its error
$O(R^{1/4}\log R)$ is $o(U/\log^2 R)$ here too. Hence
$\sum_{D\in\mathcal R}m_D\gg T/(\log R)^2$, where $m_D$ counts
**all** primitive blocks of that determinant. We do not discard
minors of large multiplicity. In this range we have only
$\sum_Dm_D^2\lesssim TR^\gamma$.

On the whole grid modulo $D$, orthogonality and the nonnegative
weights give a lower bound $\gg m_D h$ from the identical pairs
alone, as in the
[full-grid calculation](absolute-v21.md#3-the-absolute-mass-of-the-coefficients).
The grid partitions into the reduced fractions at all divisors.
We prove that the proper divisors at all rough minors together cost
$O(Th R^{-\delta})$ for some $\delta>0$. The constant frequency costs
$\lesssim h^2 TR^\gamma$, which suffices since $\gamma<\beta$.

For $1<d<D$, set $k=D/d\ge z$. Use the
[dual expansion and phase](complete-sums-v21.md#2-the-two-inputs-about-individual-coefficients)
and truncate at radius $V=h^{-1/2}R^\nu$ with $\nu>0$ sufficiently
small. This identity applies at every divisor before any high-frequency
restriction. The tails are negligible to any prescribed power.
After inverting the numerator, extend its second moment to all
residues modulo $d$ and apply orthogonality. As the Gauss factor
has absolute value $d^{-1/2}$, the resulting cost is bounded by
$O(h^2)$ times the number of ordered pairs of blocks and vectors
$(C,w),(C',w')$ with common determinant $D$ and
$$
 Q_C(w)\equiv Q_{C'}(w')\bmod D,\qquad
 w\in\Lambda_{C,k},\quad w'\in\Lambda_{C',k}.
$$
Indeed equality of the two dual phase labels modulo $d$ implies
the congruence after multiplying by $4k^2$. Each lattice here is
the kernel of a surjective linear coordinate modulo $k$.

We detail the refinement of
[the collision count for (F2)](folded-v21.md#2-the-two-integer-coordinates).
Choose $\gamma<\theta<\beta/2$, possible since $\beta>1/2$. The
[lattice covering](equal-minors-v20.md#1-a-covering-by-four-dimensional-lattices)
applied at radius $V$ gives, for $\lambda_1\lambda_2>R^\theta$,
a total number of pairs
$$
 \lesssim T R^\gamma
 (1+V+V^2R^{-\theta}+V^3/R+V^4/R^2).
$$
For the smaller products the orthogonal graph argument there applies
since $R^\theta\sqrt h=o(1)$ and $V=o(R^{1-\theta})$.
The exceptional block pairs off the signed permutation graphs
contribute $\lesssim T(HR^\theta/U)V^2$.
Both bounds save a power over $T/h$ for sufficiently small $\nu$.
For example at $\nu=0$ the critical exponents after division by $T/h$
include $\gamma-\beta/2$, $\gamma-\theta$, $\gamma+\beta/2-1$
and $\theta-\beta/2$, all strictly negative.

For signed permutations there are at most eight images per source
block and vector. The source lattice has index $k$, so the number
of its short vectors is $O(1+V+V^2/k)$ by slicing parallel to a
shortest vector. The total on these graphs is therefore
$\lesssim T(1+V+V^2/z)$, also saving a power over $T/h$ if
$2\nu<\rho$ and $\nu<\beta/2$. In all these counts the divisor
choices cost at most $R^{o(1)}$. Multiplication by $O(h^2)$ proves
the asserted bound on the proper grids and hence (4).

## 3. A short proof for the enlarged interval in (C5)

First allow all $E$ near $D$, all $0<|g|\le c X$ and drop both
coprimality conditions in the innermost sum of (1). Take
$|E-D|\le cB$ for fixed $c>0$, enlarging the partner interval by a
constant factor if necessary. For any unit $u\bmod D$ the number
of such partners is $\gg XB/D$. Indeed map the integer points
$(v,w)$ with $0\le v\le cX$ and $0\le w\le cB$ to $uv-w\bmod D$.
At least one fiber contains $\gg XB/D$ points. Subtract one fixed
point of that fiber from all its other points. Each difference
$(g,x)$ gives $gu\equiv x\bmod D$ and $E=D+x$.
Since $B,X=o(D)$ and $u$ is a unit, neither coordinate vanishes.
There are still $\gg XB/D$ differences since $XB/D\gg H\to\infty$.
This is the half-box argument with both signs of the gap.

Summing with weight $|V_D(u)|^2$ now costs at least
$\gg XB\sum_{D\in\mathcal R}P_D$, as required for this enlargement.
Keeping the unit conditions and admitting an arbitrary translated
partner interval requires more care.

## 4. A uniform completion with the first unit condition retained

For fixed $D$ write
$$
 \mathcal W_D(\mathcal G,\mathcal E)=
  \sum_{u\bmod D}^{*}|V_D(u)|^2
   \sum_{\substack{g\in\mathcal G,\ E\in\mathcal E\\gu\equiv E\bmod D}}1,
 \qquad
 L_D=\sum_{C,w}|b_{C,w}|.
$$
We may truncate throughout as in §2, including in $P_D$.
The full Poisson weights satisfy $L_D\ll m_D$ by rapid decay, hence
$\sum_D L_D^2\lesssim TR^\gamma$. For $\mathcal E$ an arithmetic
progression of step four with $O(B_0)$ elements, and
$\mathcal G\subseteq\{g:0<|g|\ll X_0\}$, $B_0,X_0\ge1$, we claim
$$
 \mathcal W_D(\mathcal G,\mathcal E)
 =|\mathcal G||\mathcal E| P_D
  +O_\epsilon(R^\epsilon(B_0+X_0)L_D^2). \tag{5}
$$
The progressions and ranges here have polynomial size in $R$.
If $\mathcal G$ instead consists of multiples of a fixed prime $p\mid D$
of size at most $O(X_0)$, zero still excluded, the same error applies.

For a pair of dual labels in the expansion of the square put
$c=\overline2(M-M_1)\bmod D$ as in (C6). The unit condition gives
$$
 \sum_{\substack{u\bmod D,\ (u,D)=1\\ gu\equiv E\bmod D}}e_D(-cu)
 =
 \sum_{a\mid D}\frac{\mu(a)}a
 \sum_{\substack{t\bmod D\\ gt\equiv c\bmod D/a}} e_D(-tE).
 \tag{6}
$$
This follows by inserting the additive indicator for $gu=E\bmod D$,
then using Möbius inversion for $(u,D)=1$. The $t=0$ term, after
summing over dual labels with their weights, equals $P_D$ for every
$g,E$, by the same inversion. In particular we keep the energy on
the **unit** grid in the main term.

For $t\ne0$, let $v$ be the centered representative of $4t\bmod D$.
The change is bijective and preserves nonzero residues. The geometric
sum on $\mathcal E$ is $O(\min(B_0,D/Z))$ if $Z\le |v|<2Z$.
In this range the nonzero product $gv$ lies in the residue class
$4c\bmod D/a$ and has size $O(X_0 Z)$. Hence there are
$\lesssim 1+a X_0 Z/D$ admissible pairs, by the divisor bound.
After multiplication by $1/a$, summing these bounds over $a$ and
the dyadic ranges gives $\lesssim B_0+X_0$. This proves (5).
The variant restricting $g$ to multiples of $p\mid D$ is an immediate
subset of the same nonzero-product count.

## 5. The local density in the enlarged square

Let $\mathcal E$ be the integers in $\mathcal I$ congruent to
$3\bmod4$. We have the explicit formula
$$
 \mathcal B_1=
 |\mathcal G||\mathcal E|\frac8{\pi^2}
 \sum_D P_D\prod_{p\mid D}\frac p{p+1}
 +O_{\epsilon}\!\left(R^\epsilon(B+X)TR^\gamma\right).
 \tag{7}
$$
The same formula holds with any restriction on the source minors,
with the same absolute error. A negative gap interval works as well.

To prove this, fix $D$ and keep $(g,D)=1$. Insert
$\sum_{b\mid g,E}\mu(b)$ to impose $(g,E)=1$. Only odd $b$ coprime
to $D$ occur. Write $g=bg_1$, $E=bE_1$ and cancel $b$ in
$gu\equiv E\bmod D$. For $b\le CX$ use (5) on the set of $g_1$
coprime to $D$ with $bg_1\in\mathcal G$, and the progression of
$E_1$ with $bE_1\in\mathcal E$. Take $X_0=1+X/b$, $B_0=1+B/b$.
The sum of errors over $b$ is $\lesssim(B+X)L_D^2$. The product of
the two cardinalities in the main term is
$$
 \left(\frac{|\mathcal G|}{b}\frac{\varphi(D)}D+O(\tau_0(D))\right)
 \left(\frac{|\mathcal E|}{b}+O(1)\right),
$$
by ordinary inclusion-exclusion. Here $\tau_0$ counts divisors.
The summed rounding error before multiplication by $P_D$ is
$O((B+X)\tau_0(D)\log R)$. Extending the main series to infinity
costs $O(B)$ in these same units. The local factor is
$$
 \frac{\varphi(D)}D\prod_{p\ {\rm odd},\ p\nmid D}(1-p^{-2})
  =\frac8{\pi^2}\prod_{p\mid D}\frac p{p+1},
$$
since $D$ is odd. Now $P_D\le L_D^2$ and $\sum_D L_D^2\lesssim TR^\gamma$,
proving (7).

The product over primes dividing $D$ is bounded above by one and
below by a positive constant on the rough minors. Use (4) for the
lower bound. For the upper bound extend the inverse numerator to
all residues and use orthogonality with [(C4)](complete-sums-v21.md#2-the-two-inputs-about-individual-coefficients)
at $k=1$ to get $\sum_D P_D\lesssim Th$ by taking $\nu$ arbitrarily
small. The error in (7) saves a power on the main scale since
$$
 \frac{(B+X)TR^\gamma}{XBTh}
 \ll \frac{R^\gamma}{H^2}(1+B/X)\ll R^{-\beta/2}.
$$
This proves (2).

## 6. Keeping the actual partner support on the larger scales

The following strengthens the obstruction on the part of the range
where the main bound loses its saving. Keep $1/2<\beta\le2/3$ and
fix $\sigma>0$. Suppose
$$
 B\sqrt h\,R^\sigma\le X\le R/h .
$$
In (1) take an interval $\mathcal I$ containing all the occurring
minors, take $\mathcal G$ to consist of the integers in
$[a X,b X]$ for fixed $0<a<b$, and require that $E$ **actually occur**
as a determinant of a primitive block in the box. Denote this smaller
sum by $\mathcal B_1^{\rm act}$. Then
$$
 XBTh\lesssim\mathcal B_1^{\rm act}\lesssim XBTh .
 \tag{8}
$$
Both $D,E$ can be restricted to rough minors for the lower bound.
The same holds for the other square by changing the sign of the
interval of gaps. In particular $a=1/32$, $b=1/16$ fits inside the
cutoff of (C1), with triangular weight bounded below as well. At
$X=R/h$ one can choose any fixed $\sigma<5\beta/2-1$. Occurrence
means that the partner has at least one block in the box. It makes
no requirement that its coefficient at that numerator be nonzero.

### A weighted count of actual partners

Choose $0<\mu<\min(\rho,\beta/2)/2$ as small as desired. Within the
rough minors retain the set $\mathcal D_0$ where $m_D\le R^{\gamma+\mu}$.
By the elementary second moment, this loses at most
$\lesssim TR^{-\mu}$ blocks. Thus both the rough-block count and
(4) hold on $\mathcal D_0$. Indeed the full-grid lower bound of §2
applies on any subset and the total proper-grid error only decreases.

Write $\delta=X/R^2=o(1)$, and take a fixed nonzero smooth function
$0\le\psi\le1$ supported in a compact subinterval of $(a,b)$.
The function
$$
 \Psi_\delta(x)=\sum_{n\in\mathbb Z}\psi((x-n)/\delta)
$$
is periodic of period one. Its value at $Ej/D$ can be positive only
if $g=Ej-Dn$ belongs to $\mathcal G$, because $D/R^2=1+O(h)$.
Such an integer $n$ is unique, and $E=D$ contributes zero.
Initially ignore the unit condition at the partner and the coprimality
between the two determinants. Form
$$
 \mathcal M=
 \sum_{D\in\mathcal D_0}
 D\sum_{j\bmod D}^{*}|A_D(j/D)|^2
 \sum_{\substack{E\in\mathcal D_0\\E\ne D}} m_E\Psi_\delta(Ej/D).
$$
The expected size comes from the constant Fourier coefficient
$\delta\int\psi$ of $\Psi_\delta$. By (4) on the retained set this
term is, since $m_D\le R^{\gamma+\mu}=o(T/(\log R)^2)$,
$$
 \gg X h T^2/(\log R)^4 .
 \tag{9}
$$

To estimate the other harmonics, let
$$
 W_D(j)=
 \sum_{\substack{E\in\mathcal D_0\\E\ne D}} m_E
 \sum_{t\ne0}\delta\widehat\psi(\delta t)e_D(jt(E-D)).
$$
Here $e_D(x)=\exp(2\pi i x/D)$. Retain $|t|\le\delta^{-1}R^\nu$
with $\nu>0$ arbitrarily small. The omitted tail is negligible
to any prescribed power by rapid decay. Group the terms by
$t(E-D)\bmod D$ **before** applying Parseval. For any residue there
are $O(1+R^\nu B/X)$ integer lifts, since $|E-D|\ll B$. Even for
the zero residue the integer product itself is nonzero. Each lift
therefore has at most a divisor number of representations. Cauchy
within each residue and orthogonality on the entire grid give
$$
 \sum_{j\bmod D}|W_D(j)|^2
 \lesssim D(1+B/X)\delta\sum_E m_E^2
 \lesssim (1+B/X) X T^2/B .
$$
We used $\delta^2\sum_t|\widehat\psi(\delta t)|^2\ll\delta$,
$T\asymp B R^\gamma$, and absorbed the arbitrarily small loss.

By [the fourth moment at full denominator](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
and convexity, $\sum_j^* |A_D(j/D)|^4\lesssim m_D^4 h^2/D$.
Cauchy in $j$, followed by summation over $D$, bounds the total
nonconstant contribution in absolute value by
$$
 \lesssim R h\sqrt{(1+B/X)X/B}\,T\sum_D m_D^2 .
$$
Dividing by $XhT^2$ gives $\lesssim\sqrt{h(B/X)(1+B/X)}$ since
$R^{1+\gamma}\asymp B\sqrt h$. This saves a power for
$X\ge B\sqrt h\,R^\sigma$, proving the lower bound (9) for
$\mathcal M$ itself. Reflect the test for the negative gaps.

### Removing the nonunit and noncoprime pairs

Here we use the ambient integer interval only to **upper bound bad
partners**. In $\mathcal M$ every bad pair has some prime
$p\ge z$ dividing $g$ and either $D$ or $E$. Indeed if $D,E$ share a
prime it divides $g$. Otherwise the partner numerator is a unit
precisely when $(g,E)=1$. The prime two cannot occur.

For each $D\in\mathcal D_0$ apply (5), majorizing the weight
$m_E\Psi_\delta(Ej/D)$ by $R^{\gamma+\mu}$ on the bad set.
If $p\mid D$, restrict $\mathcal G$ to multiples of $p$. This
removes at most $\lesssim 1/z$ of the unrestricted main term,
since the number of such primes is at most a divisor bound and
$X\gg z$. The errors sum to $\lesssim(B+X)L_D^2$ before the weight
factor. If $p\nmid D$ and $p\mid g,E$, divide $g,E$ by $p$ as in §5.
For these primes
$$
 \sum_{z\le p\le CX}(1+X/p)(1+B/p)
     \lesssim XB/z+B+X .
$$
This follows even by summing over all integers in the indicated
range. The errors in (5) again sum to $\lesssim(B+X)L_D^2$.

Using $\sum_D P_D\lesssim Th$ and summing over the source minors,
we have removed a weight of at most
$$
 \lesssim R^{\gamma+\mu}
 \left(\frac{XB}z Th + (B+X)TR^\gamma\right).
$$
As $B R^\gamma\asymp T$, the ratio to $X h T^2$ is
$\lesssim R^\mu(R^{-\rho}+R^{-\beta/2})$, a power saving.
For surviving pairs $u=\bar j$ and the label on the other side is
unique and reduced. Since $m_E\le R^{\gamma+\mu}$, removing this
weight gives
$$
 \mathcal B_1^{\rm act}
 \gg \frac{X h T^2}{R^{\gamma+\mu}(\log R)^4}
 \asymp \frac{XBTh}{R^\mu(\log R)^4}.
$$
Take $\mu$ arbitrarily small. The upper bound follows from (2),
which proves (8).

Consequently the two **actual** Cauchy–Schwarz factors already have
the scale (3) on the full arc, even before completion. This rules
out improving the exponent there by sharper estimates on those two
separate factors alone. It does not exclude a more selective
partition before applying Cauchy–Schwarz, or cancellation in the
original signed sum.

## 7. Formal scope

[GapPartner](../../lean/GrossCrossings/Directional/GapPartner.lean)
proves the unit and gcd relations for signed integer gaps.
[GapBox](../../lean/GrossCrossings/Directional/GapBox.lean) and
[GapBoxAxes](../../lean/GrossCrossings/Directional/GapBoxAxes.lean)
give the finite box lower bound of Section 3, including the exclusion
of the axes. [GapUnits](../../lean/GrossCrossings/Directional/GapUnits.lean)
proves (6) for every positive modulus.
[GapParseval](../../lean/GrossCrossings/Directional/GapParseval.lean)
proves the finite Parseval inequality for a frequency map with bounded
fiber sizes used in Section 6. The bounds on these sizes and the
asymptotic estimates use paper arguments.
