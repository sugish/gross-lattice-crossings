# Actual partner determinants on every gap scale

This supplements [the two-square obstruction](completion-barrier-v21.md).
In its §6 one can use the **entire range**
$$
 1/2<\beta\le 2/3,\qquad R\le X\le R/h .
$$
In particular no lower bound on $X/B$ is needed. We replace only the
estimate for the oscillating part of the partner count. The argument
uses continuous Parseval on the whole circle, then samples the result
on a subset of the numerator grids.

## 1. Statement and inputs

Use the box of positive volume, parity and nonnegative nonzero smooth
test of [§1](completion-barrier-v21.md#1-statement). Set
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=R^2h,\quad
 T=H^2U,\quad \gamma=1-3\beta/2,\quad \delta=X/R^2 .
$$
In particular $T/B\asymp R^\gamma$ and $\delta=o(1)$.
Write $\lesssim$ for bounds allowing $R^{o(1)}$. The minors are
$D,E=R^2+O(B)$. The multiplicity $m_D$ counts all primitive blocks
of determinant $D$. Write $e(t)=\exp(2\pi i t)$.

**Proposition.** For any fixed $0<a<b$, let the positive integer
gap $g$ run through $[aX,bX]$. Sum over **distinct occurring**
coprime minors $D,E$ and reduced $j\bmod D$, $j'\bmod E$ with
$Ej-Dj'\equiv g\bmod DE$. Then the first separate square satisfies
$$
 XBTh\ \lesssim\
 \mathcal B_1^{\rm act}=\sum_{D,E,j,j',g}D|A_D(j/D)|^2
 \ \lesssim\ XBTh .
 \tag{1}
$$
Each determinant in this outer sum occurs once. Its multiplicity is
already included in $A_D$. The same bounds hold for the second square
with weight $E|A_E(j'/E)|^2$. Both lower bounds persist if the two
minors have no prime divisor below $z=R^\rho$ for sufficiently small
fixed $\rho>0$. This is a bound for **separate squares**. It is not
a lower bound for a sum of products of coefficients.

Take the rough minors with $m_D\le R^{\gamma+\mu}$, denoted by
$\mathcal D_0$, where $\mu>0$ is arbitrarily small with
$$
 \mu<\min\{\rho/2,\ \beta/4,\ (\beta-1/2)/2\}.
$$
By [the mass on full denominators](completion-barrier-v21.md#2-mass-on-the-full-denominator)
and the multiplicity cutoff in §6 of that note,
$$
 \sum_{\mathcal D_0}m_D\gg T/(\log R)^2,\qquad
 \sum_{\mathcal D_0}\sum_{j\bmod D}^{*}|A_D(j/D)|^2\gg Th/(\log R)^2,
 \qquad
 \sum_D m_D^2\lesssim TR^\gamma\asymp T^2/B .
 \tag{2}
$$
The star denotes the unit residues. We also use the
[dual fourth moment](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
and convexity in the form
$$
 \sum_{j\bmod D}^{*}|A_D(j/D)|^4\lesssim m_D^4 h^2/D.
 \tag{3}
$$

## 2. Removing crowded sampling points

Let $L=\lceil R^2/\delta\rceil\asymp R^4/X$. Partition the circle
into $L$ equal half-open intervals. We sample at $j/D$ for
$D\in\mathcal D_0$ and reduced $j$. Every such point is distinct,
since the fractions are reduced. Call an interval crowded if it
contains more than $C_0 BX/R^2$ points, with a sufficiently large
fixed constant $C_0$.

Fix one point $j/D$ in such an interval. Each other point $j'/E$
there gives
$$
 u=E-D,\qquad v=Ej-Dj',\qquad
 |u|\ll B,\quad |v|\ll X,\quad v\equiv uj\bmod D .
$$
The representatives are in $[0,1)$, so there is no wrap inside an
interval. The map to $(u,v)$ is injective. These are points in a
fixed box of the scaled lattice
$$
 \Lambda=\{(u/B,v/X):u,v\in\mathbb Z,\ v\equiv uj\bmod D\},
 \qquad \operatorname{covol}(\Lambda)=D/(BX).
$$
If the shortest nonzero length is $\lambda$, the point count is
$O(1+1/\lambda+BX/D)$. Indeed the lines parallel to a shortest
vector have spacing $\operatorname{covol}(\Lambda)/\lambda$ and
each line contributes $O(1+1/\lambda)$ points. If the box contains
a nonzero point then $\lambda=O(1)$, which gives the displayed
estimate. This is also the
[short-relation argument](smallest-v20.md#1-a-large-local-multiplicity-forces-a-short-relation).

As $BX/D\asymp Xh\gg H\to\infty$, a crowded interval forces
$\lambda\ll D/(BX)$. Reverse the sign of a shortest vector if needed.
It gives integers $q,m$ satisfying
$$
 1\le q\ll D/X,\qquad 0<|m|\ll D/B,\qquad qj\equiv m\bmod D .
$$
Neither coordinate can vanish since the two bounds are $o(D)$ and
$j$ is a unit. For fixed $q$, only multiples of $(q,D)$ occur as
$m$, with precisely $(q,D)$ preimages on the full grid. The
nonzero restriction on $m$ therefore gives $O(D/B)$ choices of
$j$ for that $q$. There are $O(D^2/(BX))$ bad numerators per $D$.

By (3) the energy lost to crowded intervals is at most
$$
 \lesssim \sum_D \frac{D}{\sqrt{BX}}\,\frac{m_D^2h}{\sqrt D}
 \lesssim Th\,\frac{R^\gamma}{\sqrt{Xh}}
 \ll Th\, R^{1/2-\beta+o(1)} .
 \tag{4}
$$
This is a power saving. The good labels left in the other intervals
still have total energy $\gg Th/(\log R)^2$.

## 3. One periodic function for all source grids

Take $0\le\psi\le1$ smooth, nonzero and supported in a compact
subinterval of $(a,b)$. Define
$$
 \Psi_\delta(x)=\sum_{n\in\mathbb Z}\psi((x-n)/\delta),\quad
 F(\theta)=\sum_{E\in\mathcal D_0}m_E\Psi_\delta(E\theta),\quad
 F_0=\delta\left(\int_{\mathbb R}\psi\right)\sum_{E\in\mathcal D_0}m_E .
$$
In particular $E=D$ stays in the function. Its term vanishes at every
sample $j/D$ for large $R$. Any nonzero summand at such a sample
gives a unique integer $n$ with $g=Ej-Dn\in[aX,bX]$, since
$D/R^2=1+O(h)$ and the support is strictly inside $(a,b)$.

Write $G=F-F_0$. We claim, with normalized Lebesgue measure on the circle,
$$
 \int |G|^2+L^{-2}\int |G'|^2\lesssim \delta T^2/B.
 \tag{5}
$$
Indeed $G$ has the absolutely convergent Fourier series
$$
 \sum_{E\in\mathcal D_0}\sum_{t\in\mathbb Z,\ t\ne0}
  m_E\,\delta\widehat\psi(\delta t)\,e(tE\theta).
$$
The derivative series converges absolutely as well. For nonzero
frequency $n=tE$ there are at most $\tau_0(|n|)$ representations,
where $\tau_0$ counts divisors. Apply Cauchy within each such fiber,
then continuous Parseval. Since $|tE|/L\ll\delta |t|$, the left
side of (5) is at most a constant times
$$
 \sum_E m_E^2\sum_{t\ne0}
 \tau_0(|tE|)\,\delta^2(1+\delta^2 t^2)|\widehat\psi(\delta t)|^2 .
$$
For any small $\varepsilon>0$ use
$\tau_0(|tE|)\ll_\varepsilon (R^2/\delta)^\varepsilon
(1+\delta|t|)^\varepsilon$. Rapid decay and $R^2/\delta\le R^3$
bound the inner sum by $O_\varepsilon(R^{3\varepsilon}\delta)$,
proving (5) by (2). No congruence between two product frequencies
is used.

For any interval $I$ of length $1/L$, any $x\in I$ and each $y\in I$,
the fundamental theorem of calculus and Cauchy give
$$
 |G(x)|^2\le 2|G(y)|^2+\frac2L\int_I |G'|^2 .
$$
Average in $y$ and sum over the good samples. There are at most
$C_0 BX/R^2$ good samples per interval. Consequently
$$
 \sum_{\rm good}|G(j/D)|^2
 \ll \frac{BX}{R^2}L\left(\int |G|^2+L^{-2}\int |G'|^2\right)
 \lesssim X T^2 .
 \tag{6}
$$

## 4. Recovering the weighted count

All weights are nonnegative. Restrict the weighted count of §6 of
[the two-square proof](completion-barrier-v21.md) to good samples and consider its value
$$
 \sum_{\rm good} D|A_D(j/D)|^2 F(j/D).
$$
The constant part is $\gg X h T^2/(\log R)^4$ by (2) and (4).
For the error, apply Cauchy using (3) and (6). We obtain
$$
 \begin{aligned}
 \left|\sum_{\rm good} D|A_D(j/D)|^2G(j/D)\right|
 &\lesssim R h\left(\sum_{\mathcal D_0} m_D^4\right)^{1/2}
             \sqrt X\,T\\
 &\lesssim R^{1+\mu}h\,(T R^{3\gamma})^{1/2}\sqrt X\,T .
 \end{aligned}
$$
Here $\sum_{\mathcal D_0} m_D^4\le R^{2\gamma+2\mu}\sum_Dm_D^2$.
Since $R^{3\gamma/2}/\sqrt T\asymp h$, the ratio to $XhT^2$
is $\lesssim R^\mu\sqrt{hB/X}\ll R^{\mu+1/2-\beta+o(1)}$.
This also saves a power. Positivity permits reinstating all samples
for this lower bound.

The removal of nonunits and noncoprime pairs in §6 of the same
proof uses only $R\le X\le R/h$. By the completion estimate there,
the removed weight is
$$
 \lesssim R^{\gamma+\mu}
 \left((XB/z)Th+(B+X)TR^\gamma\right)=o(XhT^2/(\log R)^4).
$$
Removing the partner weight $m_E\le R^{\gamma+\mu}$ now gives
$\mathcal B_1^{\rm act}\gg XBTh/(R^\mu(\log R)^4)$.
Take $\mu$ arbitrarily small. The enlarged square supplies the upper
bound, and the same argument with negative gaps gives the second
square. This completes (1).

In particular the normalized bound from the two separate squares
has size $(X/T)R^{o(1)}$ throughout the range. Any improvement in
the exponent from these scales will need a step that uses more
than the sizes of these two squares.
