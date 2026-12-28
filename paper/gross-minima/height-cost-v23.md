# Height of the surviving fractions and the cost of dropping signs

Keep the [block family, test, parity and reduced labels](diagonal-v20.md#1-parameters-and-coefficients).
Write
$$
 4/7\le\beta\le6/7,\qquad h\asymp R^{-\beta},\quad H=Rh,\quad
 U^2=B=RH,\quad T=H^2U,\quad N=RB,\quad \Delta=1/(8N).
$$
A block $C$ has minor $D=R^2+O(B)$ and occurs with its prescribed
parity and primitivity. Retain $\theta=j/d$ in lowest terms, with
$d\mid D$ and $d>Q=BH^\tau$, $0<\tau<1/3$. Use the same conventions
for a second block of minor $E$. Set
$$
 V=\min(B,T),\quad \gamma=\max(1-3\beta/2,0),\quad
 Z=R/H^2,\quad Q_*=\sqrt{BH}=H\sqrt R.
$$
Thus $T/V\asymp R^\gamma$. Use $\lesssim$ for estimates allowing
$R^{o(1)}$. Following the [short-arc argument](deep-arcs-v22.md), put
$$
 W(\theta)=\min_{q\ge1,\ c\in\mathbb Z}\max(q,BH|q\theta-c|).
$$
Dirichlet approximation, or pigeonholing $0,\theta,\ldots,
\lfloor Q_*\rfloor\theta$ on the circle, gives $W\le Q_*$.

## 1. Results

We give estimates in two conventions. In the **grouped** convention
a label $l=(D,\theta)$ uses $A_l=A_D(\theta)=\sum_{\det C=D}A_C(\theta)$.
In the **individual** convention a label $l=(C,\theta)$ uses
$A_l=A_C(\theta)$. Put
$$
 c_l=R\,e(n_0\theta_l) A_l,\qquad e(x)=\exp(2\pi i x).
$$
The factor $R$ on each side makes the comparison scale for the
[signed sum (8)](diagonal-v20.md#6-what-remains) equal to $T^2H^2$.
In either convention let
$$
 S(Y)=\sum_{\substack{D\ne E,\ 0<\|\theta_l-\theta_{l'}\|\le\Delta\\
              \min(W(\theta_l),W(\theta_{l'}))\le Y}}
      |c_l c_{l'}|.
$$
Both orders count. A restriction by height commutes with grouping.

**Theorem 1.** For $1\le Y\le Q_*$, writing $y=Y/Q_*$, we have
$$
 \frac{S(Y)}{T^2R}
 \lesssim
 \min\left\{ y,\ \frac VT,\ \frac VT y^2 + \frac{Y Z}{B}\right\}
 +\sqrt{\frac H V}
 \tag{HC1}
$$
in the grouped convention. The individual bound is
$$
 \frac{S(Y)}{T^2R}
 \lesssim
 \min\left\{ y,\ y^2+\frac{Y Z}{B}\right\}
 +\sqrt{\frac H V}.
 \tag{HC2}
$$

In particular the grouped sum saves a power against $T^2H^2$
for $Y\le R^{a(\beta)-\epsilon}$, with any fixed $\epsilon>0$, where
$$
 a(\beta)=
 \begin{cases}
  5/2-11\beta/4 & 4/7\le\beta\le 2/3,\\
  4-5\beta & 2/3\le\beta<5/7.
 \end{cases}
 \tag{HC3}
$$
Both cutoffs exceed the exponent $3(1-\beta)/2$ of (DA1) in this
range. At $\beta=3/5$ this allows $Y=R^{17/20-\epsilon}$,
equivalently $H^{17/8-\epsilon'}$ with a changed loss.
The individual bound then permits $Y=R^{4/5-\epsilon}$.
To apply a deletion **before** a subsequent estimate, use (HC1)
when the deleted terms are a union of whole grouped label pairs.
For restrictions depending on individual representatives use (HC2).

At $Y=Q_*$, (HC1) recovers the order of
[the completion estimate (C2)](complete-sums-v21.md#1-result)
for $\beta\le2/3$. At $\beta=3/5$, the full triangle costs at most
$T^2 R\cdot R^{-1/10+o(1)}$ after grouping. The target is a power
saving against $T^2 R\cdot R^{-1/5}$. The height restriction is new
relative to that estimate. We do not obtain further cancellation of
the signed products on the surviving part of the triangle.

**Theorem 2.** Suppose the box has positive volume and $\phi$ is
nonnegative and not identically zero. Fix any $\delta>0$. Retain
only labels with $W>Q_*R^{-\delta}$ on **both** sides. Write
$\xi=\|\theta_l-\theta_{l'}\|$ and
$$
 P_{\rm top}=\sum_{\substack{D\ne E\\0<\xi\le\Delta}}
       (1-\xi/\Delta)\big(\Re(c_l\overline{c_{l'}})\big)_+ .
$$
Uniformly in the integer centre $n_0$ we have
$$
 \begin{array}{ll}
 T^2R\ \lesssim P_{\rm top}\lesssim T^2R
     &\text{individual},\\
 T^2R\,R^{-3\gamma}\ \lesssim P_{\rm top}\lesssim T^2R\,R^{-\gamma}
     &\text{grouped}.
 \end{array} \tag{HC4}
$$
Hence taking positive parts after grouping cannot give a power
saving at or above $\beta=8/13$, since $2\beta-1-3\gamma\ge0$.
At $\beta=3/5$ this lower bound leaves the grouped question open.
The [earlier positive-part result](absolute-v21.md#1-a-sharp-threshold-for-taking-positive-parts)
for $\beta\ge2/3$ additionally enforces coprimality and full
denominators. Our statement emphasizes height and allows all
retained denominators. Neither lower bound applies to the signed sum.

## 2. Partner counting on the full numerator grid

Let $m_E$ be the number of blocks of minor $E$. Use weights
$\nu_E=1$ for each occurring minor in the grouped convention and
$\nu_E=m_E$ in the individual convention. Write $V_0=V$ in the
first case and $V_0=T$ in the second. The
[multiplicity bounds](diagonal-v20.md#1-parameters-and-coefficients)
give
$$
 \sum_E\nu_E\ll V_0,\qquad
 \sum_E\nu_E^2\lesssim V_0^2/V,\qquad
 \sum_E m_E^2\lesssim T^2/V.
$$
For a fixed source minor $D$ write $\theta=J/D$ on the full grid.
Each partner minor gives at most one partner fraction there, since
$2E\Delta<1$. Its presence requires
$\|(E-D)J/D\|\le E\Delta\ll1/H$.
Take $K=\lfloor cH\rfloor$ with $c>0$ sufficiently small. A
constant times the following sum bounds the number of partners:
$$
 L_D(J)=\sum_{E\ne D}\nu_E
    \left|K^{-1}\sum_{t=0}^{K-1}e(t(E-D)J/D)\right|^2 .
$$
The [centred Fejér argument](joint-phase-v21.md#2-centered-partner-count)
takes a particularly simple form on this grid. Its constant term
is $K^{-1}\sum_{E\ne D}\nu_E\ll V_0/H$. The remaining part $L_D^\circ$
satisfies
$$
 \frac1D\sum_{J\bmod D}|L_D^\circ(J)|^2
       \lesssim \frac1H\sum_E\nu_E^2
       \lesssim \frac{V_0^2}{HV}. \tag{HC5}
$$
Indeed all nonzero frequencies $t(E-D)$ have size
$O(HB)=o(D)$ for $\beta>1/2$. Thus equality modulo $D$ implies
equality in the integers. They have divisor multiplicity, and
each summand of the coefficient has size $\ll\nu_E/H$.
Use Cauchy for the factorizations and then orthogonality.

For the source grid write $a_D(J)=|R A_D(J/D)|^2$ after grouping,
or $\sum_{\det C=D}|R A_C(J/D)|^2$ before grouping, in both cases
setting the value to zero at discarded fractions. By the
[full-grid fourth moment (3)](near-v21.md#2-the-coefficient-fourth-moment-on-the-full-grid)
and the triangle inequality,
$$
 \left(\sum_J a_D(J)^2\right)^{1/2}\lesssim
  \begin{cases} Hm_D^2 &\text{grouped},\\ Hm_D &\text{individual}.
  \end{cases} \tag{HC6}
$$
For a matched pair, the other endpoint satisfies
$W(\theta')\le (1+BH\Delta)W(\theta)$ by taking the same $q$,
with an integer translate for the circular distance.
Apply $2|xy|\le |x|^2+|y|^2$ and exchange the endpoints.
With $\mathcal E(Y)=\sum_{D,J:W(J/D)\le Y}a_D(J)$, this gives
$$
 S(Y)\lesssim \frac{V_0}H\mathcal E(2Y)
                  +T^2 R\sqrt{H/V}. \tag{HC7}
$$
In fact (HC5) and (HC6) bound the error by
$RH(V_0/\sqrt{HV})$ times $T^2/V$ or $T$, respectively.

## 3. Two height estimates for the energy

First, the total energy in either convention is $\lesssim TRH$
by [the grouped diagonal formula](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal)
or [the single-block bound](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction).
For a retained $J$ with $W\le2Y$, there exist
$1\le q\le2Y$ and $c\in\mathbb Z$ such that
$0<|qJ-cD|\le 2YD/(BH)$. The zero case is impossible since the
reduced denominator exceeds $Q\gg Q_*$. For each $q$, the possible
nonzero right sides are multiples of $(q,D)$, each with $(q,D)$
preimages. Thus at most $O(Dy^2)$ indices qualify.
By (HC6) and Cauchy we obtain
$$
 \mathcal E(2Y)\lesssim TRH\min\{1,(T/V_0)y\}. \tag{HC8}
$$

For a quadratic dependence on $y$ we use the
[inverse-numerator completion](complete-sums-v21.md#2-the-two-inputs-about-individual-coefficients).
Take $D=kd$ and a dyadic range $k\asymp K_1$. The Poisson
representation for a unit $j\bmod d$ reads
$$
 |A_D(j/d)|=d^{-1/2}\left|\sum_i b_i e_d(-M_i\overline{2j})\right|,
 \qquad e_d(t)=e(t/d).
$$
For individual coefficients sum only the terms $i$ from one
block at a time. Use the truncation at $h^{-1/2}R^\eta$ with
arbitrarily small $\eta>0$ from (C4), suppressing errors smaller
than any fixed inverse power. Set $b_i^+=|b_i|$. With outer sums
over the occurring $D,k$ and, in the individual case, also over
the separate blocks of $D$, (C4) gives
$$
 \sum_{\rm outer}\sum_{M_i\equiv M_{i'}\ (d)} b_i^+b_{i'}^+
 \lesssim Th R^{2\eta},\qquad
 \sum_{\rm outer}\left(\sum_i b_i^+\right)^2
 \lesssim (T^2/V_0) R^{4\eta}/K_1 . \tag{HC9}
$$
In the individual case the first sum only discards nonnegative
terms, and the second uses the single-block estimate
$\sum_i b_i^+\ll R^{2\eta}/\sqrt{K_1}$ and the divisor bound.
These inputs extend to $\beta=6/7$ as well. The collision argument
[in (F2)](folded-v21.md#2-the-two-integer-coordinates) requires
$\gamma<\theta<\beta/2$ and $\beta/2+\eta<1-\theta$ there,
and the lattice count uses $k\ll h^{-1}$.

If $W(j/d)\le2Y$ then
$$
 1\le q\le 2Y,\qquad 0<|s|=|qj-cd|\ll Y Z/K_1,\qquad
 s\bar j\equiv q\bmod d . \tag{HC10}
$$
Indeed $d/(BH)\asymp Z/k$. After taking the square we may count
every such $q,s$ and allow all residues $u\bmod d$ with $su\equiv q$,
using the squared polynomial in $u$ even away from units.
For $c_0=\overline 2(M_i-M_{i'})\bmod d$, orthogonality gives
$$
 \sum_{su\equiv q\ (d)} e_d(-c_0u)
 =\sum_{st\equiv c_0\ (d)} e_d(-tq),
$$
where both sums use one complete residue system. No inverse of
$s$ is taken. Put $S_0\asymp YZ/K_1$ for the upper bound in (HC10).
The term $t=0$ costs $O(Y S_0)$ and requires equal frequencies.
On each dyadic range $J_0\le |t|<2J_0$ of nonzero centred residues
the product $st$ is a nonzero integer in one residue class, giving
$\lesssim 1+S_0 J_0/d$ choices of $s,t$. Summing over $q$ costs
$O(\min(Y,d/J_0))$ for each. Thus all nonzero frequencies cost
$\lesssim Y+S_0$ for each label pair, even if $c_0=0$.

Multiply by $R^2/d\asymp K_1$ and apply (HC9). After summing
dyadic shells and letting $\eta$ be arbitrarily small,
$$
 \mathcal E(2Y)
 \lesssim T h Y^2 Z+(T^2/V_0)Y Z
 = TRH\left(y^2+\frac{T}{V_0}\frac{YZ}{B}\right). \tag{HC11}
$$
Here $Z\gg1$ and $Q_*^2 Z=R^2$. Equations (HC7), (HC8) and
(HC11) prove (HC1) and (HC2). Relative to $T^2H^2$, the two
terms in (HC11) after (HC7) require respectively, with $Y=R^a$,
$$
 a<2-2\beta+\gamma/2,\qquad a<4-5\beta
$$
in the grouped case. The error $Z\sqrt{H/V}$ has exponent
$2\beta-3/2$ for $\beta\le2/3$ and $11\beta/4-2$ above. It saves
a power throughout (HC3), proving that assertion.

## 4. Large positive mass at the top

The following proof localizes the
[frequency partition argument](absolute-v21.md#4-a-lower-bound-in-each-frequency-partition)
in height. Retain minors with $m_D\le M_0=R^{\gamma+\mu}$,
where $\mu>0$ is arbitrarily small and $2\mu<\delta$.
This loses $\lesssim T R^{-\mu}$ blocks by the second moment.
There are $\asymp T$ blocks before the cut by the
[primitive count](diagonal-v20.md#3-the-constant-and-very-small-denominators).
For either convention the energy of the remaining labels is
$\gg TRH$. Indeed on the full grid the identical vectors in
each block alone give $\gg RH$ per block by orthogonality and
nonnegativity. In the grouped convention all cross terms of
the spatial collision count are nonnegative. The
[low-denominator estimate](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal)
costs $o(TRH)$ even if summed over all minors and with the individual
upper bound enlarged by Cauchy within each minor.

Now remove $W\le Q_*R^{-\delta}$. In the individual convention
(HC8) shows a power saving for the removed energy. In the grouped
convention use (HC8) when $\gamma=0$. For $\gamma>0$, (HC11) gives
the same conclusion because
$$
 R^\gamma Q_* Z/B \asymp R^{(\beta-1)/2}.
$$
This leaves a set $\mathcal L$ of top labels with
$\sum_{\mathcal L}|c_l|^2\gg TRH$. By the same fourth moment as
in (HC6),
$$
 \sum_{\mathcal L}|c_l|^4\lesssim T H^2 M_0^3
$$
after grouping, and the factor $M_0^3$ can be omitted for individual
coefficients. By interpolation,
$(\sum_{\mathcal L}|c_l|)^2\ge
(\sum_{\mathcal L}|c_l|^2)^3/\sum_{\mathcal L}|c_l|^4$.

Partition the circle into $\lceil 2/\Delta\rceil$ equal cells.
Inside each cell write $v_l=(\Re c_l,\Im c_l)$ and form the
positive semidefinite matrix $M=\sum_{v_l\ne0}v_l v_l^t/|v_l|$.
Then the sum of $|\Re(c_l\overline{c_{l'}})|$ over the cell is at
least $\mathrm{tr}(M^2)\ge(\sum |c_l|)^2/2$, while the signed sum
is nonnegative. Thus the positive part costs at least a quarter
of the squared mass in each cell. By Cauchy over cells this gives
a lower bound $\gg\Delta(\sum_{\mathcal L}|c_l|)^2$ before imposing
$D\ne E$. The triangular weight is at least $1/2$ there.
The lower bound is $\gtrsim T^2 R/M_0^3$ in the grouped case and
$\gtrsim T^2 R$ individually.

Two labels of one minor in a cell must have identical fractions
as $D\Delta=o(1)$. Hence equal minors cost $\lesssim TRH$ after
grouping. Individually, Cauchy on the blocks of a single minor
and the single-block second moment give an upper bound
$\lesssim (T^2/V)RH$. These are negligible because
$H R^{3\gamma}/T$ and $H/V$ both decay by powers, and $\mu$
can be chosen sufficiently small. Taking $\mu$ arbitrarily small
now proves the lower bounds in (HC4). The upper bounds follow
from (HC1) and (HC2) since $\sqrt{H/V}\ll V/T$.
