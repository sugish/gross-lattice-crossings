# The absolute contribution from nearby fractions

Use the [distinct-minor reduction](diagonal-v20.md) with its fixed local
box, smooth test and parity. This note extends the
[smallest-gap estimate](smallest-v20.md) to **every** fixed
$0<\beta\le6/7$. It also enlarges the arc. In the notation below, the
estimate saves a power whenever $Y/H$ tends to zero by a power.
For $\beta>1/2$ this still leaves part of the signed problem.

## 1. Statement

Write
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=U^2,\quad
 T=H^2U,\quad N=RB,\quad Q=BH^\tau
$$
with $\tau$ as in the reduction. A block $C$ has odd minor
$D=\det C=R^2+O(B)$, content one and eigenvalues comparable to $R$.
Let $\mathcal D$ be the set of distinct occurring minors,
$m_D$ their multiplicities and $W=\min(T,B)$. By
[the elementary second moment](diagonal-v20.md#1-parameters-and-coefficients),
$$
 |\mathcal D|\ll W,\qquad T_2=\sum_D m_D^2\lesssim T+H^4\asymp T^2/W.
 \tag{1}
$$
Here $\lesssim$ allows $R^{o(1)}$. The label $l=(D,d,j)$ has $D\in\mathcal D$,
$d\mid D$, $d>Q$, $0\le j<d$ and $(j,d)=1$. Set $\theta_l=j/d$ and
$$
 f_l=\frac{1}{m_D}\sum_{\det C=D}|A_C(j/d)|.
$$
This takes absolute values after summing inside a single block. It
majorizes $|A_D(j/d)|/m_D$. For $0<Y=o(R)$ set $A=Y/R$ and let
$\|\cdot\|$ denote circular distance to zero.

**Proposition.** Uniformly in the local interval, the following sum
over ordered pairs satisfies
$$
 \begin{aligned}
 S_{\rm abs}(Y)&=
 \sum_{\substack{l,l':\ D\ne D'\\0<\|\theta_l-\theta_{l'}\|\le Y/R^3}}
 m_D m_{D'} f_l f_{l'}\\
 &\lesssim h T_2\sqrt{W A\{1+W(h+A)\}},\\
 \frac{S_{\rm abs}(Y)}{(Th)^2}
 &\lesssim
 \sqrt{\frac YH\left(1+\frac YH+\frac1{Wh}\right)} .
 \end{aligned}
 \tag{2}
$$
Indeed $Wh=\min(Th,H^2)\asymp\min(R^{3-7\beta/2},R^{2-2\beta})$.
Thus one can take $Y=R^\eta$ for any $0\le\eta<1-\beta$. The
argument allows nonsquarefree $D$, all the indicated divisors $d$ and
repeated blocks at one minor. In particular, it requires no bound
for the maximum of the $m_D$.

## 2. The coefficient fourth moment on the full grid

We use the [dual additive energy estimate](dual-energy-v21.md) for
the index-$k$ sublattice below. Its role here is to show that
$$
 \sum_{d\mid D,\ d>Q}\ \sum_{j\bmod d}^{*}|A_C(j/d)|^4
 \lesssim h^2/D .
 \tag{3}
$$
The factor $D$ in place of $d$ permits a single neighbor count on
the full grid, even for a proper divisor.

Indeed fix $d\mid D$ with $d>Q$ and put $k=D/d$. The
[estimate at a single divisor](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
is
$$
 \sum_{j\bmod d}^{*}|A_C(j/d)|^4\lesssim h^2/(dk).
 \tag{4}
$$
The gain $1/k$ comes from counting quartets in the dual sublattice
of index $k$. The four-term congruence there forces an integer equality
between sums of norms, without requiring the individual norms to be
equal or $k$ to be invertible modulo $d$. Since $dk=D$, summing the
divisors proves (3). By convexity,
$$
 \sum_{l:\,\text{minor }D} f_l^4\lesssim h^2/D .
 \tag{5}
$$

## 3. Counting two short relations at once

Split the minor differences into dyadic ranges
$X\le|D'-D|<2X$ with $1\le X\ll B$. For fixed $D$ let
$\mathcal K_D$ be the set of corresponding nonzero integers
$x=D'-D$. Thus $|\mathcal K_D|\ll W$. A label on the $D$ grid
has the form $J/D$ with $J=(D/d)j$. Each $J\bmod D$ occurs at most
once by reduction. If $D'$ supplies a neighbor, its grid supplies at
most one because $2D'Y/R^3=o(1)$. Subtracting the integer $D\theta_l$
from $D'\theta_l$ shows that
$$
 xJ\equiv m\bmod D,\qquad 0<|m|\le M=cDA
 \tag{6}
$$
for a fixed sufficiently large constant $c$. The strict lower bound
follows from $0<|x|\ll B<d$ for large $R$ and $(j,d)=1$. Let
$I_x(J)$ be the indicator of (6) on the full grid. The excluded zero
is important even when extending the sum to the whole grid.

For $x,y\in\mathcal K_D$ write $g=(|x|,|y|)$ and $r=(g,D)$. Then
$$
 \sum_{J\bmod D} I_x(J) I_y(J)
 \ll \frac{M g}{X}+X A + M A .
 \tag{7}
$$
To see this, write $xJ\equiv m$, $yJ\equiv n$ modulo $D$. Both
$m,n$ are divisible by $r$. Set $m_1=m/r$, $n_1=n/r$ and $E=D/r$.
Since $(g/r,E)=1$ we get the integer equation
$$
 (x/g)n_1-(y/g)m_1=z E,\qquad |z|\ll XA/g.
 \tag{8}
$$
For each admissible pair $m_1,n_1$ the congruences determine $J$
modulo $E$, hence allow $r$ lifts, by $(x/r,y/r,E)=1$.

For $z=0$, $m_1$ is a **nonzero** multiple of $x/g$. The number
of possibilities is $O(Mg/(rX))$ and $n_1$ is then determined.
For $z\ne0$, there are $O(XA/g)$ choices for $z$. For each,
$m_1$ is fixed modulo $|x|/g$ and there are
$O(1+Mg/(rX))$ possibilities. Including the lifts gives
$O(Mg/X+(XA/g)(r+Mg/X))$, proving (7) because $r\le g$.
This includes $x=\pm y$ and does not assume $(D,xy)=1$.

For fixed $x$ the sum of $(|x|,|y|)$ over the distinct integers $y$
of this dyadic range is $\lesssim X$. Indeed each divisor $b$ of
$|x|$ has $O(X/b)$ nonzero multiples there. Also $X/D\ll h$.
Thus (7) gives the uniform row estimate
$$
 \frac1D\sum_{y\in\mathcal K_D}\sum_{J\bmod D} I_x(J) I_y(J)
 \lesssim A\{1+W(h+A)\}.
 \tag{9}
$$
Here only the term $z=0$ uses the full integer interval. The
contribution of nonzero $z$ retains the bound $W$ for the number
of **actual** minors, which is essential when $T<B$.

## 4. Combining the two moments

The weighted degree on the dyadic piece is at most
$K_D(J)=\sum_{x\in\mathcal K_D}m_{D+x}I_x(J)$. By Cauchy–Schwarz,
$$
 K_D(J)^2 \le
 \Big(\sum_{x\in\mathcal K_D}m_{D+x}^2 I_x(J)\Big)
 \Big(\sum_{y\in\mathcal K_D}I_y(J)\Big).
$$
From (9) and (1) we obtain
$$
 \sum_{D\in\mathcal D}\frac1D\sum_{J\bmod D}K_D(J)^2
 \lesssim W T_2 A\{1+W(h+A)\}.
 \tag{10}
$$
The relations are symmetric. Bounding $2f_l f_{l'}$ by $f_l^2+f_{l'}^2$
therefore bounds the dyadic piece of $S_{\rm abs}(Y)$ by
$$
 \sum_l m_D f_l^2 K_D(J)
 \le
 \left(\sum_l D m_D^2 f_l^4\right)^{1/2}
 \left(\sum_D\frac1D\sum_{J\bmod D}K_D(J)^2\right)^{1/2}.
$$
Apply (5) and (10), then sum the logarithmically many pieces. This
proves (2).

## 5. Some exclusions on the whole arc

Here take $Y=1/(8h)$, $1/2\le\beta\le6/7$ and put
$L=Wh=\min(Th,H^2)$. Thus $A\asymp H^{-1}$ and $h\ll A$.

**A restriction on the minors.** Impose any symmetric relation on
distinct $D,D'$ with at most $K$ possible partners per minor. In
(9), $W$ may be replaced by $K$. In (10) we can also replace the
outer $W$ by $K$, since each $m_{D'}^2$ occurs in the sum over
allowed partners of at most $K$ minors $D$. Thus the restricted
contribution, divided by $(Th)^2$, is
$$
 \lesssim \frac{1}{L}\sqrt{\frac KH\left(1+\frac KH\right)}.
 \tag{11}
$$
In particular this saves a power for $K\ll R^{-\varepsilon}HL$
with any fixed $\varepsilon>0$, as $L\gtrsim1$. This enlarges the
[degree allowance](sparse-v20.md#1-a-degree-bound) by a factor $H$.
One can discard, for example, the union of the two restrictions
$$
 0<|D-D'|\le R^{-\varepsilon}HL,\qquad
 (D,D')\ge R^{\varepsilon}B/(HL).
$$
For the second, each common divisor $b$ divides the nonzero difference
of size $O(B)$, leaving $O(B/b)$ choices, and $D$ has only
$R^{o(1)}$ divisors.

**A restriction on the blocks.** Alternatively, impose a symmetric
relation on individual blocks $C,C'$ of distinct minors, and let
$n_{C,E}$ count the partners of $C$ of minor $E$. Suppose that
$\sum_E n_{C,E}^2\lesssim K$ for every block $C$. This also bounds
the number of distinct partner minors by $\lesssim K$. Then the
absolute contribution, using $|A_C|$ and $|A_{C'}|$ separately, is
$$
 \lesssim Th\sqrt{\frac KH\left(1+\frac KH\right)}.
 \tag{12}
$$
Indeed for each $C$ replace $m_{D+x}$ in the degree calculation by
$n_{C,D+x}$ and restrict the shifts to its support. By (9) the squared
degree averaged over its grid is $\lesssim (K/H)(1+K/H)$. Sum over
$O(T)$ source blocks. The other squared factor in the last Cauchy
inequality of §4 is now $\lesssim T h^2$ by (3), since each label is
attached to an individual block. This proves (12).

The following sufficient ranges for a power saving relative to
$(Th)^2$ follow from (12). The first two extend the
[shared-diagonal estimates](shared-v20.md).

| Restriction on the partner block | $K$ | Sufficient range here |
| --- | --- | --- |
| A common diagonal entry | $HU$ | $1/2\le\beta<2/3$ |
| Identical diagonal pair up to order | $U$ | $1/2\le\beta<3/4$ |
| Identical absolute off-diagonal entry | $H^2$ | $1/2\le\beta<4/5$ |

For the first row, split the partners into at most four lists, each
with one fixed diagonal $a$. The squared multiplicities in each list
count pairs satisfying
$(u'-u'')(u'+u'')=a(b'-b'')$. The nonzero right sides cost
$\lesssim H^2$ by the divisor bound, and zero costs $O(HU)$.
Cauchy over the lists proves the assertion. For the second row the
multiplicity is bounded by four. For the third, fixing $|u'|$ and $E$
fixes $a'b'=E+(u')^2$, costing only a divisor bound per minor and
$O(H^2)$ total blocks. In each row $K/H\ge1$ and $K/(HTh)$ has
respective exponent $-2+3\beta$, $-3+4\beta$ or $-2+5\beta/2$.
These are exclusions only. They leave pairs with no shared entries.

## 6. Range and comparison

For $Y=1/(8h)$ the arc equals the full cutoff $1/(8N)$ of
[the signed correlation](diagonal-v20.md#6-what-remains). In that
case $Y/H\asymp R^{2\beta-1}$. Thus (2) handles the full arc by
absolute values for $\beta<1/2$. It does not improve the known
[full return range](return-haar-v19.md) $\beta<4/7$.
For $1/2<\beta<6/7$ it permits dropping all terms up to
$R^{-3+\eta}$ for any fixed $0\le\eta<1-\beta$, even in the
aggregate over intervals. Cancellation on the larger scales is
still needed. At $\beta=6/7$ the formula in (2) also saves a power
for $\eta<1/7$ in this part alone, since $Th\asymp1$. The
[diagonal contribution](endpoint-v20.md) then no longer saves a power.

[Baker, Munsch and Shparlinski, Theorem 1.1 and §3.1](https://arxiv.org/pdf/2103.12659#page=6)
use additive energies of a sequence of moduli in a large sieve bound.
[Baier, Corrigan, Lynch and Zhao, Theorem 5 and §5](https://arxiv.org/pdf/2611.38704#page=2)
estimate clusters for square denominators. Here the additive energy
in (3) concerns the dual vectors of each individual block. We use a
second moment of the local degree in place of a maximum over the
centers of arcs. Neither comparison is a priority claim.

## 7. Formal scope

[NearRelations](../../lean/GrossCrossings/Directional/NearRelations.lean)
checks the finite count underlying (7). Write $D=rE$ and
$(x,y)=rs(p,q)$, with $p>0$ after a possible sign change,
$(p,q)=(E,s)=1$. For integer bounds $M_1$ on the absolute residues
after dividing by $r$, take $Z=\lfloor(p+|q|)M_1/E\rfloor$.
The theorem bounds the number of admissible $J$ multiplied by $p$
by $r(2M_1+2Z(2M_1+p))$. It removes the slot belonging to zero
residue at zero cross difference. In (7) take $M_1=\lfloor M/r\rfloor$.

[NearMoments](../../lean/GrossCrossings/Directional/NearMoments.lean)
proves the weighted degree estimate from a row bound for intersections
and the final finite edge inequality in §4. The Fourier input, summation
over divisors and asymptotic estimates above use paper arguments.
