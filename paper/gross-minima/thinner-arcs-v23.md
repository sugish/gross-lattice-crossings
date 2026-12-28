# Short approximation errors at large denominators

Here we keep absolute values **at each block**, before summing blocks
with a common minor. The two estimates we use are local. One holds
at every fixed source block and the other at every fixed source
fraction. They give separate cutoffs on the denominator and on the
approximation error.

## 1. Statements

Use the [primitive blocks, parity and smooth test](diagonal-v20.md#1-parameters-and-coefficients).
Put
$$
 4/7\le\beta\le 6/7,\quad h\asymp R^{-\beta},\quad
 H=Rh,\quad U=\sqrt{RH},\quad B=U^2,\quad T=H^2U,\quad
 Z=R/H^2,\quad Q_*=\sqrt{BH}=U\sqrt H .
$$
In particular $H^{7/3}\ll R\ll H^7$. We allow $R^{o(1)}$ in
$\lesssim$. A label is a block $C$ with determinant $D$ and a
fraction $\theta=j/D$ of reduced denominator $>BH^\tau$, with
$0<\tau<1/3$ fixed. A match is an ordered pair of labels with
$D\ne E=\det C'$ and
$0<\|\theta-\theta'\|\le\Delta=1/(8RB)$, using distance modulo one.
For a set of matches write $\mathcal A$ for the sum of
$|R A_C(\theta)|\,|R A_{C'}(\theta')|$. The comparison scale
for [the original sum (8)](diagonal-v20.md#6-what-remains)
is $T^2H^2$, since the extra triangle and phase have modulus at most
one and $R^2(Th)^2=T^2H^2$.

See also [the grouped height estimate (HC1)](height-cost-v23.md#1-results)
and [the inverse-numerator estimate (HC11)](height-cost-v23.md#3-two-height-estimates-for-the-energy)
for a different order of summation.

A witness at a label is a pair of coprime integers $q,c$ with
$q>0$. Write $s=qj-cD$. We use $q\ll Q_*$, so $s\ne0$ by retention.
Given $1\le Q\ll Q_*$ and $1\le S\ll Q_* Z$, put
$$
 Y=\max(H,Q,S/Z),\qquad L_Y=(1+Y/U)(1+\sqrt{Y}/H) .
$$

**Proposition.** For matches with a witness at either endpoint
satisfying $Q\le q<2Q$ and $|s|\le S$, assume $S\ge Q/H$. Then
$$
 \frac{\mathcal A}{T^2}
 \lesssim 1+\frac{hQS+Q+S}{H}\min\{L_Y,Y/Q\}.                  \tag{TA1}
$$
For arbitrary $1\le q\le Q$ the corresponding bound is
$$
 \frac{\mathcal A}{T^2}
 \lesssim 1+\frac{(1+hS)\min\{Q L_Y,Y\}+ S L_Y}{H}.             \tag{TA2}
$$
For $S<Q/H$ one may use the bound at $S=Q/H$.
No uniqueness or minimality of the witness is required.

In particular, if $H\le Q\ll Q_*$ and $S\ll QZ$, then the
right side of (TA1) is $\lesssim(hQS+Q+S)/H$. For a power
saving it suffices that $Q+S+hQS\ll H^{3-\delta}$ for some
fixed $\delta>0$. At $\beta=3/5$ we have $R\asymp H^{5/2}$.
This removes, for example, the band
$$
 q\asymp H^{9/4},\qquad 0<|qj-cD|\le H^{9/4-\delta}
 \qquad(0<\delta<1/2).
$$
Here $Q_*\asymp H^{9/4}$, and the full error bound at this scale
would be of order $H^{11/4}$.

**Corollary for whole arcs.** Set
$W(\theta)=\min_{q\in\mathbb Z_{\ge1},\ c\in\mathbb Z}\max(q,BH|q\theta-c|)$.
If $\min(W(\theta),W(\theta'))\le Y$ with $H\le Y\le H^2$,
take $Q=Y$ and $S\asymp YZ$ with a sufficiently large constant
in (TA2). Indeed $D/(BH)\asymp Z$ and a minimizing pair is coprime.
We obtain
$$
 \frac{\mathcal A}{T^2}
 \lesssim \frac{Y^2}{H^2}+\frac YH+
          \frac{YR}{H^3}(1+Y/U).                              \tag{TA3}
$$
For $4/7\le\beta\le2/3$ one has $R\ll H^3$ and $U\ll H^2$.
At $Y=H^2$ the last term is $R/H+U\ll H^2$. Thus every fixed
cutoff $H^{2-\epsilon}$ with $0<\epsilon<1$ gives a power saving.
For $2/3<\beta<5/7$ one has $U\gg H^2$ and can use
$Y=H^{5-\log_H R-\epsilon}$ for sufficiently small fixed $\epsilon$.
For $\beta\ge5/7$ this whole-arc consequence does not improve the
[previous cutoff](deep-arcs-v22.md#1-two-counts-for-a-partner).
The separate parameters of (TA1) remain available.

## 2. A source estimate by summing inverse residues

For **each** fixed $C$, the sum over labels admitting
$1\le q\le 2Q$, $0<|s|\le S$ satisfies
$$
 \sum_j |R A_C(j/D)|^2\lesssim hQS+Q+S .                       \tag{TA4}
$$
We adapt the [one-sided completion](complete-sums-v21.md#3-a-one-sided-completion)
to the relation $qj\equiv s\bmod D$. For clarity here are all
multiplicity and collision estimates at one block.

Write $D=kd$, $j=kj_0$, $(j_0,d)=1$. For the given labels $s=ks_0$,
so with $w=\overline{j_0}\bmod d$ we have $s_0w\equiv q\bmod d$.
The [dual expansion](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
gives
$$
 |R A_C(j_0/d)|^2
 =\frac{R^2}{d}\left|\sum_{v\in\Lambda} b_v e_d(w n_v)\right|^2 ,
 \quad e_d(x)=e(x/d),\qquad e(x)=\exp(2\pi i x).
$$
Here $\Lambda$ has index $k$, $n_v$ is the inverse-phase label and
$|b_v|\ll_A h(1+\sqrt h\,|v|)^{-A}$ for every $A$.
Truncate at $V=h^{-1/2}R^\eta$ for arbitrarily small fixed $\eta>0$
with $RV^2=o(D)$. The tail is negligible to any power. All losses
$R^{O(\eta)}$ below may be made arbitrarily small. The mass bounds are
$$
 \left(\sum_v|b_v|\right)^2\lesssim 1/k,\qquad
 \sum_{n_v=n_{v'}\bmod d}|b_v b_{v'}|\lesssim h .            \tag{TA5}
$$
Indeed a disk of radius $V$ contains $O(1+V+V^2/k)$ points by slicing
and $k\ll h^{-1}$. Equality of the labels implies equality of the
two integer norms by multiplication by $4k^2$ after canceling the
common unit in the label, as in the dual expansion. Write
$F=\operatorname{adj} C$. Then $x=v-v'$ and $y=v+v'$ satisfy
$x^t F y=0$. Either vector zero costs $O(V^2)$ choices. Otherwise
the rational lines of $x$ and $y$ determine one another. Group
their primitive lengths into dyadic ranges $I,J\ll V$. There are
$O(\min(I^2,J^2))$ line pairs and $O(V^2/(IJ))$ choices of
multiples per pair. This proves (TA5) without an average over minors.

For fixed $k$ enlarge the sum of squares to all residues $w\bmod d$
with multiplicity
$$
 \sum_{0<|s_0|\le S/k}\ \sum_{1\le q\le 2Q}
          {\bf1}_{s_0w\equiv q\bmod d}.
$$
This is an upper bound since the actual labels have distinct inverse
residues. Only now expand the square. For equal labels the total
multiplicity over $w$ is $O(QS/k)$: each $s_0$ permits only multiples
of $(s_0,d)$ among the $q$ and this factor counts the lifts.
For a nonzero label difference $n\bmod d$, finite Fourier inversion
bounds the modulus of its coefficient by
$$
 \ll \sum_{0<|t|\le d/2}\min(Q,d/|t|)
          \#\{0<|s_0|\le S/k:\ t s_0\equiv n\bmod d\}
 \lesssim Q+S/k .
$$
In a range $|t|\asymp L$ the nonzero product takes
$O(1+LS/(kd))$ integer values in the required class, each with
divisor multiplicity. This argument needs no inverse of $s_0$.
Multiply the two bounds by the corresponding masses in (TA5)
and by $R^2/d\asymp k$, then sum over $k\mid D$. This proves (TA4).

## 3. Partner counting at a fixed fraction

For a source label with $Q\le q<2Q$, $|s|\le S$ and $W(\theta)>2H$, the
number of partner labels is
$$
 \lesssim (T/H)\min\{L_Y,Y/Q\}.                             \tag{TA6}
$$
At most one numerator occurs per partner block since $2E\Delta=o(1)$.
Put $E=a'b'-x^2$. As in the [two partner counts](deep-arcs-v22.md#1-two-counts-for-a-partner)
we have
$$
 z=cE+s-nq,\qquad |z+s(E-D)/D|\ll q/H,\qquad |z|\ll Y/H .
$$
Thus each $z$ fixes $E\equiv E_z\bmod q$. The bound $Y/Q$ follows
first for $q\le U$, $q\ll H^2$, by (DA3) and counting $x$ modulo
$q$. We will prove it without either restriction in Section 4.

For the $L_Y$ bound take $q\le U$. For $q>U$ the $Y/Q$ bound
in Section 4 already suffices. Use the actual witness size $Y'=\max(q,|s|/Z)\ll Y$ here.
Since $D/(BH)\sim Z$, the lower bound on $W$ gives $Y'>H$.
Write $Y$ for this actual size in the rest of this paragraph and
in the shell argument below. For $Y=q$ the second bound applied
at this size suffices. Otherwise $Y=|s|/Z$.
For each $z$ the allowed $E$ lie within $O(Bq/Y)$ of
$L_z=D-zD/s$. Group the diagonal pairs by
$$
 \max(q/Y,|a'b'-L_z|/B)\asymp\Omega,\quad q/Y\ll\Omega\ll1 .
$$
Then $x$ is in at most two intervals of total length
$O(Uq/(Y\sqrt\Omega))$. This follows by taking square roots away
from zero and using the square-root bound on the whole interval
when $\Omega\ll q/Y$. We claim
$$
 \sum_{a',b'\ {\rm in\ shell}}\sqrt{(a'b'-E_z,q)}
        \lesssim H^2\Omega+H\sqrt q .
$$
Indeed, for each $a'$ the interval condition on $b'$ has length
$O(H\Omega)$. For $l\mid q$, imposing $a'b'\equiv E_z\bmod l$
gives $O(1+H\Omega(a',l)/l)$ choices. Sum over $a'$ as in
(DA3), then weight by $\sqrt l$ and sum over divisors.
Counting $x$ in its possible square-root classes, the cost per
$z,\Omega$ is therefore at most, up to subpowers,
$$
 (H^2\Omega+H\sqrt q)\left(1+\frac{U}{Y\sqrt\Omega}\right).
$$
Multiply by $O(Y/H)$ possible integers $z$. Since
$\Omega^{-1/2}\ll\sqrt{Y/q}$, the four resulting terms divided by
$T/H=HU$ are bounded by constant multiples of
$Y/U$, $(Y/U)(\sqrt q/H)$, $1$ and $\sqrt Y/H$.
This proves the $L_Y$ bound subject to the second bound.

## 4. Denominators exceeding the edge length

We prove the $Y/Q$ part of (TA6) throughout $Y\ll Q_*$.
Drop the inequality involving $E-D$ and retain the simultaneous
congruences $c(a'b'-x^2)\equiv z-s\bmod q$ for the entire interval
of $z$ of length $O(P)$, $P=Y/H\ge1$. Enlarge the block box to the
product of its integer intervals, dropping parity and primitivity.
By additive orthogonality the zero frequency costs $O(TP/q)$.
For each divisor $d>1$ of $q$ the nonzero frequencies of reduced
denominator $d$ cost at most
$$
 \frac1q\sum_{v\bmod d}^*
  |A_d(cv)G_d(-cv)Z_d(-v)|,
 \quad
 A_d(w)=\sum_{a',b'}e_d(wa'b'),\quad
 G_d(w)=\sum_x e_d(wx^2),\quad Z_d(w)=\sum_z e_d(wz).
$$
For unit $w$,
$|G_d(w)|\lesssim U/\sqrt d+\sqrt d$.
Completing the interval gives this bound since every linear twist
of the full quadratic sum has modulus $\le\sqrt{2d}$ by
differencing, and nonzero interval frequencies have harmonic decay.
Also $\sum_v^* |Z_d(v)|\lesssim d$ by geometric summation.
For $d\le U$, Cauchy in $a'$ and complete orthogonality give
$|A_d(w)|\ll H\sqrt d+H^2/\sqrt d$. Indeed the square is at most
$O(H(1+H/d)d(H+H^2/d))$. The cost for this $d$ is
$\lesssim(dHU+T)/q\ll TP/q$, since $d\le q\ll Y$.

For $d>U$ we use
$$
 \sum_{v\bmod d}|A_d(v)|^2\lesssim d H^2+H^4.                \tag{TA7}
$$
Compare [Cochrane and Shi, Theorem 2](https://www.math.ksu.edu/~cochrane/research/xyequvmodm.pdf#page=2)
for an asymptotic with unit coordinates in translated boxes.
Here all residues are allowed and a short upper-bound argument
suffices. After orthogonality count $ab\equiv a'b'\bmod d$.
The differences $(a-a',b'-b)=(i,j)=(0,0)$ cost $O(H^2)$.
Otherwise write $(i,j)=g(i_0,j_0)$ with $(i_0,j_0)$ primitive and
$K=\max(|i_0|,|j_0|)$. Then $i_0 b-j_0 a'$ is a multiple of
$d/(g,d)$ in an interval of length $O(KH)$. Each level contains
$O(1+H/K)=O(H/K)$ points. Thus a fixed difference costs
$O(H/K+H^2(g,d)/d)$. There are $O(K)$ directions at $K$
and $K\ll H/g$. Summing and using
$\sum_{g\ll H}(g,d)/g^2\lesssim1$ by divisors proves (TA7).

For $d>U$ we have $P\ll U/\sqrt H<d$ for large $H$, so
$\sum_{v\bmod d}|Z_d(v)|^2\ll dP$. Cauchy and (TA7) bound this
denominator's cost by
$$
 \lesssim \frac dq H(\sqrt d+H)\sqrt P \ll HU\ll TP/q .
$$
Indeed $\sqrt{dP}\ll Y/\sqrt H\ll U$ and
$H\sqrt P\ll H^{3/4}\sqrt U\ll U$. The divisor sum is absorbed
in the allowed losses. This proves (TA6).

## 5. Matching the witnesses

First remove matches with either endpoint of size $W\le2H$.
Their total cost is $\lesssim T^2$ by
[the small-band estimate](deep-arcs-v22.md#5-bands-below-h).
This is the additive one in (TA1) and (TA2). The small bands need
this separate treatment since the partner count may exceed $T/H$.
For the other matches, if there is a witness at the first endpoint, subtract an integer
from the second fraction so the representatives differ by at most
$\Delta$. Use the same $q,c$, adjusting $c$ by a multiple of $q$
when moving back to the original representatives. The partner error
satisfies
$$
 |s'|\le (E/D)|s|+qE\Delta\ll S+Q/H\ll S .
$$
Consequently the second endpoint satisfies the same restrictions
up to constants. Using $2|xy|\le |x|^2+|y|^2$, apply (TA4) to each
of the $O(T)$ blocks, multiplying by the partner bound (TA6).
This proves (TA1). Summing over denominator bands up to $Q$ gives
(TA2) since $L_Y$ increases with $Y$. In this step keep the original
$Y$ as an upper bound for every band's parameter.

This is an absolute estimate for the indicated pairs. It gives no
bound on the sign of the correlations in the remaining region.

## 6. Lean scope

[`ThinArc.block_source`](../../lean/GrossCrossings/Directional/ThinArcMass.lean)
proves a finite version of (TA4) for one block and one quotient $k$,
including both masses in (TA5). It uses a square of radius $V$ with
$2(|a|+2|u|+|b|)V^2<kd$ and the phase convention
$Q_C(v)+8k^2 n_v\equiv0\pmod{kd}$.
The [direction argument](../../lean/GrossCrossings/Directional/ThinArcDirection.lean)
and [collision count](../../lean/GrossCrossings/Directional/ThinArcGraph.lean)
use only one dyadic parameter. Order $x=v-v'$, $y=v+v'$ by decreasing
coordinate gcd. If the larger gcd lies in $[L,2L)$, recording the first
primitive direction, both gcds and the signs of the second vector
costs $O((V/L)^2 L^2)$ possibilities. The zero pair is included.

The [completion](../../lean/GrossCrossings/Directional/ThinArcFourier.lean),
[interval bound](../../lean/GrossCrossings/Directional/ThinArcInterval.lean)
and [signed product count](../../lean/GrossCrossings/Directional/ThinArcProduct.lean)
allow nonunit multipliers. The Poisson expansion, truncation and
asymptotic summation over $k$, the partner estimates (TA6)–(TA7)
and the final matching argument remain paper proofs.
