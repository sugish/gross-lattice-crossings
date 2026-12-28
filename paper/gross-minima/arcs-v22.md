# Removing the short rational arcs before the shift reduction

Use the [block and frequency notation](progression-v22.md), with
$4/7\le\beta\le6/7$, $H=Rh$, $U^2=B=RH$, $T=H^2U$, $N=RB$,
$\Delta=1/(8N)$ and $Z_0=R/H^2$. The box, parity and smooth compactly
supported test are fixed. In particular $H^{7/3}\ll R\ll H^7$ and
$H^{5/3}\ll U$. Write
$$
 W(\theta)=\min_{q\in\mathbb Z_{\ge1},\ c\in\mathbb Z}\max(q,BH|q\theta-c|).
$$
A retained fraction $\theta=j/D$ has reduced denominator $>BH^\tau$
with $0<\tau<1/3$. All implied constants may depend on fixed arc
widths, and $\lesssim$ allows $R^{o(1)}$.

**Proposition.** For any fixed $C_0>0$ the part of the
[original distinct-minor sum](diagonal-v20.md#6-what-remains)
with $\min(W(\theta),W(\theta'))\le C_0H$ costs
$\lesssim (Th)^2/H$ even in absolute value. More precisely, summing
over ordered pairs of individual blocks $C,C'$ and their retained
full-grid indices, with $D\ne E$,
$$
 \sum_{\substack{0<\|\theta-\theta'\|\le\Delta\\
     \min(W(\theta),W(\theta'))\le C_0H}}
 |R A_C(\theta)|\,|R A_{C'}(\theta')|\lesssim T^2 H . \tag{A1}
$$
Thus these terms can be deleted **before** forming the weighted gaps.
Only the residual gaps then need the nonzero-shift condition (Gw).
No estimate of every mixed term in the original shift expansion is implied.

## 1. A band estimate on the source grid

For $1\le Y\ll H$ we will show
$$
 \sum_C\sum_{\substack{j\bmod D\ {\rm retained}\\Y\le W(j/D)<2Y}}
 |R A_C(j/D)|^2\lesssim T(Y+Y^3/H). \tag{A2}
$$
Choose one minimizing pair $q,c$ per label. It is coprime.
Put $s=qj-cD$, $r=(q,D)=(q,s)$. We have $q\le2Y$,
$0<|s|\ll YZ_0$ and $r\mid s$. The retained denominator excludes
$s=0$. Write $|s|\asymp S$ on a dyadic interval of one sign and
$M=S\sqrt h$. We use the [finite Fourier bound](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
$$
 |R A_C(j/D)|\ll\sqrt r(1+M+M^2/r)/S.
$$
Here $\lambda\asymp |s|H/q\gg1$ is enough for that bound.
When $M<r$ the square is $\ll r(1/S^2+h)$. At any fixed $C$,
for each $r\mid D$ there are $O(Y/r)$ values of $q$, $O(S/r)$
nonzero multiples $s$ and at most $r$ values of $j\bmod D$ per
$q,s$. Thus this part costs $\lesssim Y(1/S+Sh)\ll Y$
per block, since $Sh\ll Y/H$.

For $M\ge r$ we have $|s|H/q\gg h^{-1/2}$. In this case
[completion of the square](off-diagonal-v22.md#1-a-linear-phase-in-the-block-entry)
gives, to negligible error,
$$
 R A_C(j/D)=\frac{\sqrt r}{S}
  \sum_{|m|\le c_4M} b_m(u/U,s/S)
            e\left(-\frac{m^t C m}{8qs}\right),\qquad
 C=\begin{pmatrix}a&u\\u&b\end{pmatrix}. \tag{A3}
$$
Here $a,b,q$ are fixed, as are the residues of $u,s,c$ modulo $q$.
To check smoothness in both variables, the finite Gauss sum stays
constant on these classes and is $O(q\sqrt r)$. The phase before
completion is $sU^2x^t C^{-1}x/(2q)-U m\cdot x/(2q)$. After extracting
the phase in (A3), translate the test by $Cm/(2sU)$ and substitute
$z=((|s|/S)R C^{-1})^{1/2}x$. The phase of the integral is now
$\operatorname{sgn}(s)SH|z|^2/(2q)$. The transformed test, Jacobian
and all fixed derivatives in $u/U,s/S$ have bounded smooth norms on
a common compact support in $z$. The integral and those derivatives
are $O(q/(SH))$ by the square-and-difference estimate in the finite
Fourier bound. The original prefactor $RU^2/(4q^2D)$ times
$q\sqrt r\cdot q/(SH)$ is $O(\sqrt r/S)$ with the same smoothness
after normalization. This proves uniform bounds on $b_m$ and its
first and mixed first derivatives, even between eligible points.
One common disk with $c_4$ large suffices by the nonstationary
estimate since $SH/q$ grows by a power.

The $O(M)$ terms on the two axes in (A3) cost $O(\sqrt{rh})$
pointwise, and are covered by the previous fixed-block count for all
$S$. We estimate the remaining sum, without its prefactor, in mean
square. We may sum over the entire rectangular progressions after
extending the coefficients, since these squares are nonnegative.

## 2. Mean square on a progression

For $S<U$ keep $s$ fixed. As $u$ advances by $q$ the phase has
product frequency $-m_1m_2/(4s)$. Each nonzero product has divisor
multiplicity $\lesssim1$ and $M^2/|s|\ll1$, so each frequency has
multiplicity $\lesssim1$. Orthogonality over a period, extended to
incomplete periods by positivity, bounds the sum of squares by
$$
 \lesssim (U/q+S)M^2\ll (U/q) M^2 q . \tag{A4}
$$
For varying coefficients write them as their initial values plus
integrals of their derivatives and apply the same estimate on each
subinterval followed by the triangle inequality in $\ell^2$.

Suppose $S\ge U$. Split the $s$ interval into $O(U/q)$ intervals
of length at most $L=qS/U$, with $L\ge q$. Take the midpoint $s_0$
of such an interval. We claim that on one rectangle in the two
progressions $u,s\bmod q$, the sum of squares is
$$
 \lesssim (U/q)(S/U) M^2 q . \tag{A5}
$$
Write $P_m=m_1m_2$, $N_m=m_1^2+m_2^2$. Up to a constant depending
on $m$ the phase in (A3) can be replaced by
$$
 -\frac{uP_m}{4qs_0}+\frac{R N_m(s-s_0)}{8qs_0^2}.
$$
Indeed absorb the exponential of the remainder into $b_m$.
In the variables $u/U,(s-s_0)/L$ the remainder and its first and
mixed first derivatives are bounded by a constant times
$$
 \frac{U M^2 L}{qS^2}+\frac{R M^2 L^2}{q S^3}
 = \frac{M^2}{S}+\frac{Hq S}{U^2}\ll1 .
$$
For the first term use $a-R,b-R=O(H)=O(U)$ and subtract the
constant diagonal part at $s_0$. The second comes from the exact
quadratic remainder in expanding $1/s$. Here $S\ll R/H$ and $q\ll H$.

Expand the square. For $t=P_m-P_{m'}$, $k=N_m-N_{m'}$ the two
geometric sums, divided by the lengths $U/q,S/U$, contribute at most
a constant times
$$
 b(t)c(k)=
 \min\left(1,\frac{q}{U\|t/(4s_0)\|}\right)
 \min\left(1,\frac{U}{S\|Rk/(8s_0^2)\|}\right).
$$
Use value one at zero distance. The same bound holds for the
amplitudes by two partial summations, since their mixed derivative
is bounded on the rescaled rectangle. These are nominal lengths
even for a shorter end interval.

For $|t|,|k|\ll M^2$,
$$
 \sum_t b(t)\lesssim q S/U,\qquad
 \sum_k c(k)\lesssim M^2 U/S .
$$
For the first sum the step is comparable to $1/S$, the range in
phase is bounded, and $qS/U\ge1$. For the second the step
$\asymp R/S^2$ is $O(U/S)$ since $S\ge U$ and $R\le U^2$.
The phase crosses $O(1+R M^2/S^2)=O(H)$ unit intervals.
Within each, summation by distance to an integer costs
$\lesssim 1+(U/S)/(R/S^2)$ by a harmonic sum. This gives the
asserted bound as $M^2=S^2h$.

For each $t,k$ the two differences of squares
$$
 (m_1\pm m_2)^2-(m'_1\pm m'_2)^2=k\pm 2t
$$
give multiplicity $\lesssim1$ if both right sides are nonzero.
If just one vanishes the multiplicity is $\lesssim M$, and for
$t=k=0$ it is $O(M^2)$. Hence the sum of the two weights over
all ordered pairs is
$$
 \lesssim (qS/U)(M^2U/S)+M(qS/U)+M^2\ll M^2 q ,
$$
using $S/U=M/H$. This proves (A5).

## 3. Counting the progressions

Fix $q\le2Y$ and $r\mid q$. For $r=(q,D)$, $u^2\equiv ab\bmod r$.
There are $\lesssim(q/r)\sqrt{(ab,r)}$ classes of $u\bmod q$.
The square-root factor is $\lesssim1$ on average over $a,b$ by
[(P2)](progression-v22.md#1-divisibility-of-the-partner-minor)
since $r\ll H$. For each such class and each $s\bmod q$ there are
at most $r$ choices for $c\bmod q$ by $cD\equiv-s\bmod q$.
Each class of $c$ gives at most one $j\bmod D$ for each $u,s$.

If $S<U$, use $O(S/r)$ actual nonzero multiples of $r$ and (A4).
If $S\ge U$, take the $q/r$ residue classes of $s$ and sum (A5)
over $O(U/q)$ intervals apiece. Either way, after division by $T$
and insertion of the squared prefactor, the cost at fixed $q,r,S$ is
$$
 \lesssim \frac{r}{S^2}
     \frac{q}{r}\,r\,\frac{S}{r}
     \frac1q M^2 q
 = q S h .
$$
Summing over $r\mid q$, $q\le2Y$ and the dyadic intervals
$S\ll Y Z_0$ gives $\lesssim Y^3 Z_0 h=Y^3/H$. This proves (A2).

## 4. Returning to the original sum

Fix a label with $Y\le W(\theta)<2Y$. If
$\|E\theta\|\ll1/H$, then with a suitable integer $n$,
$$
 z=cE+s-nq,\qquad |z+s(E-D)/D|\ll q/H,\qquad |z|\ll Y/H .
$$
There are $O(1)$ possible integers $z$. For each $a',x$ of the
partner block, $E=a'b'-x^2$ is fixed modulo $q$ and $b'$ lies in
an interval of length $O(Hq/Y)$, as follows by also using the
original box bound. Thus there are
$O(1+(Hq/Y)(a',q)/q)$ choices of $b'$. Summing with
$\sum_{a'}(a',q)\lesssim H+q$ gives $\lesssim T/Y$ possible blocks.
Each offers at most one partner numerator since $E\Delta=o(1)$.

Finally $W(\theta')\le W(\theta)+BH q\Delta\ll W(\theta)$ on a
matched pair, since $BH\Delta=O(h)$. When changing a lift of
$\theta'$ by an integer, adjust $c$ by $q$ times that integer.
Thus on the indicated set
both endpoints have $W\ll H$. Apply $2|xy|\le|x|^2+|y|^2$,
exchange the two blocks and use (A2) with this partner bound.
The cost per band is $\lesssim T^2(1+Y^2/H)\ll T^2H$.
This proves (A1). In the [weighted shift reduction](shift-v22.md#1-weighted-reduction)
the residual diagonal bound follows by the same nonnegative
majorant (S2), applied after deleting the indicated pairs of labels.
The shift criterion can therefore be applied to this residual
family alone.
