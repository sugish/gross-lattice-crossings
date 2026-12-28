# Removing wider rational arcs by counting the partner off-diagonal entry

Use the [notation and hypotheses of (A1)](arcs-v22.md), in particular
$4/7\le\beta\le6/7$, $H=Rh$, $U^2=B=RH$, $T=H^2U$, $N=RB$,
$\Delta=1/(8N)$ and $Z_0=R/H^2$. Thus
$H^{7/3}\ll R\ll H^7$ and $U\gg H^{5/3}$.
We keep the [primitive blocks and smooth vector test](progression-v22.md)
and sum over retained full-grid indices. Write $\lesssim$ for a bound
up to $R^{o(1)}$. Recall
$$
 W(\theta)=\min_{q\in\mathbb Z_{\ge1},\ c\in\mathbb Z}\max(q,BH|q\theta-c|).
$$

**Proposition.** Uniformly for $1\le F\le H^{1/5}$, with $\theta=j/D$,
$\theta'=j'/E$ and the sum over ordered pairs of individual blocks,
$$
 \sum_{\substack{D\ne E,\ 0<\|\theta-\theta'\|\le\Delta\\
       \min(W(\theta),W(\theta'))\le FH}}
 |R A_C(\theta)|\,|R A_{C'}(\theta')|
 \lesssim T^2 H F^5 . \tag{W1}
$$
For each fixed $0<\epsilon<1/5$ the cutoff $H^{6/5-\epsilon}$
therefore gives a saving $H^{-5\epsilon+o(1)}$ relative to $T^2H^2$.
This also covers the cutoff $H^{7/6-\epsilon}$. At $F=H^{1/5}$
the estimate gives no power saving. No cancellation among the
remaining shifts is asserted.

By (A1) we may restrict both endpoints to $W>H$. The other endpoint
has $W(\theta')\le W(\theta)+BH q\Delta\le(1+O(h))W(\theta)$,
using a minimizing pair for $\theta$ and adjusting the integer for
the choice of representatives. It suffices to use dyadic bands
$Y\le W(\theta)<2Y$ with $Y=PH$, $1\le P\ll F$.

## 1. Holding the denominator fixed

Choose one minimizing pair $(q,c)$ per label, necessarily coprime.
For $q\le2Y$, $s=qj-cD$, $r=(q,D)=(q,s)$ we have
$0<|s|\ll YZ_0=PR/H$. The retained denominator exceeds $BH^\tau$,
so $s=0$ is excluded. We will prove at each fixed $q$
$$
 \sum_C\sum_{\substack{j\ {\rm in\ the\ band}\\
                        {\rm chosen\ denominator}\ q}}
 |R A_C(j/D)|^2\lesssim T q P^3 . \tag{W2}
$$
Split into signed dyadic ranges $S\le|s|<2S$ and set $M=S\sqrt h$.
In particular $Sh\ll P$.

Use the [finite Fourier expansion](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
with $\lambda=|s|RU^2/(qD)\asymp SH/q$. Its finite sum has size
$\le4q\sqrt r$ and is supported on a coset of a lattice of index at
least $r$. These facts are independent of the size of $\lambda$.
If $\lambda\ge1$, the integral bound $O(1/\lambda)$ on the disk
$|m|\ll M$, the coset count and the rapidly decaying tail give
$$
 |R A_C(j/D)|\ll \frac{\sqrt r}{S}(1+M+M^2/r).
$$
If $\lambda<1$, the compactly supported test times the quadratic
exponential has uniformly bounded derivatives of every fixed order.
Its Fourier integral at $Um/(2q)$ is
$O_L((1+U|m|/q)^{-L})$ for every fixed $L$. This sums to $O(1)$
because $q\ll PH=o(U)$. Hence
$$
 |R A_C(j/D)|\ll \frac{RU^2}{q^2D}q\sqrt r
 \ll H\sqrt r/q\ll \sqrt r/S.
$$

For $M<r$ these estimates give square $\ll r(1/S^2+h)$.
For $M\ge r$ we have $SH/q\gg h^{-1/2}/P\gg H^{2/3}/P$,
so the [fixed-phase representation (A3)](arcs-v22.md#1-a-band-estimate-on-the-source-grid)
holds with a power-growing oscillation parameter. The $O(M)$ terms
on the two axes have square in aggregate $\ll rh$ by the triangle
inequality. At fixed $C,q$ there are $O(S/r)$ nonzero multiples
$s$ and at most $r$ indices $j\bmod D$ for each $s$.
The preceding small-$M$ and axis contributions per block are thus
$\ll r(1/S+Sh)\ll qP$. We can separate the axes by the elementary
inequality $|x+y|^2\le2|x|^2+2|y|^2$.

For the rest take $M\ge r$, fix $a,b,q,r$ and the classes of
$u,s,c$ modulo $q$. After extracting the factor $\sqrt r/S$,
the sum in (A3) off the axes is
$$
 V(u,s)=\sum_{\substack{|m|\ll M\\m_1m_2\ne0}}
 b_m(u/U,s/S)e\left(-\frac{m^t C m}{8qs}\right),
 \qquad C=\begin{pmatrix}a&u\\u&b\end{pmatrix}.
$$
The common disk and negligible error in (A3) remain valid by the
power lower bound on $SH/q$. In particular the amplitudes have
uniformly bounded first and mixed first derivatives in the displayed
variables. The change $z=((|s|/S)R C^{-1})^{1/2}x$ after translation
in (A3) fixes the quadratic phase of the integral throughout each
progression. We can extend to whole rectangles by positivity of
$|V|^2$.

## 2. Shorter rectangles in the two progressions

When $S<UP$, keep $s$ fixed. The frequency as $u$ advances by $q$
is $-m_1m_2/(4s)$. Each nonzero product has divisor multiplicity
$\lesssim1$ and each residue has $O(1+M^2/S)=O(P)$ products.
Orthogonality over complete periods and positivity on the last
incomplete period give
$$
 \sum_{u}|V(u,s)|^2
 \lesssim (U/q+S) P M^2
 \ll (U/q)M^2 q P^2. \tag{W3}
$$
This applies first to constant amplitudes. For varying amplitudes
integrate their first derivatives in $u/U$ and use the same bound
on subintervals with the triangle inequality in $\ell^2$.

When $S\ge UP$, split the $s$ interval into $O(UP/q)$ pieces
of width at most $L=qS/(UP)\ge q$. We claim on one rectangle
of the two fixed progressions that
$$
 \sum_{u,s}|V(u,s)|^2
 \lesssim (U/q)(S/(UP))M^2 q P^2. \tag{W4}
$$
At midpoint $s_0$ use $P_m=m_1m_2$ and $N_m=m_1^2+m_2^2$.
Up to a constant depending on $m$, the linear phase is
$$
 -\frac{uP_m}{4qs_0}+\frac{R N_m(s-s_0)}{8qs_0^2}.
$$
Expanding $1/s$ and using $a-R,b-R=O(H)=O(U)$ bounds the
remainder and its first and mixed first derivatives in
$u/U,(s-s_0)/L$ by a constant times
$$
 \frac{UM^2 L}{qS^2}+\frac{RM^2L^2}{qS^3}
 =\frac{M^2}{SP}+\frac{HqS}{U^2P^2}\ll1
$$
since $S\ll PR/H$ and $q\ll PH$. Absorb its exponential into
the amplitudes. Their derivative bounds persist since $L\le S$.

For $t=P_m-P_{m'}$ and $k=N_m-N_{m'}$, two partial summations
bound the geometric sums divided by $U/q$ and $S/(UP)$ by a
constant times the product
$$
 b(t)c(k)=
 \min\left(1,\frac{q}{U\|t/(4s_0)\|}\right)
 \min\left(1,\frac{UP}{S\|Rk/(8s_0^2)\|}\right),
$$
with value one at zero distance. Both reference lengths are at
least one, also for a shorter end piece. For $|t|,|k|\ll M^2$,
$$
 \sum_t b(t)\lesssim P q S/U,\qquad
 \sum_k c(k)\lesssim P M^2 U/S .
$$
Indeed the first phase crosses $O(1+M^2/S)=O(P)$ unit intervals,
each costing $\lesssim1+qS/U$ by summing by distance to an integer.
The second crosses $O(1+RM^2/S^2)=O(H)$ unit intervals of cost
$\lesssim1+UPS/R$ each. Here $S\ge UP$, so $UPS/R\ge1$ and
$HUPS/R=PM^2U/S$.

The differences of squares
$(m_1\pm m_2)^2-(m'_1\pm m'_2)^2=k\pm2t$
give multiplicity $\lesssim1$ if both right sides are nonzero,
$\lesssim M$ if exactly one vanishes and $O(M^2)$ at $t=k=0$.
On the exceptional lines use $c(k)\le1$. The sum of weights over
ordered pairs is therefore
$$
 \lesssim (PqS/U)(PM^2U/S)+M(PqS/U)+M^2\ll M^2 qP^2
$$
by $S/U=M/H$. This proves (W4).

## 3. The common factor on source progressions

For $r\mid q$ with $r=(q,D)$, there are
$\lesssim(q/r)\sqrt{(ab,r)}$ classes of $u\bmod q$ by
$u^2\equiv ab\bmod r$. The [divisor calculation in (P2)](progression-v22.md#1-divisibility-of-the-partner-minor)
gives
$$
 \sum_{a,b}\sqrt{(ab,r)}
 \lesssim H^2+H\sqrt r\ll H^2 .
$$
In particular even $H<r\ll PH$ costs no extra power, since
$r\ll H^{6/5}$. For each such class and each $s\bmod q$ there
are at most $r$ classes of $c$ from $cD\equiv-s\bmod q$, each
giving at most one $j\bmod D$ for given $u,s$.

Use (W3) with $O(S/r)$ nonzero multiples of $r$, or (W4) with
$q/r$ classes of $s$ and $O(UP/q)$ intervals each, which again
gives the factor $(q/r)(UP/q)(S/(UP))=S/r$. Dividing by $T$
and restoring the squared prefactor, we obtain at fixed $q,r,S$
$$
 \lesssim\frac{r}{S^2}\frac{q}{r}\,r\,\frac{S}{r}
        \frac1q M^2 q P^2
 =q P^2 S h\ll q P^3 .
$$
Sum over divisors $r$ of $q$ and signed dyadic ranges with a
subpower loss. Together with the small-$M$ and axis bounds
this proves (W2).

## 4. Counting partners at fixed denominator

For a source with this chosen $q$, a partner satisfies
$\|E\theta\|\ll1/H$. Hence for an integer $n$
$$
 z=cE+s-nq,\qquad |z+s(E-D)/D|\ll q/H,\qquad |z|\ll P
$$
since $|E-D|\ll B$. Each $z$ fixes $E\equiv E_0\bmod q$ because
$(c,q)=1$. We show that for each such class the number of
partner blocks is $\lesssim T/q$.

Indeed $E=a'b'-x^2$ requires $x^2\equiv a'b'-E_0\bmod q$.
There are $\lesssim\sqrt{(a'b'-E_0,q)}$ roots modulo $q$.
The prime-power argument of (P2) also works for even $q$,
since a unit square has at most four roots modulo a power of two.
As $U\gg q$, each root has $O(U/q)$ representatives. For every
$d\mid q$ the number of diagonal pairs with $a'b'\equiv E_0\bmod d$
is bounded by
$$
 \ll \sum_{a'}(1+H(a',d)/d)\lesssim H+H^2/d,
$$
using $\sum_{a'}(a',d)\lesssim H+d$ by summing over divisors.
Consequently
$$
 \sum_{a',b'}\sqrt{(a'b'-E_0,q)}
 \lesssim\sum_{d\mid q}\sqrt d\,(H+H^2/d)
 \lesssim H\sqrt q+H^2\ll H^2 .
$$
This proves the claim uniformly in $E_0$, including zero.
Each block gives at most one partner numerator since
$E\Delta=o(1)$, so each source has $\lesssim TP/q$ partners.

Apply $2|xy|\le |x|^2+|y|^2$ and exchange endpoints. Multiplying
(W2) by the partner bound makes the denominators cancel. The cost
in one band, summed over $q\le2Y$, is
$$
 \lesssim \sum_{q\le2Y}(TqP^3)(TP/q)
 \ll T^2 H P^5 .
$$
Summing over bands and including (A1) proves (W1).
