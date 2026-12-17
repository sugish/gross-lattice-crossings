# Removing rational neighbourhoods from the additive test

Use the [additive model](high-delay-additive.md), including the
notation $Q,T,H,R,K,X,Y$. This extends the
[nonstationary cutoff](high-top-additive.md) to a growing family of
rational centres.

**Proposition.** In each row take any subset of the representatives
$|b|\le(q-1)/2$ which admit integers $a,k$ with

$$
 1\le k\le P^{0.041},\quad (a,k)=1,\quad
                 0<|kb-aq|\le T/200.                              \tag{1}
$$

For arbitrary common coefficients of size $P^{o(1)}$ the bilinear
sum (1) of the additive model with these frequencies is
$O(P^{1-0.00025})$. A scalar of modulus at most one depending on the
row and frequency is allowed. The restriction to (1) therefore costs
a power saving even on the frequencies surviving the
[reduced-denominator cutoff](high-delay-additive.md#3-a-second-cutoff-by-reduced-denominator).

The case $kb=aq$ has reduced denominator $k$. All such modes together
are already removed by the zero mode and the whole-denominator
estimate, with the zero mode giving the comparison sequence.
No estimate for arbitrary separate weights at exact centres is needed.

## 1. The quadratic input

Assign each mode to one admissible pair $a,k$. Fix $k$ and a signed
dyadic block $W\le |m|<2W$ of $m=kb-aq$, truncating at $T/200$.
With $d=(k,q)$ one has $d\mid m$, and for each $m$ there are at most
$d$ choices of $a\bmod k$ from $aq\equiv-m\bmod k$. Each such choice
determines $b\bmod q$. There are thus $O(W)$ modes per row, since
a nonempty block has $d\le2W$.

For each fixed $s$ and nonnegative derivative order $i$ we claim
$$
 \sum_b |D_{r,b}^{(i)}(s)|^2\ll P^{o(1)} W D_*^2,\qquad
 D_*^2=
 \begin{cases}
 Q/W,& W<P^{0.1665},\\
 k(Q/(WH))^2 H/R,& W\ge P^{0.1665}.
 \end{cases}                                                     \tag{2}
$$
First write $e(4bj^2/q)=e(4aj^2/k)e(4mj^2/(kq))$.
Expand $C_r$ into additive characters of coefficient $1$-norm
$O(\log r)$. The finite Fourier coefficients of $e(4aj^2/k)$
are $O(k^{-1/2})$, even for even $k$. Indeed squaring the complete
sum and differencing leaves at most $(8a,k)\le8$ allowable shifts.
For each frequency $\lambda$ from $C_r$, the new linear frequencies
are $\lambda+l/k$, $l\bmod k$. Take one nearest to an integer.
Squaring the corresponding quadratic sum on any subinterval of
$[4H,5H]$ and grouping by positive differences $h$ gives
$$
 O\left(H+\sum_{1\le h\le H} \frac{kQ}{Wh}\right)
 \ll P^{o(1)}kQ/W,
$$
since $|8mh/(kq)|<1/2$. For all other frequencies their distances
$\Delta_l=\|\lambda+l/k\|$ are at least $1/(2k)$.
The phase increments differ from $\lambda+l/k$ by at most
$1/(3k)$, using $q\ge\sqrt{0.4}\,Q$ and (1). The sums are
$O(\Delta_l^{-1})$ by telescoping against the reciprocal of
one minus the exponential of the increment. This reciprocal has
size and total variation $O(\Delta_l^{-1})$ since the increments
vary monotonically over length $O(1/k)$. Their bounds sum to
$O(k\log(2k))$ before the finite Fourier coefficient.
Apply partial summation for the fixed smooth weights, including
their derivatives in $s$. This gives
$|D_{r,b}^{(i)}(s)|\ll P^{o(1)}(\sqrt{Q/W}+\sqrt k)$ and the first
case of (2).

For the second case keep $a\bmod k$ fixed. Take a fixed lift of $a$,
allowing $b$ to change by multiples of $q$. The $m$ vary in one
progression of step $k$, and we may enlarge to its entire signed
block by positivity. This time expand only $e(4aj^2/k)$,
keeping the rounding indicator intact. For each $l\bmod k$ put
$F_j=e(lj/k+4mj^2/(kq))$ and
$G_j=\partial_s^i[W_1(j/H)W_2(j/H-s-j^2/(qH))]$.
As in the [endpoint argument](high-top-additive.md#1-variation-at-the-ends-of-the-rounding-intervals),
telescope with step one:
$$
 \sum_j C_r(j)G_jF_j=\sum_j F_j(L_j-L_{j-1}),\qquad
 L_j=\frac{C_r(j)G_j}{1-e(l/k+4m(2j+1)/(kq))} .
$$
Use zero off the support and representatives $|l|\le k/2$.
The distance of the increment to an integer is comparable to
$(|l|+WH/Q)/k$ since $|4m(2j+1)/q|\le1/3$.
Both $L_j-L_{j-1}$ and its derivative with respect to $m/W$
are therefore bounded by
$$
 O(B_l\mu_j),\qquad
 B_l=\frac{k}{|l|+WH/Q},\qquad
 \mu_j=|C_r(j)-C_r(j-1)|+1/H
$$
on $[4H-1,5H+1]$. Indeed the positive order derivatives of the
increment in $j/H,m/W$ are $O(WH/(kQ))=O(1/B_l)$, so the
reciprocal and its fixed-order scaled derivatives are $O(B_l)$.
The mass of $\mu$ on any interval of length $r$ is $O(1)$.
After squaring, the frequency difference in the progression index
is $4(j^2-j'^2)/q$ modulo one. Partial summation therefore costs,
for each fixed $j$ and omitting the factors $B_l^2\mu_j$,
$$
 \sum_{j'}\mu_{j'}\min\left(W/k,Q/(H|j-j'|)\right)
 \ll W/k+(Q/(Hr))\log P\ll W/k.
$$
Here the diagonal costs $W/k$ and $W/k\ge P^{0.1255}$.
The total mass is $O(H/R)$. By the triangle inequality in the
Euclidean norm over $m$ and the finite Gauss coefficient bound,
the norm for fixed $a$ is
$$
 \ll\sqrt{\frac{WH}{kR}}\sum_l k^{-1/2} B_l
 \ll P^{o(1)}\sqrt{\frac{WH}{kR}}\,\frac{\sqrt k\,Q}{WH}.
$$
Square this and sum over at most $k$ values of $a\bmod k$
to obtain (2).

## 2. Multiplicity in a short arc

Let $\Delta_J$ denote the maximal multiplicity of frequencies
$bu/q\bmod1$ in an arc of length $1/Y$, with $u$ restricted by
$|u-3q^2/v_J|\ll X$ as in the additive model. Multiplying the arc
by $k$ places all contributing centres $3m q/v_J$ in one arc,
up to a tolerance
$$
 \delta=WX/Q+k/Y.
$$
For fixed $r,b$ we have $bu/q=au/k+mu/(kq)$ modulo one.
The second term varies by $O(WX/(kQ))$ in the interval for $u$.
Consequently only $O(1)$ classes $u\bmod k$ are possible in
the original arc, since $(a,k)=1$ and $\delta=O(1)$.
Within each class the step modulo one is $m/q$, with boundedly
many wraps. There are at most $O(1+Q/(WY))$ possible $u$.

If $W<P^{0.0415}$, fix $m$. The centres in the rows have spacing
$\gg WQ/(RV)$ before reduction modulo one and span $O(WQ/V)$.
The tolerance is smaller than this spacing since
$R/T+RkT/(WQ)=o(1)$. Hence at most $O(1+WQ/V)$ rows can
contribute for this $m$. Each such row allows at most
$d\le(k,m)$ choices of $b$.
Since $\sum_{1\le m\le2W}(k,m)\le 2W\tau(k)$ by divisor summation,
we obtain
$$
 \Delta_J\ll P^{o(1)}W(1+WQ/V)(1+Q/(WY)).                           \tag{3}
$$

For $P^{0.0415}\le W<P^{0.0833}$ count pairs **across rows**.
Let $\Lambda_J$ be the number of contributing triples $(r,m,b)$
in a maximizing arc, ignoring the multiplicity in $u$.
Pairs with equal $(r,m)$ cost at most $k\Lambda_J$ in its square.
Other pairs require $\|3D/v_J\|\ll\delta$, with
$D=mq(r)-m'q(r')$. If $|D|$ exceeds a sufficiently large constant
times $\delta V$, zero cannot be the nearest integer in a hit.
The derivative of $3D/v$ has size $\asymp |D|/V^2$ and there
are $O(|D|/V)$ possible integers, so at most
$O(|D|/V+T\delta)=O(T\delta)$ starting points occur.
There are $O(KW)$ triples before imposing the arc condition.

For $|D|\ll\delta V$ we have
$$
 \frac{\delta V}{WQ}=\frac1T+\frac{kT}{WQ}\ll R^{-2}.
$$
If $r=r'$ this forces $m=m'$ since $W=o(R^2)$.
Otherwise, using $q(r)=13r^4/12+O(R^2)$, the two primes satisfy
$$
 \left|\frac{r}{r'}-\left(\frac{m'}m\right)^{1/4}\right|
 \ll R^{-2}.
$$
The block has one sign. For fixed $m,m'$ there are $O(1)$ such
pairs because the fractions are reduced, different pairs give
different fractions, and their spacing is $\gg R^{-2}$.
Weighting them by at most $(k,m)(k,m')$ gives a total
$O(P^{o(1)}W^2)$ for these off-diagonal pairs.
Consequently $\Lambda_J$ is at most $k$ plus the square root
of the off-diagonal count. By Cauchy over $J$,
$$
 \frac1T\sum_J\Delta_J\ll P^{o(1)}(1+Q/(WY))
         \left(k+W+KW\sqrt\delta\right).                             \tag{4}
$$

For $W\ge P^{0.0833}$ work separately in each row. Fix a contributing
$m_0$ in that row if one exists. Other $m$ give differences
$h=|m-m_0|$ with $1\le h\le4W$, $d\mid h$, and
$\|3h q/v_J\|\ll\delta$. Each difference comes from at most two
$m$, each allowing at most $d$ modes. For $h=O(1)$ count all
intervals $J$. Otherwise put $A=hQ/V$ and note
$\delta/A=(W/T+kT/Q)/h\ll1/h$, so the integer zero cannot occur
if the constant cutoff for $h$ is sufficiently large. The derivative
of $3h q/v$ has magnitude $\asymp A/V$. The $O(A)$ candidate
integers permit $O(A+T\delta)=O(T\delta)$ starting points $v_J$,
as $h\le4W$. This count is independent of the maximizing arc and
of $m_0$, even when both vary with $J$. Summing over the multiples
of $d$ in each row gives
$$
 \frac1T\sum_J\Delta_J
 \ll K(1+Q/(WY))(d_k+W\delta),\qquad
 d_k=K^{-1}\sum_{r\in\mathcal R}(k,q(r)).                         \tag{5}
$$

## 3. Exponents

As in [the single-centre argument](high-top-additive.md#2-application-to-the-common-coefficients),
use (2) under the Fourier coefficient integral. Write $S_{k,W}$
for the contribution for fixed $k,W$. Then
$$
 |S_{k,W}/P|^2\ll P^{o(1)}\frac{D_*^2}{P^{0.4995}}\frac{W}{KX}
             \frac1T\sum_J\Delta_J .
$$
Fix a dyadic range $M\le k<2M$, possibly truncated at the upper
cutoff. The square of $\sum_k |S_{k,W}|/P$ is at most $M$ times
the sum of the preceding bounds. In this sum we may replace
$d_k$ in (5) by $P^{o(1)}$ on average since
$$
 \sum_{k\le2M} d_k\le K^{-1}\sum_r 2M\tau(q(r))\ll MP^{o(1)}.
$$
Use $k\asymp M\le P^{0.041}$ elsewhere. For $W<P^{0.0833}$ we
have $Q/(WY)\gg1$ since $Y\le P^{0.374475}$.

* For $W<P^{0.0415}$, (3) gives
  $P^{0.08275+o(1)} (1+WQ/V)/K\ll P^{-0.00075+o(1)}$.
* For $P^{0.0415}\le W<P^{0.0833}$, (4) gives
  $P^{0.08275+o(1)}(1/K+\sqrt\delta)\ll P^{-0.0006625+o(1)}$
  since $k\le W$ and $\delta\ll P^{-0.166825}$.
* For $P^{0.0833}\le W<P^{0.1665}$, (5) gives
  $$
   P^{0.0825+o(1)}(1+Q/(WY))
       \left(1/X+W^2/Q+MW/(XY)\right)
   \ll P^{-0.00055+o(1)}.
  $$
  The limiting term inside the product is
  $Q/(WXY)\le P^{-0.08305}$.
* For $P^{0.1665}\le W\le T/200$, (5) gives
  $$
   P^{0.248625+o(1)}(1+Q/(WY))
       \left(1/(WX)+W/Q+M/(XY)\right)
   \ll P^{-0.00125+o(1)}.
  $$
  The largest of the six terms have size
  $O(W/Q+1/Y)\ll P^{-0.249875}$.

Taking square roots and summing dyadic blocks proves the proposition.
It does not estimate the modes outside (1) with large reduced
denominator.

## 4. Reproducing two finite checks

Run `python high-top-check.py` in this directory using standard Python 3.
The [script](high-top-check.py) reduces the squared unnormalized
Gauss sum modulo the exact cyclotomic polynomial for all
$k\le32$, unit $a$ and all Fourier indices. Of 7,043 values, 1,679
vanish and 108 attain $8k$. It also enumerates the frequencies
in both directions for six small quartic rows, $k\le32$ and
$0<|m|\le63$. The resulting 15,140 tuples include 1,780 with
$(b,q)>1$ and 1,318 with $(k,q)>1$. There are 492 triples
$(r,k,m)$ with multiple lifts. These tests check the finite algebra
on a short list. The analytic estimates use the proof above.
