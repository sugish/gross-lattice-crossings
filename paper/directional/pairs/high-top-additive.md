# An additive cutoff up to the first stationary range

In the [additive cutoff](high-delay-additive.md), one may increase the
upper endpoint for $|b|$ in (1) to $T/200$, with
$T=P^{0.250125}=Q/H$. The proposition still allows arbitrary subsets
and scalar weights of modulus at most one. We prove the added range
$P^{0.2492}\le |b|\le T/200$ with a saving $P^{-0.06}$ relative to $P$.
This argument uses the support of $W_1$ inside $(4,5)$.

## 1. Variation at the ends of the rounding intervals

Fix a signed dyadic block $W\le |b|<2W$ in the added range, cutting
it short at $T/200$ if necessary. For each fixed derivative order $a$
and each fixed $s$ we have, uniformly in $r,s$,

$$
 \sum_b |D_{r,b}^{(a)}(s)|^2\ll P^{o(1)} W D_*^2,\qquad
 D_*^2=\left(\frac Q{WH}\right)^2\frac H R .                    \tag{1}
$$

Here the sum may be taken over the entire block before restricting
to the selected modes. Write $F_j=e(4b j^2/q)$ and
$G_j=\partial_s^a[W_1(j/H)W_2(j/H-s-j^2/(qH))]$. Then

$$
 D_{r,b}^{(a)}(s)=\sum_j F_j (L_j-L_{j-1}),\qquad
 L_j=\frac{C_r(j)G_j}{1-e(4b(2j+1)/q)}.
$$

Take $L_j=0$ off the support. Indeed $F_j-F_{j+1}$ cancels the
denominator. On $4H-1\le j\le5H+1$ the absolute phase increment is
$\asymp WH/Q$ and at most $1/2$, since $q\ge\sqrt{0.4}\,Q$.
Set $\mu_j=|C_r(j)-C_r(j-1)|+H^{-1}$ on this interval. Both
$L_j-L_{j-1}$ and its derivative with respect to the real variable
$b/W$ are $O((Q/(WH))\mu_j)$. To see the smooth difference estimate,
factor out $Q/(WH)$ from the reciprocal denominator and use bounded
mixed derivatives in $b/W$ and $j/H$, by smoothness of
$z/(1-e(z))$ at zero. The indicator $C_r$ occupies at most two
intervals in each standard period of length $r$, so $\mu$ has mass
$O(1)$ in any interval of length $r$.

Expand the square and sum over $b$ by partial summation. The distinct
$j,j'$ have $\|4(j^2-j'^2)/q\|\gg H|j-j'|/Q$ because $H^2=o(Q)$.
For each $j$ the resulting absolute row sum without the smooth
prefactor is bounded by

$$
 \sum_{j'}\mu_{j'}\min\left(W,\frac Q{H|j-j'|}\right)
 \ll W+\frac Q{Hr}\log P \ll W,
$$

where the diagonal costs $W$. Use intervals of length $r$ on each
side and then $\sum_j\mu_j\ll H/r$ to obtain (1). No cancellation
between the endpoints of one interval is required.

## 2. Application to the common coefficients

Equation (2) of the [additive cutoff](high-delay-additive.md#1-the-quadratic-transform-and-short-intervals)
holds with $D_*$ in place of $D$. In fact, at fixed $r,u,J$ the
Fourier coefficient of index $k$ in that proof has squared norm
summed over $b$ bounded by $P^{o(1)} W D_*^2(1+|k|)^{-4}$.
Apply Cauchy to its integral on the fixed period after zero or two
integrations by parts and use (1) under the integral. The scaled
derivative $uY/Y_r$ is bounded. Selection and bounded scalar weights
can only decrease this norm. Cauchy over $r,u,b$ now gives exactly
the required replacement.

For clarity the overlap count remains

$$
 \frac1T\sum_J\Delta_J\ll K(1+Q/(WY))(1+W\delta),\qquad
 \delta=WX/Q+1/Y.
$$

Here $WX/Q=O(1)$ allows only boundedly many wraps for fixed $r,b$.
For the differences $1\le m\le4W$ of the frequency indices,
$\delta/(mQ/V)=(W/T+T/Q)/m\ll1/m$. Count $m=O(1)$ trivially,
enlarging the initial constant term. For larger $m$ this excludes
the integer zero as in the earlier count. The derivative estimate
then gives $O(T\delta)$ starting points for each such $m$, since
$mQ/V\le4T\delta$. This proves the displayed estimate even at the
new upper endpoint.

As $WXY/Q\gg1$ and $W^2 X/Q\gg1$ throughout, $1+W\delta\ll W^2X/Q$.
The square of the relative cost is therefore

$$
 \ll P^{o(1)}
 \frac{Q^2}{W^2HR\,P^{0.4995}}\frac W X
       (1+Q/(WY))\frac{W^2X}{Q}
 \ll P^{-0.374375+o(1)}(W+Q/Y)
 \ll P^{-0.12425+o(1)} .
$$

Summing dyadic blocks proves the claim. This removes a fixed interval
of scaled frequencies $|b|H/Q$ near zero. It does not cover general
frequencies where the phase increment can approach a nonzero integer.
