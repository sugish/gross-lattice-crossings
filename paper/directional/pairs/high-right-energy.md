# Multiplicative energy of the large input sums

We extend the [short Mellin band estimate](high-right-low.md)
by controlling the multiplicative energy of the characters with
large input sums. The proof uses the short rational numbers
obtained by reducing the fractions $j/j'$ in the input. The
split at height $q^{1/5}$ uses a tenth moment of ordinary
character sums.

**Proposition.** In [that estimate (1)](high-right-low.md)
one may take $\tau=0.0225$ for the whole balanced range and
$\tau=0.023$ when $U\ge P^{0.3759}$. In both cases the bound is
$O(P^{-0.0002+o(1)})$. The intervals can still be centred
arbitrarily and chosen separately in each row. This handles all
high conductors on these bands. The full height scale
$T=P^{0.250125}$ is much larger.

## 1. An energy bound from reduced fractions

Use the same notation, including $q\asymp P^{1/2}$,
$H=P^{0.249875}$, $c_r\asymp P^{-0.000125}$,
$d_\chi=\sup_s|D_\chi(s)|/(c_rH)$ and $D_\chi$ with the
[original rounded weights](strip-balanced-characters.md#1-a-projection-identity).
In one row take any set $\mathcal S$ of characters modulo $q$
with $d_\chi\ge P^{-a}$. Write $m=|\mathcal S|$,
$r(\psi)=\#\{(\chi,\chi')\in\mathcal S^2:\chi\overline{\chi'}=\psi\}$
and $E=\sum_\psi r(\psi)^2$. Here $r(\psi)$ is a multiplicity
in the fixed row. We claim
$$
 E\ll P^{o(1)}
 \left(
   P^{(10a-0.748125)/4}m^{11/4}
   +P^{(20a+0.00375)/4}m^{3/2}
 \right).                                                       \tag{1}
$$

Let $\nu(\chi)$ count the triples in $\mathcal S^3$ with
$\chi_1\chi_2\overline{\chi_3}=\chi$. Thus
$\sum_{\chi\in\mathcal S}\nu(\chi)=E$.
By compact support on a fixed interval and Cauchy,
$$
 (c_rH)^2 P^{-2a} E
 \le \sum_{\chi\bmod q}\nu(\chi)\sup_s |D_\chi(s)|^2
 \ll \int\sum_{\chi\bmod q}\nu(\chi)|D_\chi'(s)|^2\,ds.          \tag{2}
$$
The extension to all characters uses nonnegativity.
Write $T_0(x)=\sum_{\chi\in\mathcal S}\chi(x^2)$ for a unit $x$
modulo $q$. Expanding the right side for each $s$, only units
$j,j'$ contribute, and the sum over characters has absolute
value $|T_0(j/j')|^3$. Indeed the common $-4$ cancels and the
triple multiplicity gives two factors and one conjugate, up to
conjugation. The derivative weights are bounded.

Reduce $j/j'=b/c$ to lowest terms. In the shell
$Y/2<\max(b,c)\le Y$, where $Y=5H,5H/2,\ldots$ down to $1$,
each fraction has $O(H/Y)$ representations. Below, a star on a
sum means that $1\le b,c\le Y$ are coprime to each other and
are units modulo $q$. We need the two bounds
$$
 \begin{aligned}
 \sum_{b,c}^* |T_0(b/c)|^2
     &\ll P^{o(1)} m^{6/5}E^{1/5} Y(q+Y^5)^{1/5},\\
 \sum_{b,c}^* |T_0(b/c)|^4 &\ll P^{o(1)} q E .                   \tag{3}
 \end{aligned}
$$
For the first, enlarge to all pairs of units of size at most $Y$.
Expansion gives
$$
       \sum_\psi r(\psi)\left|\sum_{b\le Y}\psi^2(b)\right|^2.
$$
The $\ell^{5/4}$ norm of $r$ is at most $m^{6/5}E^{1/5}$ by
interpolating its $\ell^1$ and $\ell^2$ norms. Furthermore
$$
 \sum_{\psi\bmod q}\left|\sum_{b\le Y}\psi^2(b)\right|^{10}
       \ll P^{o(1)}(q+Y^5)Y^5.
$$
The squaring map on characters has fibres of size at most
$2^{\omega(q)}$ since $q$ is odd. After raising the inner
polynomial to the fifth power the divisor bound controls every
coefficient, and orthogonality gives the estimate. This proves
the first line of (3). For the second, distinct reduced fractions
here have distinct residues as $Y^2\le25H^2<q$. Enlarge to all
unit residues, apply the same fibre bound to squaring units,
and use $\sum_{x\bmod q}|\sum_{\chi\in\mathcal S}\chi(x)|^4
=\varphi(q)E$.

For $Y\le q^{1/5}$ use $|T_0|\le m$ on one of the three factors
and the first bound of (3) on the other two. For $Y>q^{1/5}$
use Cauchy between the two bounds in (3). Multiplication by
$H/Y$ and summation of the shells in (2) yield
$$
 (c_r H)^2 P^{-2a} E
 \ll P^{o(1)}H
 \left(m^{11/5}E^{1/5}q^{1/5}
       +m^{3/5}E^{3/5}q^{1/2}\right).
$$
As $c_r^2 H\asymp P^{0.249625}$, solving with each of the two
terms in turn gives (1).

## 2. The off-diagonal Gram matrix

Let $K(\psi)$ be the normalized smooth sum of
[the eighth moment bound (2)](high-right-low.md#1-the-off-diagonal-eighth-moment).
The squared Frobenius norm of the off-diagonal part of the
Gram matrix on $\mathcal S$ satisfies
$$
 \begin{aligned}
 \sum_{\psi\ne\chi_0}r(\psi)|K(\psi)|^2
 &\le \|r\|_{4/3}
            \left(\sum_{\psi\ne\chi_0}|K(\psi)|^8\right)^{1/4}\\
 &\ll P^{o(1)} m E^{1/4} q^{1/4}/U .
 \end{aligned}
$$
Here $\|r\|_{4/3}\le m E^{1/4}$ by interpolation. With the bounded
diagonal treated in operator norm, the same Gram argument gives
uniformly in $t$
$$
 \sum_{\chi\in\mathcal S}|A_\chi(t)|^2
  \ll P^{o(1)}\left(1+m^{1/2}E^{1/8}q^{1/8}/\sqrt U\right).       \tag{4}
$$

Put $\delta=\max(0,\log_P(\sqrt P/U))$.
We now obtain
$$
 \left(\sum_{\chi\in\mathcal H_r}d_\chi^2|A_\chi(t)|^2\right)^{1/2}
 \ll P^{o(1)}
 \left(P^{-0.07375+\delta/2}+P^{-0.020675}
                         +P^{-0.04275+\delta/4}\right).          \tag{5}
$$
For $d_\chi<P^{-0.07375}$ use orthogonality over all characters,
giving the first term. Divide the rest into dyadic levels.
By the [fourth moment of the input](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum),
each level of size $m$ has
$$
 m\ll P^{0.2955+o(1)},\qquad
 m^{1/4}\max_{\chi\ {\rm on\ level}}d_\chi\ll P^{0.000125+o(1)}.
$$
Applying (1) with $a=0.07375$ gives $E\ll P^{0.814+o(1)}$,
since its two exponents are $0.80996875$ and $0.8129375$.
For the diagonal in (4) use the
[individual input bound](high-right-gram.md#1-a-smooth-burgess-shift)
$d_\chi\ll P^{-0.020675+o(1)}$. For the other term in (4)
the exponent after taking the square root and weighting is at most
$$
        0.000125+0.814/16+1/32-1/8+\delta/4
              =-0.04275+\delta/4 ,
$$
as asserted.

## 3. The narrow range of nearly equal factors

If $\delta\ge\tau$, [integrating the larger factor](high-right-low.md#3-integrating-the-larger-factor)
adds $\tau/2$ to each exponent in (5). For $\delta\le0.1246$ and
$\tau=0.0225$, or $\delta\le0.1241$ and $\tau=0.023$, the first
exponent is then at most $-0.0002$, the second at most $-0.009175$
and the third at most $-0.000225$.

For $0\le\delta<\tau$ separate two sets. On $d_\chi<P^{-0.024}$
use orthogonality alone on the smaller factor and integrate the
larger one as above. The resulting exponent is
$$
                 -0.024+\delta/2+\tau/2+(\tau-\delta)/2
                    =-0.024+\tau\le-0.001.
$$
The remaining set $\mathcal D$ has at most $P^{0.0965+o(1)}$
characters by the input fourth moment. On this set (3) of the
[short band estimate](high-right-low.md#1-the-off-diagonal-eighth-moment)
gives $\sum_{\chi\in\mathcal D}|A_\chi(t)|^2\ll P^{o(1)}$
at every height, as $7(0.0965)/8-3/16+\delta/2<0$.
We also have
$$
              \sum_{\chi\in\mathcal D}\int_{I_r}|B_\chi(t)|^2\,dt
                              \ll P^{o(1)}.                    \tag{6}
$$
To verify this use the Gram matrix with continuous height and
vectors $V^{-1/2}W(v/V)\chi(v)(v/V)^{it}$, with $W$ smooth and
compactly supported in $(0,\infty)$, equal to one on $[1/2,2]$.
For a pair of distinct characters the normalized inner product
has magnitude $\ll P^{o(1)}\sqrt{q(1+|t-t'|)}/V$ by
[the Poisson bound (3)](high-right-mellin.md#2-counting-the-characters).
The integral of its absolute value over the other characters and
heights in one row of the Gram kernel is therefore
$\ll P^{0.0965+3\tau/2+1/4-1/2+o(1)}=o(1)$.
For equal characters the absolute kernel is bounded by
$$
       O((1+|t-t'|)^{-2})+O(P^{o(1)}(1+|t-t'|)/V).
$$
Indeed use inclusion-exclusion on the unit condition, then
approximate each sum on multiples of a divisor by its integral
with error bounded by total variation. The main integral has
rapid decay by smoothness in the logarithmic variable. Thus the
absolute kernel has bounded row and column integrals. The Schur
test proves (6).

Using $d_\chi\ll P^{-0.020675+o(1)}$ and Cauchy on this set now
costs at most $P^{-0.020675+\tau/2+o(1)}$. This completes the
proof of the proposition.
