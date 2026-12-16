# Local amplification in a residue class

Use the notation of [the local test](delay-smoothing.md#1-a-weighted-local-test).
Take $3\le z\le y=L/200$, where $L=\log P$. Put

$$
 h=P^{-1/6+o(1)},\quad H=h\sqrt P,\quad Y=hP,\quad
 D=\prod_{2<\ell\le y}\ell.
$$

Products and sums indexed by $\ell$ are over primes. Let $W_z$ be
the product of the odd primes through $z$, with at most one omitted,
and suppose $W_z\le P^{1/20000}$. This includes $3\le z\le\sqrt L$
for large $P$. The modulus $W_z$ is distinct from the varying
label $W$ used to construct $\mathcal D$. Keep the square exclusions
at **all** primes dividing $D$, and set $N=|\mathcal D|$.
For any unit class $a\bmod W_z$, write

$$
 \chi_\ell(a)=\left(\frac{-a}{\ell}\right),\qquad
 V=\prod_{\ell\mid W_z}\left(1+\frac{\chi_\ell(a)}{\ell}\right).
$$

All signs are allowed. By Mertens' estimates
$1/\log z\ll V\ll\log z$, with $V\asymp\log z$ for $a=-1$.

In the expansion of $S(n)$ let $S_{<H}(n)$ be the sum over **reduced**
denominators $f<H$, including the constant term. For every interval
$I$ and index $r$ as in the local test, all primes $p\in I$ with
$p\equiv a\bmod W_z$, apart from at most

$$
 \left(O\!\left(\frac{1}{z\log z}\right)+o(1)\right)
 \frac{Y}{\varphi(W_z)L},
 \tag{1}
$$

satisfy

$$
 S_{<H}(p)\ \ge\ c\,hNV . \tag{2}
$$

The positive constant $c$ and the implied constant in $O$ are
absolute. The little-oh is uniform over the indicated $z,W_z,a$
for any such sequence of widths $h$, including
$h=H_0(\sqrt P V)^{-1/3}$ for fixed $H_0>0$.
The exceptional count is on the scale of an interval of
length $Y$, even when $I$ is shorter. In (2) one may also include
the terms with $H\le f<d/P^{8/1000}$ for each $d$.

## Main term

We have $W_z\mid D$, $D^2\le P^{1/50}=o(J)$,
$J\asymp hP^{1/4}$, and $D<H$ for all sufficiently large $P$.
The elementary counts in [the local test](delay-smoothing.md#1-a-weighted-local-test)
give $N\asymp h^2\sqrt P$ with absolute comparison constants. For
the contribution $S_0$ from $f\mid D$, the
[local product bound (4)](delay-smoothing.md#2-the-local-main-term)
gives

$$
 S_0(p)\ \ge\ c_0 hN \exp\!\left(
      \sum_{2<\ell\le z}\frac{\chi_\ell(p)}\ell
        +\sum_{z<\ell\le y}\frac{\chi_\ell(p)}{\ell}\right)
             -O(ND^2/\sqrt P),\qquad
 \chi_\ell(p)=\left(\frac{-p}{\ell}\right).
$$

Here $c_0>0$ is absolute. The first sum is at least
$\log V-1/3$ since $\log(1+t)\le t$ and at most one odd prime
is omitted. The proof by complete periods modulo $D^2$
only needs $D^2=o(J)$, and the error is $o(hNV)$ since
$D^2\log z=o(H)$.

Among the $\varphi(D)/\varphi(W_z)$ reduced classes modulo $D$
above $a\bmod W_z$, the second sum has mean zero and variance
$\sum_{z<\ell\le y}\ell^{-2}\ll 1/(z\log z)$ by the Chinese
remainder theorem and the prime number theorem. Thus a proportion
$O(1/(z\log z))$ has sum below $-1$. For each bad class the
[Brun–Titchmarsh inequality, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
in an interval of length $Y$ containing $I$ gives at most
$O(Y/(\varphi(D)L))$ primes, since $Y/D\ge P^{4/5}$ eventually.
This gives the first term of (1). On the other classes
$S_0(p)\ge 2c hNV$ for a suitable absolute $c>0$.

## Regrouping the smallest denominators on the progression

Write $n=a+W_z t$. An original frequency of reduced denominator
$f\mid d$ has reduced denominator $F=f/(f,W_z)$ in $t$.
We have $F\mid D$ exactly when $f\mid D$, since the primes dividing
$W_z$ occur at most once in $d$. If $F<P^{1/25}$ then
$f\le W_z F<H$, so the corresponding group of frequencies is complete.

For a fixed $d$ put $s=(d,W_z)$ and $d'=d/s$. Thus $(d',W_z)=1$.
On the progression, the full contribution from $d$ has coefficient
at $b/F$, $(b,F)=1$, $F\mid d'$, equal to

$$
 \frac1{d'}\sum_{v^2\equiv-4a\bmod s}
 w_d(v)\,\mathrm e\!\left(
    \frac{b\,\overline{4W_z}(4a+v^2)}{F}\right).
 \tag{3}
$$

Indeed impose the congruence modulo $s$ first, then expand the
indicator of $t\equiv-\overline{4W_z}(4a+v^2)\bmod d'$.
For $F<P^{1/25}$ the absolute value in (3) is
$\ll h\,\rho(s)/\sqrt F$, where
$\rho(s)=\prod_{\ell\mid s}(1+\chi_\ell(a))$ is the exact number of
roots modulo $s$. For each root, sum $w_d$ in each compatible class
modulo $sF$ to get $hd/(sF)+O(1)$ by bounded variation. The complete
quadratic sum modulo odd $F$ has absolute value $\sqrt F$ because
its leading coefficient is a unit. The total error per root
$O(F/d')$ is admissible since $sF^{3/2}\ll H$.

For $(F,W_z)=1$ in this range,

$$
 \sum_{\substack{d\in\mathcal D\\F\mid d}}\rho((d,W_z))
 \ll \frac{NV}{F}.
$$

Indeed for fixed label $W$, write $d=4r^2m-W^2$ and drop the
square exclusions for an upper bound, keeping the nonnegative
weight $\rho((d,W_z))$. We may assume $(F,2r)=1$ since the
candidate moduli are coprime to $2r$. The map $m\mapsto d$ permutes
the residues modulo $FW_z$. On a full period the mean of
$\mathbf1_{F\mid d}\rho((d,W_z))$ is $V/F$, by CRT, since at
$\ell\mid W_z$ the local mean is
$1-1/\ell+(1+\chi_\ell(a))/\ell$.
The interval of $m$ has length $\asymp J$ and $FW_z=o(J)$,
so we can enlarge it to complete periods with bounded loss.
Summing over the $\asymp hr^2$ labels proves the estimate.
[`affine_mean`](../../../lean/GrossCrossings/Directional/DelayLocalProduct.lean)
verifies the complete-period identity with the extra modulus $F$.
[`selected_int`](../../../lean/GrossCrossings/Directional/DelayLocalInteger.lean)
identifies the zero-coordinate tests with divisibility on integers.
The squared coefficients after summing (3) over $d$ therefore total
at most

$$
 \ll (hNV)^2\!
       \sum_{\substack{F<P^{1/25},\ (F,W_z)=1\\
             \exists\,\ell>y,\ \ell\mid F}}\frac{1}{F^2}
 \ll \frac{(hNV)^2}{y\log y}
$$

outside $S_0$. The restriction on $\ell$ uses the square exclusions
for $D$. The last bound follows by summing over multiples of $\ell$.
The reduced frequencies in $t$ have spacing at least $P^{-2/25}$.
The [dual large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1)
on the interval of length at most $Y/W_z$ bounds the summed square of
this group by $O(Y(hNV)^2/(W_z y\log y))$, since
$P^{2/25}\ll Y/W_z$.

## Intermediate denominators

For $F\ge P^{1/25}$ and $f<H$ work on all integers, retaining
only the original reduced denominators $f$ satisfying these conditions.
By [the coefficient bound (6)](delay-smoothing.md#3-the-remaining-frequencies),
the sum of squared coefficients per $d$ over this range is
$\ll h^2 P^{o(1)}$. Each frequency occurs at most
$M_f\ll N P^{-1/25}$ times. Thus Cauchy–Schwarz and the dual
large sieve with spacing $H^{-2}$ give a summed square
$\ll Y(hN)^2P^{-1/25+o(1)}$. For the optional range
$H\le f<d/P^{8/1000}$, the
[intermediate range bound](delay-prime-sieve.md#1-setup-and-reduction)
gives $\ll Y(hN)^2P^{-8/1000+o(1)}$ since $hN=P^{o(1)}$ and
$N^2\sqrt P\asymp YhN$. These bounds allow the full loss of $W_z$
when passing to the progression.

Combining the ranges, the total squared error from $S_0$ on the
progression is $o(Y(hNV)^2/(\varphi(W_z)L))$, since
$y\log y\gg L\log L$ and $V\gg1/\log z$. Chebyshev's inequality
at threshold $c hNV$ gives (1)–(2).
