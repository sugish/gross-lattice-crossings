# Type I on a single row of the quadratic construction

Put $P=R^8$, $\eta=1/1000$, $H=R^{2-\eta}$, and let $r\asymp R$
be a prime with

$$
 q=(13r^4+2r^2-3)/12,\quad Z_r=3q^2\in[1.2P,1.8P],
 \quad P^-(q)>R^\kappa,\quad Y_r=4qH
$$

for some sufficiently small fixed $\kappa>0$. Here $P^-$ denotes the
least prime factor. We only require a row satisfying these conditions.
As $r^2\equiv1\bmod24$ for $r>3$, $q$ is odd and $(q,r)=1$.

Let $W_1,W_2$ be smooth probability densities compactly supported
in $(4,5),(1,2)$ respectively. Define

$$
 \begin{aligned}
 C_r(j)&=\mathbf1_{\|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le R^{-\eta}},&
 w(j,l)&=C_r(j)W_1(j/H)W_2(l/H),\\
 N(j,l)&=3q^2+4q(j-l)-4j^2,& M_r&=\sum_{j,l}w(j,l),\\
 W(s)&=\int_{\mathbb R}W_1(y+s)W_2(y)\,dy,&
 A_{r,u}&=\sum_{N(j,l)=u}w(j,l),\\
 B_{r,u}&=4\mathbf1_{u\equiv3\bmod4}\frac{M_r}{Y_r}
                    W((u-Z_r)/Y_r).
 \end{aligned}
$$

The sums in $j,l$ run over integers. Both sequences are supported
in $(P,2P]$ for large $P$. Use all pairs before the geometric
exclusions in [the quadratic construction](strip-quadratic.md#1-the-two-boxes).

**Proposition.** Put $D=(2P)^{0.3745}\asymp R^{2.996}$.
For every fixed $B\ge0$ and every $0<\delta<\min(\kappa,1/2000)$,

$$
 \sum_{m\le D}\tau(m)^B
    \max_{I\ {\rm interval}}
    \left|\sum_{n\in I}(A_{r,mn}-B_{r,mn})\right|
 \ll M_r R^{-\delta}.                                    \tag{1}
$$

Here $m,n$ are positive integers. In particular $m$ need not be
squarefree, and the intervals may depend on $m$. The estimate is
uniform in the selected row. Summation over any such rows retains
the same relative saving by the triangle inequality.

## 1. The main mass and common divisors

Write $c_r=r^{-1}\sum_{j\bmod r} C_r(j)=2R^{-\eta}+O(1/r)$.
On a progression of step prime to $r$ the discrepancy of $C_r$ from
$c_r$ is $O(r)$ on every interval by complete periods. Thus by
partial summation

$$
 M_r=c_r H^2+O(rH)\asymp R^{4-3\eta}.
$$

Even $m$ contribute nothing. For a prime $\ell\mid(q,m)$, the
condition $m\mid N(j,l)$ implies $\ell\mid j$. Count that progression
with the same period estimate. Each $N\asymp P$ contributes at
most $\tau(N)^{B+1}=R^{o(1)}$ from all its divisors. Thus the total
$A$ contribution from $(m,q)>1$, even without the interval cut, is

$$
 \ll R^{o(1)} H\sum_{\ell\mid q,\ \ell\ {\rm prime}}
           (c_r H/\ell+r)
 \ll R^{o(1)}(M_r R^{-\kappa}+rH).
$$

The same restriction costs $\ll M_r R^{o(1)}(R^{-\kappa}+1/Y_r)$
for $B_{r,u}$ by counting multiples of $\ell$ in the support and
using the divisor bound. This proves the required saving on this part.

## 2. Divisibility on rectangles

For $(m,2q)=1$ let $E_m$ be the supremum over intervals
$J\subset[4,5]$, $K\subset[1,2]$ of

$$
 \left|\sum_{\substack{j/H\in J\\l/H\in K}}
   w(j,l)\left(\mathbf1_{m\mid N(j,l)}-\frac1m\right)\right|.
$$

Then

$$
                  \sum_{\substack{m\le D\\(m,2q)=1}} E_m
                  \ll R^{o(1)} D\sqrt H .                  \tag{2}
$$

Here are the details extending
[the estimate (3) for unsmoothed intervals](strip-quadratic.md#2-a-type-i-estimate-with-both-intervals-unsmoothed).
By partial summation in both variables it suffices to use $C_r(j)$
alone in place of $w$. The condition on $l$ is the single class

$$
 l\equiv 3q\overline4+j-\bar q j^2\bmod m .
$$

Its zero Fourier term gives the subtracted rectangle mass exactly.
For $U\le m<2U$ the nonzero frequencies $1\le |a|\le m/2$ have
coefficients $O(1/|a|)$ after summing the interval in $l$.
Expanding $C_r$ modulo $r$ costs $O(\log r)$ in absolute coefficient
sum, since $2j\bmod r$ runs through an interval of allowed residues.
Consequently it suffices to use

$$
 S_{a,m}=\sup_{\substack{J\subset[4,5]\ {\rm interval}\\
                           \beta\in\mathbb R}}
 \left|\sum_{j/H\in J}
             \exp(2\pi i(a\bar q j^2/m+\beta j))\right|,
$$

where $J$ ranges over the same subintervals and $\beta$ is real.
Negative frequencies give the same bound by conjugation.
The second moment (4) of the cited proof, with $g=1$, gives

$$
 \sum_{\substack{U\le m<2U\\(m,2q)=1}}\sum_{1\le a\le U}
              \frac{S_{a,m}^2}{a}
 \ll R^{o(1)} H(U+H).                                     \tag{3}
$$

Indeed the proof only needs $(q,m)=1$ for the inverse.
After squaring, a positive difference $b\ll H$ costs
$O(\min(H,U/|z|))$ with value $O(H)$ at zero, where
$z\equiv2ab\bar q\bmod m$, $|z|\le m/2$. This bound is independent
of $J,\beta$. If $2ab-qz\ne0$ the number of possible $m$ is
$R^{o(1)}$ by divisibility. Summing over $|z|\le U$ costs
$R^{o(1)}(H+U)$ per $a,b$. In the exceptional case $q\mid ab$,
the harmonic weight in $a$ is $\ll R^{o(1)}(q,b)/q$. Allowing all
$O(U)$ moduli and cost $O(H)$ gives $\ll R^{o(1)}UH^2/q$ in
total since $\sum_{b\ll H}(q,b)\ll H\tau(q)$. The diagonal costs
$\ll R^{o(1)}UH$. This proves (3), with no further restriction on
the prime powers dividing $m$. Cauchy gives
$R^{o(1)}\sqrt{UH(U+H)}$ per block, proving (2) since $D>H$.

## 3. The interval maximum

For each $m$ and $I$ put $S=(mI-Z_r)/Y_r$, an interval in the
normalized output variable. For $(m,2q)=1$, smooth summation over
the single class of $mn$ modulo $4m$ gives

$$
 \sum_{n\in I}B_{r,mn}
 =\frac{M_r}{m}\int_S W(s)\,ds+O(M_r/Y_r).                 \tag{4}
$$

This uses bounded variation, including the two endpoints.

Let $F_m(S)$ denote the corresponding $A$ sum, and $F(S)$ the
unrestricted mass of pairs with $(N-Z_r)/Y_r\in S$.
We first compare $F_m(S)$ to $F(S)/m$. Divide both input intervals
into $L=\lceil R^{1/2000}\rceil$ equal cells each, assigning boundary
points only once. Use (2) on rectangles wholly inside the cut
and on those meeting an endpoint. In coordinates $x=j/H,y=l/H$,

$$
                   (N-Z_r)/Y_r=x-y-(H/q)x^2 .
$$

Every endpoint cell lies within $O(1/L)$ of a line $x-y=s$ for
an endpoint $s$ of $S$, since $H/q=o(1/L)$. For each fixed $j$
this allows $O(H/L+1)$ integers $l$ per endpoint, so these cells
have total unrestricted weight $O(M_r/L)$. By positivity, the cut
mass on an endpoint cell is bounded by its full divisible mass.
It follows uniformly that

$$
       |F_m(S)-F(S)/m|\ll L^2 E_m + M_r/(mL).
$$

Finally

$$
             F(S)=M_r\int_S W(s)\,ds+O(rH+M_r H/q).
$$

Indeed dropping the shift $(H/q)x^2$ costs $O(M_r(H/q+1/H))$
by the same count at the endpoints. For the unshifted cut,
summation over $l$ gives $H\int_{x-S}W_2(y)\,dy+O(1)$ uniformly.
After multiplication by $W_1(x)$ the integral has uniformly bounded
variation in $x$ by translation of $W_2$. Summing against $C_r(j)$
therefore costs $O(rH)$ in error and gives $c_rH^2\int_S W$ as
main term. Replacing $c_rH^2$ by $M_r$ costs another $O(rH)$.

Combining these bounds with (4), the left side of (1) is at most

$$
 R^{o(1)}\left(
 M_r R^{-\kappa}+rH+L^2D\sqrt H+M_r/L+M_r H/q+D M_r/Y_r
 \right).
$$

Here $L^2D\sqrt H\ll R^{0.001+2.996+0.9995}=R^{3.9965}$,
whereas $M_r\asymp R^{3.997}$. This proves (1).
