# A maximal mean square and comparisons between two fixed rows

Use [the unshifted matrices](high-delay-rectangles.md), with the
unit condition on $A_r$ and **no** unit condition on $B_r$.
Write $G_r=A_r-B_r$, $R=P^{1/8}$, $H=R^{1.999}$,
$M_r\asymp R^{3.997}$, $D=(2P)^{0.376}$, and
$T=P^{0.250125}$. The roughness exponent $\kappa>0$ is fixed.
The following estimates use the short factor $u$ as the shared
index. They allow the actual rounding indicator and no averaging
over translations, multipliers or choices of rows.

**Proposition.** There is $c>0$ such that uniformly in each row,
for $1\le L\le D$,
$$
 \sum_{\substack{m\asymp L\\m\le D}}
 \left(\sup_{I}\left|\sum_{v\in I}G_r(m,v)\right|\right)^2
 \ll \frac{M_r^2}{L}R^{-2c}.                                  \tag{1}
$$
Here and below a dyadic range means $L\le m<2L$ and $I$ is any
interval. The bound persists with fixed powers of the divisor
function on decreasing $c$. In particular, for $u\asymp U$,
$u\le D$, each pair $r,s$ admits the following signed comparison.
Take $D_s=A_s,B_s$ or $G_s$. For every $u,v'$ independently put
$$
 \Phi_{u,v'}(v)=\sum_{\substack{d\mid v\\ud\le D}}
   c_{u,v',d}\mathbf1_{v\in I_{u,v',d}},\qquad |c_{u,v',d}|\le1.
$$
Then
$$
 \sum_{u,v'}|D_s(u,v')|
 \left|\sum_v \Phi_{u,v'}(v)G_r(u,v)\right|
 \ll \frac{M_r M_s}{U}R^{-c}.                                \tag{2}
$$
The constant $c$ may decrease from line to line. By finite partial
summation, each interval indicator can be replaced by a real weight
on $v/d$ with terminal absolute value plus total variation at most
one, with a separate choice for each $u,v',d$. One can thus
replace one of the two actual rows by its smooth comparison
against these tests, even if the other row has arbitrary bounded
coefficients. A consequence for arbitrary coefficients on **both**
sides in narrow bands is given in Section 3.

## 1. Keeping the square before the last Cauchy inequality

First take $(m,2qr)=1$ and omit the unit condition on $A_r$.
We use the notation and estimates of
[the nonconstant modes](strip-typei-nonzero.md) and
[the constant mode](strip-typei-zero.md). Choose a sufficiently
small fixed $\epsilon>0$, and the same smooth weights $V_i$ with
derivatives of order $j$ bounded by $O_j(R^{j\epsilon/2})$.
Write
$$
 E_m(k)=\sum_{j,l}V_1(j/H)V_2(l/H)e(2kj/r)
                  (\mathbf1_{m\mid N(j,l)}-1/m).
$$
Uniformly for $|k|\le R^{0.001+\epsilon}$ we claim
$$
 \sum_{m\asymp L,\ m\le D,\ (m,2qr)=1}|E_m(k)|^2
 \ll \frac{H^4}{L}R^{-0.003+O(\epsilon)+o(1)} .                \tag{3}
$$
In the Poisson expansion write $m=gf$, and group $f$ into
dyadic blocks of length $F\asymp L/g$. Only $F\gg H R^{-\epsilon}$
need be retained by smooth decay. For the completed terms the
contribution for $g,f$ has modulus $H^2|S_f(k)|/(m\sqrt f)$.
For $k=0$ use [equation (2)](strip-typei-zero.md#1-reductions-and-the-completed-sums)
on the entire sum. For $k\ne0$ take the retained set of frequencies
defined in [the nonconstant reduction](strip-typei-nonzero.md#1-the-required-second-moment)
and apply [the harmonic bound](strip-harmonic.md).
In both cases the sum of $|S_f(k)|^2$ on the relevant block is
$\ll F^2 R^{-0.003+O(\epsilon)+o(1)}$, with the empty retained
set costing zero. For each $m$ use Cauchy over its divisors at
cost $R^{o(1)}$. Thus a block for fixed $g$ contributes to (3) at most
$$
 \frac{H^4}{L^2 F}F^2 R^{-0.003+O(\epsilon)+o(1)} .
$$
Summing $F\asymp L/g$ gives the desired bound.

For $k\ne0$ the omitted nonzero frequencies $a$ number
$O(R^{0.99})$ on each block. Before completing the quadratic sum
each contributes at most $O(R^{\epsilon/2}H T_{a,f}/L)$.
By [the exceptional-frequency estimate](strip-typei-nonzero.md#3-removing-small-and-exceptional-frequencies),
$\sum_f T_{a,f}^2\ll R^{o(1)}H(F+H)$. Cauchy over these $a$
and over the divisors of $m$ costs in total, for this block,
$$
 \ll R^{O(\epsilon)+o(1)}\frac{H^3}{L^2}R^{1.98} F .
$$
After summation this gives the stronger exponent
$1.98-1.999=-0.019$ in (3).

For the sharp rounding indicator take upper and lower smooth
approximations. Enlarge or shrink the defining arc by
$\zeta=R^{-0.001-\epsilon/2}$ at each end, then convolve
with a smooth probability bump supported in $[-\zeta,\zeta]$.
Both Fourier expansions have coefficient norm $O(\log R)$ in
$\ell^1$ up to the cutoff in (3), and negligible tails.
The weight of the difference on the unrestricted box of inputs
is $O(H^2(\zeta+1/r)+rH)\ll M_r R^{-\epsilon/2}$ by periods.
Thus on any nonnegative smooth input cell the sharp divisibility
error is bounded by the sum of the two smooth absolute errors
plus the unrestricted difference divided by $m$. This bracketing
avoids inferring a mean square directly from a first-moment
rounding error.

Partition into smooth nonnegative cells at mesh $R^{-\epsilon/2}$
in each variable as in [the interval argument](strip-balanced-i.md#3-the-interval-maximum).
For a fixed $m$ and any output interval, sum the two smooth
absolute errors over **all** cells. The unrestricted differences
sum only once by the partition of unity. The endpoint cells
cost in addition $O(M_r R^{-\epsilon/2}/m)$ by positivity and
the fact that, for fixed $j$, at most $O(HR^{-\epsilon/2}+1)$
values of $l$ occur near either endpoint. The unrestricted sharp
distribution and the comparison progression contribute the errors
$O((rH+M_r H/q)/m+M_r/Y_r)$ from that argument. All these bounds
are independent of the interval. By the triangle inequality in
$\ell^2_m$, (3) costs at most
$$
 \frac{H^2}{\sqrt L}R^{-0.0015+O(\epsilon)+o(1)}
 \ll\frac{M_r}{\sqrt L}R^{-0.0005+O(\epsilon)+o(1)}
$$
including the $O(R^\epsilon)$ cells. Taking $\epsilon$ sufficiently
small proves (1) on the specified moduli before imposing units.

## 2. The remaining moduli and the unit restriction

Even $m$ cost nothing. For $(m,q)>1$ the unit-restricted $A_r$
is zero and the full comparison mass is $O(M_r/L)$ per $m$.
The number of such $m$ is $\ll L R^{-\kappa+o(1)}$ by roughness.
For $(m,2q)=1$ and $r\mid m$ use the
[individual estimate](high-count.md) on the unrestricted count.
By positivity the total squared cost on these moduli is
$$
 \ll R^{o(1)}\frac Lr\left(\frac{M_r^2}{L^2}+H\right)
 \ll \frac{M_r^2}{L}R^{-0.979+o(1)},
$$
since $L\ll R^{3.008}$.

On the remaining moduli let $e_m$ be the unrestricted maximum
error already bounded, and $n_m$ the full nonnegative mass lost
on imposing $(j,q)=1$. This condition is equivalent to
$(mv,q)=1$ on the support. The [common-divisor count](strip-balanced-i.md#1-the-main-mass-and-common-divisors)
and divisor bound give $\sum_m n_m\ll M_r R^{-c_1}$ for some
$c_1>0$, by counting the inputs with a prime of $q$ dividing $j$
and then all divisors of their output. Since
$n_m\le O(M_r/L)+e_m$,
$$
 \sum_m n_m^2\ll (M_r/L)\sum_m n_m+\sum_m e_m^2
$$
by absorbing the mixed term. This proves (1) for the matrices
with the stated unit conventions.

## 3. Two fixed rows and moving bands

Write $E_r(m)$ for the interval supremum in (1).
The inner absolute value in (2) is at most
$\sum_{d\le D/u} E_r(ud)$ by rescaling the intervals.
The sum of the squares of this majorant over $u$ is at most
$$
 O(\log P)\sum_{u,d:\,ud\le D} d E_r(ud)^2
 \ll (M_r^2/U)R^{-2c+o(1)}.
$$
Indeed on $ud\asymp L$ use $d\le2L/U$, with multiplicity at
most $\tau(ud)$, then (1). The other row has
$$
 \sum_u\left(\sum_{v'}|D_s(u,v')|\right)^2\ll M_s^2/U
$$
by (1), positivity and the comparison mass bound.
This proves (2) by Cauchy.

Let $P^{0.3754}\le U\le D$, always truncating $u$ at $D$,
and put $Y=P/(UT)$. Choose separately for every $r,s,u,v'$
an interval $I_{r,s,u,v'}$ of length at most $Z$. Then
$$
 \sum_{u,v'} |G_s(u,v')|
          \sum_{v\in I_{r,s,u,v'}} |G_r(u,v)|
 \ll \frac{M_rM_s}{U}\left(R^{-c}+\frac{1+Z}{Y}\right).         \tag{4}
$$
Indeed use $|G_r|\le A_r+B_r$, replace the sum of $A_r$ by
the comparison using (2) with $d=1$, and use
$B_r(u,v)\ll M_r/(U Y)$. The same bound holds if the intervals
are unions of a bounded number of intervals of total length $Z$.
Thus in the reversed squared sum one can discard these bands
with arbitrary bounded coefficients on both factors whenever
$Z\le Y P^{-\nu}$ for fixed $\nu>0$. Sum (4) over the rows and
multiply by $U/\mathcal M^2$ to see the saving.
For example $Z=P^{0.3738}$ works throughout this range, including
for intervals prescribed in the offset $v-v'$.

This complements the [arbitrary lists of offsets](high-delay-rectangles.md#4-offsets-and-choice-of-orientation).
It does not estimate the complementary correlations with arbitrary
coefficients on two unrestricted intervals, nor extend (1) above
the proved Type I range.

## 4. Arbitrarily slowly shrinking bands on rough factors

Fix $\epsilon_0,\zeta_0>0$. Call an integer rough if its least
prime factor exceeds $P^{\epsilon_0}$. Use the reversed Cauchy
inequality for the [fixed rough rectangles](strip-least-boxes.md#1-the-rectangles)
in blocks
$$
              P^{0.3754}\le U\le P^{0.376-\zeta_0}.
$$
Write $\ell=\log P$. Suppose $0\le\omega\le1$ and the moving
intervals in (4) have length at most $\omega Y$. Restrict all
three variables $u,v,v'$ to rough integers. Then the right
side of (4) can be replaced by
$$
              \frac{M_rM_s}{U}
                   O\left(\frac{\omega}{\ell^3}+P^{-\delta}\right)
                                                                    \tag{5}
$$
for some fixed $\delta>0$. In particular **any** $\omega=o(1)$
suffices, without a prescribed decay rate. The constants may
depend on the two fixed positive parameters.

Here is an elementary upper weight. Fix
$0<a<\min(\epsilon_0,\zeta_0/2,0.1)$ and put $z=P^a$.
On odd squarefree $k\le z$ take
$$
 C=\sum_k 1/\varphi(k),\qquad y_k=\mu(k)/(C\varphi(k)),\qquad
 \lambda_d=d\sum_{k:\,d\mid k}\mu(k/d)y_k .
$$
We have $C\gg\ell$ by the positive density of odd squarefree
integers (exclude odd square divisors by the union bound), and
$|\lambda_d|\le d/\varphi(d)$ on its support. Also $\lambda_1=1$.
Möbius inversion gives $\sum_{d:\,k\mid d}\lambda_d/d=y_k$.
Thus
$$
 W^+(v)=\left(\sum_{d\mid v}\lambda_d\right)^2
           =\sum_{d\mid v,\ d\le z^2} c_d
$$
majorizes the rough indicator, $|c_d|\le P^{o(1)}$, and
$$
 \sum_d c_d/d
  =\sum_{d,e}\lambda_d\lambda_e/[d,e]
  =\sum_k\varphi(k)y_k^2=1/C
$$
by expanding $(d,e)=\sum_{k\mid d,\,k\mid e}\varphi(k)$.
On any interval of length $Z$ this weight has sum
$O(Z/\ell+z^2P^{o(1)})$ by counting multiples.

Put $D_{r,Z}(u)=\sup_{|I|\le Z}\sum_{v\in I,\ v\ {\rm rough}}
|G_r(u,v)|$ and recall $E_r$ from Section 3. Since
$|G_r|\le A_r+B_r=G_r+2B_r$, majorizing by $W^+$ gives
$$
 D_{r,Z}(u)
 \ll \frac{M_r}{UY}\left(\frac Z\ell+z^2 P^{o(1)}\right)
      + P^{o(1)}\sum_{d\le z^2}E_r(ud).
$$
Indeed $ud\le D$ for large $P$ by the strict margin in $2a$.
By the same upper weight there are $O(U/\ell)$ rough $u$ in
the block. Square, sum over these $u$ and use the weighted
divisor Cauchy bound in Section 3. Since $z^2/Y$ saves a power,
$$
 \sum_{u\ {\rm rough}}D_{r,Z}(u)^2
 \ll \frac{M_r^2}{U}\left(\frac{(Z/Y)^2}{\ell^3}+P^{-\delta_1}\right)
$$
for some $\delta_1>0$. Use $Z=\omega Y$ on row $r$ and $Z=C_0Y$
on row $s$, where one interval of the latter length covers its
support for each $u$. Cauchy gives (5).

Summing over all ordered row pairs, the omitted part of the
square costs $O((\mathcal M^2/U)(\omega/\ell^3+P^{-\delta}))$.
The outer Cauchy factor is $O(\sqrt{U/\ell})$, since the
coefficients are bounded and supported on rough $u$. The extra
term on taking square roots is therefore
$O(\mathcal M(\sqrt\omega/\ell^2+P^{-\delta/2}))$ per block.
Over $O(\ell)$ blocks this is $o(\mathcal M/\ell)$ when $\omega$
tends to zero uniformly, or $o(P/\ell)$ after normalization.
This argument estimates a portion of an expanded square. If its
complement is signed, use the positive part of that complement in
the resulting upper bound.

## 5. Finite verification

[CrossBands.lean](../../../lean/GrossCrossings/Directional/CrossBands.lean)
checks the absorption of deleted mass in Section 2, summation by
parts for real weights, the weighted divisor Cauchy inequality,
the two-row Cauchy bound, and the passage from signed to absolute
errors on moving bands. The Poisson estimates, the analytic proof
of (1), and the dyadic and asymptotic bounds remain on paper.
