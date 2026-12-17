# The nonzero rounding harmonics in a quadratic row

We prove [the required second moment (1)](strip-typei-nonzero.md#1-the-required-second-moment)
with $\sigma=0.003$. This is a paper argument. We keep $r$ fixed.
The key is to average over the residue of the modulus modulo $r$,
and to use different lengths in two directions when applying Cauchy.

## 1. Parameters and the short boxes

Use the notation of the linked note. Write $K=2k$, $Q=q/(4U)$.
All estimates below allow $R^{O(\epsilon)+o(1)}$ and fixed factors.
Take $\epsilon>0$ sufficiently small at the end. In particular we
suppress these factors in the exponent bookkeeping. We have

$$
 H=R^{1.999},\quad A\asymp U R^{-1.999+\epsilon},\quad
 R^{2.989}\ll U\ll R^{3.008},\quad R^{.99}\ll A\ll R^{1.009},
 \quad R^{.992}\ll Q\ll R^{1.011},\quad 1\le |K|\ll R^{.001}.
$$

For each $f$ in the sum write $f=rn+u$, $1\le u<r$, and $b=Kn+B$.
Thus $b-Kf/r=B-Ku/r$ and $|B|\ll A$. Split $a$ into signs and dyadic
intervals $|a|\asymp A_0$, with $R^{.99}\ll A_0\ll A$. In this block
put

$$
 V=R^{.84},\qquad W=R^{.20},\qquad C=1+B/a.
$$

Partition $(a,C)$ into boxes of widths $V,W/A_0$. The number of
boxes is $O(A_0 A/(VW))$ and each contains $O(VW)$ integer pairs
$(a,B)$. Use Cauchy over boxes, then a fixed smooth majorant of
$f/U\in[1,2]$ supported in $[1/2,3]$ in the nonnegative squares.
Drop $(f,q)=1$ at this step, keeping $(f,2r)=1$. Prime factors
of $a$ dividing $f$ remain excluded.

Expand each square into pairs $(a,B),(a',B')$ in the same box.
A bound $Z$ for the absolute correlations (normalized by $1/U$)
**averaged** over such pairs with denominator
$A_0 A V W$ costs $(A_0 A)^2 Z$ in the required bound.
Overcounting by all pairs with the two difference constraints is
permitted after taking absolute values. The diagonal has
$Z\ll1/(VW)=R^{-1.04}$. Since $(A_0 A)^2/U\ll R^{1.028}$,
any $Z\ll R^{-1.032}$ suffices. We keep the factor $(A_0 A)^2/U$
explicit in one of the estimates.

## 2. A complete sum and a real integral

Use $z=u/r$, $c=rB-Ku$, and set

$$
 H_a=q(4a^2r^2+2arc+c^2),\quad
 g=(a,a'),\quad D=4aa'/g,\quad
 T(u)=\overline{r^2}\left((a/g)H_{a'}-(a'/g)H_a\right)\pmod D.
$$

The primed argument uses $B'$ in $c'$. Both $a,a'$ have the same
sign. The Jacobi symbol $(aa'/f)$ is a character $\chi(f)$ modulo
$D$ on units, by quadratic reciprocity, since $D$ is a multiple of
$4|a|,4|a'|$. The exclusions on $f$ other than $r\nmid f$ are
exactly $(f,D)=1$. For the two phases use additive reciprocity

$$
 e_f(\overline{4ar^2}H_a)
 =e(H_a/(4ar^2f))e_{4ar^2}(-\bar f H_a).
$$

In the factor at $r^2$ we have
$-\bar f H_a\equiv q(K^2 f+2Kc+2arK)\pmod{r^2}$ since $c=rb-Kf$.
The last term after division by $4a$ cancels against its conjugate.
Thus the product with the conjugated second phase is, up to a
unit scalar independent of $f,u$,

$$
 e\left(\frac{Q}{x}(D_0+D_1z+D_2z^2)\right)
 e_D(T(u)\bar f)\,e_{r^2}(\ell f-2\ell u),\qquad x=f/U,
$$

where
$$
 \begin{aligned}
 \ell&=qK^2(\overline{4a}-\overline{4a'})\pmod{r^2},\\
 D_0&=a(C^2+3)-a'(C'^2+3),\\
 D_1&=-2K(C-C'),\qquad D_2=K^2(1/a-1/a').
 \end{aligned}
$$

Poisson in $f$ at fixed $u$, modulo $rD$, gives the normalized
correlation, up to the same scalar,

$$
 \frac1r\sum_{1\le u<r}\sum_{h\in\mathbb Z}
 \mathcal K_D(h,T(u))e_D(-h\bar r u)e_{rD}(hu)e_{r^2}(-2\ell u)
 \int w(x,z)e\left(\xi x+\frac{Q(D_0+D_1z+D_2z^2)}x\right)dx,      \tag{1}
$$

$$
 \mathcal K_D(h,T)=\frac1D\sum_{y\bmod D}^*
 \chi(y)e_D(h\bar r y+T\bar y),\qquad
 \xi=\frac Ur\left(\frac\ell r-\frac hD\right).
$$

In fact a residue $f\equiv y\bmod D$, $f\equiv u\bmod r$
has additive character $e_D(h\bar r(y-u))e_{rD}(hu)$.
Write $h_0=D\ell/r$. We keep the value of $e_{rD}(hu)$ at $h_0$
in the linear frequency and absorb $e((h-h_0)z/D)$ into $w$.
This factor has bounded first $z$ derivative on the range of $h$
below. Indeed $|h-h_0|/D\ll (X+J)r/U$ and
$X\ll QV(A/A_0)^2\ll R^{1.889}$ by the box restrictions.

The weight $w$ has $x$ derivatives of order $j$ bounded by
$O_j(R^{O(j\epsilon)})$, also after one $z$ derivative.
This follows from $|B-Kz|\ll A$, $|a|\le A$ and the fixed
supports of the original weights. Put

$$
 X=\max(1,Q|D_0|),\qquad J=Q|K|W/A_0,\qquad
 R^{.183}\ll J\ll R^{.222}.
$$

Then $Q|D_1|\ll J$ and $Q|D_2|\ll R^{1.011+.002+.84-1.98}=o(1)$.
We may restrict to $|\xi|\ll X+J$ up to a factor $R^{O(\epsilon)}$,
by repeated integration by parts. All negligible tails in this
argument can be made $O(R^{-100})$ after summation.

## 3. Local expansions

For $a\ne a'$ put
$$
 E=\prod_{p\mid 2gqK}p^{v_p(D)}
   \prod_{\substack{p\nmid2gqK\\ p^2\mid D}}p^{v_p(D)},
 \quad d=D/E,\quad
 c(a)=\prod_{\substack{p\mid a\\p\mid 2qK\ \mathrm{or}\ p^2\mid a}}
             p^{v_p(a)} .
$$
Here and below $p$ in such products is prime. Thus $d$ is odd
squarefree, coprime to $E$, and
$$
 E\le 4g\,c(a)c(a'),\qquad
 c(a)\ll R^{.04+.02+.001}=R^{.061}.                       \tag{2}
$$
For the first inequality, at a common prime with unequal valuations
the larger is at least two. The factor $2$ entering to first power
in $a$ costs only a constant. The hypotheses on $a$ give the
second inequality.

In the CRT decomposition of $\mathcal K_D$ the normalized factor
at $E$ has an expansion in $e_E(ju)$ whose coefficients are
bounded by numbers $b_j$ **independent of $h,B,B'$**, with
$$
 \sum_{j\bmod E}b_j\ll R^{.04}.                              \tag{3}
$$
We give details since uniformity in the two integer offsets matters.
At $p^l\parallel E$ we have a normalized sum of the form
$$
 p^{-l}\sum_y^*\chi_p(y)
 e_{p^l}\big(sy+(A_2u^2+A_1u+A_0')\bar y\big),
$$
where $A_2$ is independent of $B,B'$. For $l\ge2$ let
$P_0=(2A_2,p^l)$. The Fourier coefficient at $j$ is bounded by
$$
 \sqrt{P_0/p^l}\min(1,2(j,P_0)/P_0).
$$
Indeed differencing the complete quadratic sum in $u$ gives
the square-root factor by orthogonality, and vanishing unless
$(A_2,p^l)\mid A_1-jy$ follows by translation.
The proportion of all $y$ satisfying that congruence is at most
the indicated minimum. Summation costs $O((p^l)^{1/2}\tau(p^l))$.
All factors with $l\ge2$ together cost at most
$O(1)\sqrt{d_{\rm full}(a)d_{\rm full}(a')}\,R^{o(1)}$.

For $l=1$ use the sharper estimate $O(1/p+\mathbf1_{j=0})$.
If $A_2=0$ the inner linear sum forces $A_1=jy$.
If $A_2\ne0$ and $\chi_p$ is trivial, completing the square in
$u$ leaves a Salié sum in $y$ with both coefficients arbitrary,
bounded by $2\sqrt p$. This follows by the same Gauss identity
below, interchanging $y$ with its inverse if necessary.
If $\chi_p$ is nontrivial then $p$ divides only one of $a,a'$
and $p\mid qK$, so $A_2=0$ in that case. This proves (3).

We will split $h$ by residue **only** modulo
$E_1=\prod_{p\mid 2gqK}p^{v_p(D)}$, writing $E=E_1 E_2$.
On $E_2$ the quadratic coefficient $A_2$ is a unit since the prime
divides just one of $a,a'$ and does not divide $2gqK$.
The bound $p^{-l/2}$ there holds even after any linear twist in
$u$, so absorb the $E_2$ component of $e_D(-h\bar r u)$
before the Fourier expansion. This preserves (3) with fixed
majorants. The $E_1$ component has fixed frequency in each
residue of $h$ modulo $E_1$.

For $p\mid d$, the local character is the Legendre symbol and the
inverse coefficient in the normalized sum modulo $p$ has shape
$b_p(u-u_p)^2$, with $b_p$ a unit independent of $B,B'$.
Indeed the surviving part of $T$ is a unit times
$(rB-Ku)^2$ or $(rB'-Ku)^2$. The exact identity, with
$e_p$ as above and $\chi_p$ the Legendre symbol, is
$$
 \frac1p\sum_{y\bmod p}^* \chi_p(y)e_p(s y+b_p v^2/y)
 =\frac{\zeta_p}{\sqrt p}
 \left(\sum_{j^2=4b_p s\bmod p} e_p(jv)-\mathbf1_{v=0\bmod p}\right),
 \qquad |\zeta_p|=1 .                                      \tag{4}
$$
Insert the additive test for $j^2=4b_p s$ into the right-hand
sum. The zero frequency gives the subtracted term, and ordinary
quadratic completion gives the left sum up to the indicated
constant. This also proves the Salié bound used above when one
coefficient of the inverse sum is nonzero. When both vanish the
sum of the nontrivial character is zero.

In the product expansion choose the subtraction in (4) exactly at
the primes of $v\mid d$, now using $v$ for this divisor. We have
one congruence on $u\bmod v$, and modulo $d'=d/v$ a root
$t^2\equiv b_*h\bmod d'$ for a unit $b_*$. Indeed $s$ is a fixed
unit times $h$ at each prime. Combining the linear phases by CRT
only multiplies each root by a fixed unit. The integral in (1) is
thus summed on one progression modulo $v$, with coefficient of size
at most $d^{-1/2}b_j$, and a linear frequency $\omega$ in $u$ with
$$
 v\omega=\omega_*+\frac{t+\delta_* h}{d'}\pmod1.          \tag{5}
$$
Here $\delta_*$ is a residue, and for fixed $a,a',v,j$ and
$h\bmod E_1$, $\omega_*$ is independent of $h,B,B'$.
This uses the $h_0$ convention in Section 2. In particular the
translates $u_p$ in (4) can change the constant phases and the
residue of $u\bmod v$, but do not change (5).

## 4. Two counting bounds

First suppose $h$ ranges over an interval of length $Y\ge1$.
Summed over all its classes modulo $E_1$, the number of $(h,t)$
from (5) with $\|v\omega\|\le \Delta$, for $0<\Delta\le1$, is
$$
 \ll R^{o(1)}\left[Y\Delta+ E_1\sqrt{d'}+Y/\sqrt{d'}\right].
                                                               \tag{6}
$$
We can also always use $O(YR^{o(1)})$ since $d'$ is squarefree.
To verify (6), take one class $h=h_1+E_1 j'$ and cut the range of
$j'$ into periods of $d'$ and at most one incomplete period.
The variable $t\bmod d'$ determines $j'$ by a quadratic with unit
leading coefficient, since $(d',E_1)=1$. The second condition
selects an interval modulo $d'$ for $t+\delta_* h$.
In a rectangle of the two residues, the count is its product
of lengths divided by $d'$, up to $O(\sqrt{d'}R^{o(1)})$.
Indeed the nonconstant Fourier modes $(m,n)$ give complete quadratic
sums bounded by $\sqrt{d'}(m,n,d')^{1/2}$: the gcd of the quadratic
coefficient with $d'$ must divide the linear coefficient $n$,
and then divides $m$. The normalized interval transforms are
$\ll1/(1+|m|),1/(1+|n|)$ on centered residues. Sum over common
divisors, excluding $(0,0)$, to absorb the gcd and logarithms.
Rounding the lengths costs $O(1)$ per period. This proves (6),
including $d'=1$ trivially.

The second bound averages the exceptional divisors. For
$0<|a-a'|\asymp L\ll V$, with both indices in the block,
$$
 \sum_{a,a'} E_1 \ll R^{o(1)} A_0 L,\qquad
 \sum_{a,a'} E \ll R^{.122+o(1)} A_0 L .                 \tag{7}
$$
For the second estimate use (2) and
$\sum_{a,a'}g\ll R^{o(1)} A_0 L$, from summing divisors of the
nonzero difference over multiples in the $a$ interval.
For the first, fix $g$, and fix $n=(a-a')/g$, so there are
$O(L/g)$ choices. Write $a=gx$, $a'=g(x-n)$, $(x,x-n)=1$.
Then $E_1/(4g)$ divides $x(x-n)$, has prime factors dividing
$2gqK$, and is $\ll R^{.122}$ by (2). There are $R^{o(1)}$
possible divisors of this kind: for each fixed $\lambda>0$
their number is
$$
 \ll R^{.122\lambda}\prod_{p\mid2gqK}(1-p^{-\lambda})^{-1}
 \le R^{.122\lambda+o(1)}.
$$
Here $\omega(2gqK)=o(\log R)$, and $\lambda$ is arbitrary.
Each candidate $e$ restricts $x$ to at most $2^{\omega(e)}$
classes modulo $e$ by coprimality. Since $A_0/g\gg R^{.15}$
the cost weighted by $e$ is $O(R^{o(1)} A_0/g)$. Multiply
by $4g$, sum over $n,g$, and obtain (7).

We also need the first moment
$$
 \sum_{a\in I}\sqrt{c(a)}\ll |I| R^{o(1)}                \tag{8}
$$
for any interval of length $\gg R^{.1}$, summing just our allowed
indices. To see this, split $c(a)$ into a divisor supported on
$2qK$ and a squarefull integer. The former has $R^{o(1)}$
possible values as above. The latter has $O(\sqrt Z)$ choices
up to $Z$ by writing it as a square times a cube of a squarefree
integer. Since $c(a)\ll R^{.061}$, counting multiples and summing
reciprocal square roots proves (8).

## 5. Using the residue of the modulus

Suppose first $a\ne a'$ and $X\ge R^{.55}$. Restrict to
$|\xi|\asymp X$ with $\xi$ of the sign of $D_0$, since the
other terms are negligible by integration by parts with a
sufficiently wide fixed range of comparison. We have
$$
 |h-h_0|\ll Y:=XDr/U,\qquad x_*=\sqrt{QD_0/\xi}.
$$
Here $Y\gg1$: if $|a-a'|\le R^{.21}$ then $g\le R^{.21}$,
and otherwise $|D_0|\asymp |a-a'|(1+C^2)\gg g$ by
$|C-C'|\le W/A_0$. Thus $X/g\gg R^{.34}$ in either case,
and $A_0^2 r/U\gg R^{-.028}$.

In the integral restrict $x$ to
$|x-x_*|\le R^{O(\epsilon)}X^{-1/2}$, with a sufficiently large
fixed multiple of $\epsilon$ in the exponent. Indeed the derivatives
of the phase from $D_1,D_2$ are $O(J+1)=o(\sqrt X)$.
On a dyadic shell of distance $s$ outside this interval the first
derivative on the rescaled shell is $\gg Xs^2$, the higher phase
derivatives are $O(Xs^2)$, and integration by parts gives any
required power saving. The restriction can be made independent of
$z$. On this interval the phase in $z$ differs from
$$
                 \delta z,\qquad \delta=Q D_1/x_*,
$$
apart from a constant, by a function of bounded first derivative
since $J/\sqrt X=o(1)$ by a power. Thus geometric summation in $u$
and partial summation bound its normalized sum, including the
integral, by $X^{-1/2}$ times
$$
 \frac1v\min\!\left(1,\frac{v}{r\|v\omega+v\delta/r\|}\right)
       \quad(v\le r),\qquad 1/r\quad(v>r),                 \tag{9}
$$
up to the allowed losses and absolute constants. The coefficient
$d^{-1/2}b_j$ remains outside (9).

Split the pairs by $L=|a-a'|$ dyadically. When $L>R^{.21}$,
hold $a,a',B',h$ fixed and average over $B$ in its interval of
length $O(W)$, with denominator $W$. We have
$$
 |D_0|\asymp L(1+C^2),\quad
 \left|\frac{d\delta}{dB}\right|
  =\left|\frac{2QK}{a x_*}\left(1-
           \frac{a C(C-C')}{D_0}\right)\right|
  \asymp J/W,
$$
since $W/L=o(1)$. This is valid throughout the allowed interval
when the stationary range is nonempty, because the relative
variation of $D_0$ is $O(W/L)$. The dyadic scale $X$ can be chosen
using $B'$ only, up to constants. Put $J_*=\min(W,J)$.
For $v\le r/J$, averaging (9) costs
$$
 \ll \frac1{vJ_*}\min\left(1,\frac{Jv}{r\|v\omega\|}\right).
                                                               \tag{10}
$$
Indeed for $\|v\omega\|\ll Jv/r$ each unit interval of $\delta$
contains $O(1+W/J)$ possible $B$, and the reciprocal distance
bound sums harmonically, with only boundedly many periods.
Outside this range use the distance to the unshifted frequency.
For $r/J<v\le r$ there are $O(Jv/r)$ periods, giving the bound
$J/(rJ_*)$ without a frequency restriction. This bound also works
for $v>r$.

For $0<L\le R^{.21}$ keep $B$ fixed. The same statements hold with
$J_*$ replaced by $1$: for $v\le r/J$ simply enlarge the relevant
frequency interval by $O(Jv/r)$ to allow the shift.

Sum these bounds over $(h,t)$ using (6) dyadically in the distance
of $v\omega$ to the integers. In (10) this costs, up to logarithms,
$$
 \frac1{J_*}\left(\frac{YJ}{r}+E_1\sqrt d+Y/\sqrt d\right),
$$
since $\sqrt{d'}/v\le\sqrt d$ and $1/(v\sqrt{d'})\le1/\sqrt d$.
We may bound the parenthesis by $O(YR^{o(1)})$ when smaller.
The range $v>r/J$ uses just the first term. Summation over $j$
and divisors $v$ and the remaining factors of (1) now give the bound
$$
 \frac{R^{.04}}{J_* \sqrt X}
 \left(\frac{YJ}{r\sqrt d}
       +\min\left(\frac Y{\sqrt d},E_1+\frac Yd\right)\right)       \tag{11}
$$
with the replacement $J_*=1$ for short differences.


## 6. Exponents and conclusion

Write $Z$ for the sum of the absolute correlations in one dyadic
block divided by $A_0 A V W$. Thus the cost relative to $U$ in
the required second moment is bounded by
$$
 \frac{(A_0 A)^2}{U}Z,\qquad
 \frac{(A_0 A)^2}{U}\le\frac{A^4}{U}\ll R^{1.028}.
                                                               \tag{12}
$$
We keep the first factor unexpanded for the last term below.
Throughout this section omit $R^{O(\epsilon)+o(1)}$ as before.
For each $a,a'$ there are $O(A W)$ choices of $B,B'$.
We may use
$$
 A/A_0\ll R^{.019},\quad R^{.992}\ll Q\ll R^{1.011},
 \quad R^{.183}\ll J\ll R^{.222},\quad
 \frac{Dr}{U}\ll \frac{R^{.010}}g .
$$
The last bound uses $A_0\ll U R^{-1.999}$.

**Equal first indices.** The full diagonal was treated in
Section 1. For $a=a'$ and $B\ne B'$ we have $D=4|a|$,
$D_2=0$, $h_0=0$, and
$X\ll 1+Q W(A/A_0)\ll R^{1.23}$.
There are $O(1+(X+J)Dr/U)\ll R^{.25}$ relevant $h$.
For fixed $x,h$, open the normalized complete sum in (1).
The entire phase in $u$ is linear up to a constant. Its frequency
is a shift independent of the unit $y\bmod D$ plus
$t\bar y/D$, where $t=\pm 2qK(B-B')\bar r\bmod D$.
In particular $(t,D)\ll R^{.02+.001+.20}=R^{.221}$.
The smooth amplitude has bounded variation up to the allowed
losses. Average the normalized geometric sum over $y$.
Indeed the residues $t\bar y$ occur with multiplicity at most
$(t,D)$ on a grid of spacing $(t,D)/D$ modulo one after
division by $D$. Taking the nearest grid points trivially and
summing reciprocals for the rest gives
$$
 \ll R^{o(1)}(1/r+(t,D)/D)\ll R^{-.769+o(1)}.
$$
Integration, summation over $h$, and the proportion $1/V$
give $Z\ll R^{-.769+.25-.84}=R^{-1.359}$ from these pairs.

**Short nonzero differences.** For $0<L=|a-a'|\le R^{.21}$
the proportion of pairs is $O(R^{-.63})$. Here $g\le R^{.21}$
and
$$
 E\ll gR^{.122},\qquad 1/\sqrt d\ll g R^{.061}/A_0,
 \qquad X\ll R^{1.259}
$$
by (2) and
$D_0=(a-a')(3+C^2)+a'(C-C')(C+C')$.

When $X<R^{.55}$ keep $u$ fixed. The normalized complete
sum is $\ll R^{o(1)}/\sqrt d$ by (4) and the trivial bound on
the $E$ part. For $X\le R^{.23}$ use the trivial integral bound
and $O(1+R^{.23}Dr/U)$ frequencies. Otherwise $X\gg J$
by a power and the second derivative in $x$ has size
$\asymp X$. Exclude the interval where the first derivative
has size at most $\sqrt X$ and integrate by parts outside it.
This costs $O(X^{-1/2})$ per integral with
$O(1+XDr/U)$ frequencies.
Together the correlation is bounded by
$$
 \ll \frac1{\sqrt d}\left(1+R^{.275}\frac{Dr}U\right)
 \ll R^{.061-.99}(R^{.21}+R^{.285})
 \ll R^{-.644}.
$$

For $X\ge R^{.55}$ apply (11) with $J_*=1$. We have
$$
 \frac{Y}{X\sqrt d}\ll \frac{A_0r}U\sqrt{E/g}
       \ll R^{-.938},\qquad
 \frac Yd=\frac{XEr}U\ll R^{1.259+.21+.122+1-2.989}=R^{-.398}.
$$
The first term in (11) costs at most
$R^{.04+1.259/2-.938+.222-1}=R^{-1.0465}$.
Bounding the minimum by the geometric mean gives at most
$R^{.04-.469}\sqrt{E_1}$ for the other term.
By (7) the mean of $\sqrt{E_1}$ on each dyadic difference
range is $O(R^{o(1)})$, with the count normalized by $A_0 L$.
After including the proportion above, the total from short
nonzero differences is $Z\ll R^{-1.059}$.

**Longer differences.** Now $R^{.21}<L\ll V$,
$X\asymp QL(1+C^2)\ll R^{1.889}$ and
$J_*=\min(W,J)\gg R^{.183}$. Use (11) with the minimum bounded
by $E_1+Y/d$. On a dyadic range of differences the $E_1$ term
contributes to $Z$, by (7), at most
$$
 R^{.04-.183-.496}\frac{\sqrt L}{V}\ll R^{-1.059}.
$$
For $Y/d=XEr/U$ the corresponding bound is
$$
 R^{.04-.183+.9445+1-2.989+.122}=R^{-1.0655}.
$$
Both use the average over $B$ from Section 5.

Finally
$$
 \frac{Y}{r\sqrt d}=\frac{X\sqrt{DE}}U
      \ll \frac{XA_0}U\sqrt{c(a)c(a')},\qquad
 \sqrt X\ll \sqrt{QV}\, A/A_0 .
$$
Use (8) for $a'$ on an interval of length $O(V)$ enlarged to
length comparable to $V$, then for $a$ on the full block.
This bounds the contribution to $Z$ by
$$
 R^{.04}\sqrt{QV}\frac AU
        \left(1+\frac{Q|K|}{A_0}\right).
$$
Multiply by the first factor in (12) before replacing $A_0$ by
$A$, now by monotonicity. The result is at most a constant
times
$$
 R^{.46}\frac{A^5\sqrt Q}{U^2}
       \left(1+\frac{Q|K|}A\right).
$$
Write $U=R^\phi$, so $\phi\le 3.008$ up to the allowed losses.
The exponents for these two terms are respectively
$2.5\phi-7.535\le-.015$ and
$.5\phi-1.535\le-.031$.
All the other off-diagonal terms above save at least
$1.059-1.028=.031$ after (12). The strict margins absorb
the dyadic costs and $R^{O(\epsilon)+o(1)}$ for sufficiently small
fixed $\epsilon$, proving the required bound with $\sigma=.003$.
