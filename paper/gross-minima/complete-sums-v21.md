# Completing the inverse numerator before summing the gaps

Here is a second estimate for [the distinct-minor sum (8)](diagonal-v20.md#6-what-remains).
Both reduced denominators can be proper divisors. They may share arbitrary
factors, and their parent determinants may contain squares. We sum all
dual vectors of one coefficient **before** taking an absolute value.
The estimate can then tolerate arbitrary multipliers of modulus at most
one on the individual pairs of reduced fractions.

## 1. Result

Take the fixed smooth test and parity of the denominator reduction, with
$$
 1/2<\beta<6/7,\quad h\asymp R^{-\beta},\quad
 H=Rh,\quad U=R\sqrt h,\quad B=U^2,\quad
 T=H^2U,\quad N=RB,\quad \gamma=\max(1-3\beta/2,0).
$$
The determinants $D,E$ lie in $R^2+O(B)$. Write $D=kd,E=\ell e$
with $d,e>Q=B H^\tau$ as in that reduction. In particular
$k,\ell\ll h^{-1}H^{-\tau}$. Write $\lesssim$ for losses of at most
$O_\varepsilon(R^\varepsilon)$ for every $\varepsilon>0$.

Fix dyadic $k\asymp K,\ \ell\asymp L$, with $K,L\ge1$. For $1\le Y\le h^{-1}$
put $X=RY$. Let $\mathcal S_{K,L}(X)$ denote
$$
 \sum_{D\ne E}\sum_{\substack{kd=D,\ \ell e=E\\
                 k\asymp K,\ \ell\asymp L,\ d,e>Q}}
 \sum_{j\bmod d,\ j'\bmod e}^{*}
 {\bf1}_{0<\|j/d-j'/e\|\le X/R^4}
 \left| A_D(j/d) A_E(j'/e) \right|.
$$
The star imposes both unit conditions. Any fixed factor in the upper
cutoff is allowed.

**Theorem.** Define
$$
 P_{K,L}=\frac{X}{LT}+
       \frac{(B+X/K)R^\gamma}{R^2Th^2}.
$$
Then
$$
 \frac{\mathcal S_{K,L}(X)}{(Th)^2}
      \lesssim \sqrt{P_{K,L}P_{L,K}} .
 \tag{C1}
$$

**Consequences.** For $1/2<\beta\le 2/3$ the upper bound simplifies to
$$
 \frac{\mathcal S_{K,L}(X)}{(Th)^2}
      \lesssim \frac{RY}{T\sqrt{KL}}+R^{-1/6}.
 \tag{C2}
$$
Hence the sum over every shell saves a power for
$Y=R^\eta$ with $0\le\eta\le\beta$ and $\eta<2-5\beta/2$.
For $\beta<4/7$ this includes the entire triangular support. At
$\beta=4/7$ it gives every fixed $\eta<4/7$. Moreover, even on
the whole triangle the contribution of pairs with
$$
 k\ell\ge R^{7\beta-4+\epsilon}
 \tag{C3}
$$
saves a power for every fixed $\epsilon>0$ in the range of (C2).
In particular at $4/7$ one can retain only small products of the
two quotient factors in the remaining signed problem. The estimates
for the smaller products do not prove a gain at the endpoint.

To check (C2), use $\gamma=1-3\beta/2$ and
$R^\gamma/H^2=R^{-1+\beta/2}\ll 1/L,1/K$. Thus
$P_{K,L}\ll X/(LT)+R^\gamma/(Th)$, and likewise with $K,L$
exchanged. The last term is $O(R^{-2+2\beta})$ and
$X/T\ll R^{-2+7\beta/2}$. The mixed square root is therefore
$O(R^{-2+11\beta/4})=O(R^{-1/6})$ or smaller. On the whole triangle
use $X\asymp R/h$ and sum the logarithmically many shells, restricting
to $KL\gg R^{7\beta-4+\epsilon}$ for (C3).

## 2. The two inputs about individual coefficients

Use the [parity Poisson formula](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors).
For $C$ of determinant $D$, choose $A=Q_C(e_0)$ a unit modulo $D$,
where $Q_C(w)=w^t(\operatorname{adj}C)w$. Put
$r_w=(2A)^{-1}e_0^t(\operatorname{adj} C)w\bmod D$.
The dual vectors satisfy $k\mid r_w$, equivalently
$k\mid(\operatorname{adj} C)w$ in both coordinates. Set
$M=A(r_w/k)^2\bmod d$, using integer division first.
The relation $Q_C(w)\equiv 4k^2M\bmod D$ needs no inverse of $k$.
For $u\bmod d$ put
$$
 V_{D,k}(u)=\sum_{C,w} b_{C,w}\, e_d(-\overline 2 M u).
$$
The sum includes all primitive blocks with determinant $D$ and the
specified dual vectors. The parity sign, Poisson weight and any unit
phase independent of the numerator are part of $b_{C,w}$. The Gauss
factor dependent on the numerator is common to the blocks after
extracting their individual constant phases. Hence
$$
 |A_D(j/d)|=d^{-1/2}|V_{D,k}(\bar j)|
 \qquad ((j,d)=1).
$$
Use the full sum in this identity, then truncate at
$|w|\le V=h^{-1/2}R^\nu$, with arbitrarily small fixed $\nu>0$.
The weights are $O_s(h(1+\sqrt h |w|)^{-s})$ for every $s$,
so the discarded total in this note is negligible to any fixed
power. We use the truncated sums henceforth.

We need the following bounds on the sum over $D$ and $k\mid D$ in the
shell. Use $a_{C,w}=|b_{C,w}|$ and impose the same vector restrictions
on every occurrence. Subscripts 1 denote another label at the same $D,k$:
$$
 \begin{aligned}
 \sum_{D,k}\ \sum_{C,w,C_1,w_1:M=M_1\bmod d}a_{C,w}a_{C_1,w_1}
     &\lesssim T h R^{2\nu},\\
 \sum_{D,k}\left(\sum_{C,w} a_{C,w}\right)^2
     &\lesssim T R^\gamma R^{4\nu}/K.
 \end{aligned}
 \tag{C4}
$$
Indeed $M=M_1\bmod d$ forces equality of $Q_C(w)$ and $Q_{C_1}(w_1)$
modulo $D$, since $D\mid k^2d$. Apply the
[congruence collision count for (F2)](folded-v21.md#2-the-two-integer-coordinates)
with **absolute** weights, and sum over at most a divisor number
of $k$ for each $D$. For the second bound the index-$k$ lattice in
[the proper-denominator calculation (P6)](proper-fold-v21.md#3-counting-folded-collisions)
has $O(1+V+V^2/k)$ points per block. This gives absolute mass
$O(R^{2\nu}/\sqrt K)$ per block since $k\ll h^{-1}$. Apply
$\sum_D m_D^2\lesssim TR^\gamma$ and the same divisor bound.

## 3. A one-sided completion

Let $\xi$ be the centred lift of the fractional difference, and
$g=de\,\xi$. Then $0<|g|\ll X/(k\ell)$ and
$$
 ej-dj'\equiv g\pmod{de}.
$$
Given $d,e,j,g$ with $j$ a unit modulo $d$, there is exactly one
$j'\bmod e$ satisfying this congruence if $e\equiv g\bar j\bmod d$,
and none otherwise. Indeed divide $ej-g$ by $d$ in the integers.
This works when $d,e$ share factors. The resulting $j'$ may be a
nonunit, in which case it was absent in the original sum.

For each pair set the first and second factors to
$|V_{D,k}(\bar j)|$ and $|V_{E,\ell}(\bar j')|$.
The product of the two omitted normalizations is
$\ll\sqrt{KL}/R^2$. Cauchy–Schwarz bounds the sum by this factor
times the geometric mean of the two sums of squares. Denote the
first squared sum by $S_1$. We enlarge only after taking squares:

* Drop the condition that the uniquely determined $j'$ be a unit.
  For each $\ell$ the choice of $e$ fixes $E=\ell e$ as an integer.
  The blocks at $E$ were already summed inside its coefficient,
  so there is no extra determinant multiplicity here.
* Allow all $e$ in a fixed interval $\mathcal I_\ell$ of length
  $O(B/\ell)$ containing the possible values, with no condition on
  $\ell e$ being represented. There are $O(B/\ell)$ integers there,
  since $\ell\ll h^{-1}$ and $Bh=H^2\to\infty$.
  Also allow the entire indicated nonzero gap range for each $k,\ell$.
* Replace the unit inverse $u=\bar j$ by all $u\bmod d$ in the
  nonnegative sum. The finite polynomial $V_{D,k}(u)$ is defined
  on this larger set. We make no assertion about coefficients
  at nonunit numerators.

Thus for fixed $D,k,\ell$ the part of $S_1$ is at most
$$
 \sum_{0<|g|\ll X/(k\ell)}\,
 \sum_{e\in\mathcal I_\ell}\,
 \sum_{\substack{u\bmod d\\gu=e\bmod d}} |V_{D,k}(u)|^2 .
 \tag{C5}
$$
For the other side exchange the labels and replace $g$ by $-g$.
In particular we have never divided by $g$ modulo $d$.

## 4. Frequencies of the completed variable

Expand the square in (C5). Orthogonality in $u$ gives, for
$c=\overline 2(M-M_1)\bmod d$, exactly
$$
 \sum_{\substack{u\bmod d\\gu=e\bmod d}} e_d(-cu)
     =\sum_{\substack{t\bmod d\\gt=c\bmod d}} e_d(-te).
 \tag{C6}
$$
This follows by inserting $d^{-1}\sum_t e_d(t(gu-e))$.
The zero frequency occurs only for $M=M_1\bmod d$. Its contribution
for a label pair before the two weights is $O(XB/(k\ell^2))$.

For nonzero $t$ take a centred integer representative.
On $Z\le |t|<2Z$ there are
$\lesssim 1+XZ/(k\ell d)$ choices of $g,t$ satisfying the congruence:
the nonzero integer $gt$ is in a single class modulo $d$ in an
interval of length $O(XZ/(k\ell))$, and each nonzero value has
at most a divisor number of signed factorizations. This remains
valid when $c=0$ since the integer product cannot be zero.
For each choice the geometric sum over $e$ has magnitude
$O(\min(B/\ell,d/Z))$. Thus all nonzero frequencies together
cost, per label pair,
$$
 \lesssim B/\ell+X/(k\ell).
 \tag{C7}
$$
The number of dyadic $Z$ has been absorbed. In particular (C7)
needs no uniform distribution of the incomplete inverses.

## 5. Collecting costs

Sum the zero-frequency bound over $\ell\asymp L$ and use the first
part of (C4). For (C7) sum over the same shell and use the second part.
This gives
$$
 S_1\lesssim R^{4\nu}
   \left(\frac{XB}{KL}Th+\frac{B+X/K}{K}\,TR^\gamma\right).
$$
The other squared sum has $K,L$ interchanged. Consequently
$K S_1/(R^2 T^2 h^2)\lesssim R^{4\nu}P_{K,L}$,
using $B=R^2h$. Cauchy–Schwarz with the normalization
$\sqrt{KL}/R^2$ now yields (C1), since $\nu$ is arbitrarily small.

This argument combines a completion in the inverse numerator
with a divisor count for products of two nonzero integers. It uses
no cancellation between different pairs of Fourier coefficients.
To go beyond (C1) on the remaining small quotients one would need
more information, for example about the relative phases on the two
sides.

## 6. Large common factors and nearby determinants

One can impose both extra restrictions
$$
 (d,e)\ge G_0,\qquad 0<|D-E|\le \rho B,
 \qquad G_0\ge1,\quad 0<\rho\ll1 .
$$
The fixed upper constant for $\rho$ may be chosen large enough to
cover the original determinant interval. For this restricted sum (C1)
holds with
$$
 P^*_{K,L}=\frac{\rho X}{G_0LT}
       +\frac{(\rho B+X/K)R^\gamma}{R^2Th^2}.
 \tag{C8}
$$
No assumption that the interval contains a whole period is needed.

For the first squared sum partition by $a=(d,e)$ before any
enlargement. For fixed $D,k$ the choices of $a$ are divisors of $d$.
We have $a\mid g$ and $a\mid D-E$ even if $k\ne\ell$.
Write $d=a d_0$, $e=a e_0$ and $g=a g_0$.
At the nonnegative stage of (C5), enlarge to the uniform range
$0<|g_0|\ll X/(kLa)$ for every $\ell\asymp L$. Drop the condition
$(d_0,e_0)=1$ but **retain $D\ne E$**. For each $\ell$ take every
positive integer $e_0$ satisfying
$$
 0<|\ell e_0-D/a|\le\rho B/a.
$$
This set $\mathcal I_{\ell,a}$ consists of at most two intervals.
Although a single interval can be very short, we have
$$
 \sum_{\ell\asymp L}\#\mathcal I_{\ell,a}\lesssim \rho B/a.
$$
Indeed $D/a$ is an integer, so the positive integer $\ell e_0$
has at most $2\lfloor\rho B/a\rfloor$ possible values. Each is
$O(R^2)$ and has at most a divisor number of ordered factorizations.
This removes the single-point error without assuming $B/(\ell a)\ge1$.

In the completed square the congruence becomes $g_0 u=e_0\bmod d_0$.
Summing the $a$ lifts of each residue $u\bmod d_0$ with the additive
factor $e_d(-cu)$ gives zero unless $a\mid c$. Otherwise it gives $a$
times the factor $e_{d_0}(-(c/a)u)$. Thus (C6) applies at modulus
$d_0$ with $c/a$, without a unit assumption on $g_0$.

The zero frequency requires $c=0\bmod d$. Its cost for a pair of
labels at fixed $D,k,a$, already summed over $\ell\asymp L$, is
$$
 \lesssim a\,\frac{X}{kLa}\frac{\rho B}{a}
 \le \frac{\rho XB}{kLG_0}.
$$
For a nonzero centred frequency $Z\le|t|<2Z$ we have
$$
 \sum_{\ell\asymp L}
  \left|\sum_{e_0\in\mathcal I_{\ell,a}}e_{d_0}(-te_0)\right|
 \lesssim \min(\rho B/a,Ld_0/Z).
$$
The first bound is the total count above and the second uses
geometric summation on each interval. The congruence
$g_0t\equiv c/a\bmod d_0$ is independent of $\ell$.
As in (C7), count the nonzero integer products $g_0t$ and then
their signed divisors. Including the $a$ lifts, this gives a cost of
$$
 \lesssim a\left(1+\frac{XZ}{kLa d_0}\right)
                 \min(\rho B/a,Ld_0/Z)
 \le \rho B+X/k
$$
per dyadic frequency range. After summing over $a\mid d$ and using
(C4), these two bounds give
$$
 S_1\lesssim R^{4\nu}
   \left(\frac{\rho XB}{KLG_0}Th+\frac{\rho B+X/K}{K}\,TR^\gamma\right).
$$
The second side exchanges $K,L$ and sums over $a\mid e$. This proves
(C8) by the normalization in Section 5.

For $1/2<\beta\le 2/3$ the argument for (C2) now gives
$$
 \lesssim \frac{\rho X}{G_0 T\sqrt{KL}}+R^{-1/6}.
 \tag{C9}
$$
In particular (C3) can be replaced by
$k\ell(d,e)^2\ge R^{7\beta-4+\epsilon}$, by grouping the common
factor dyadically. At $\beta=4/7$, for every fixed $\epsilon>0$,
one can discard each of the following sets at a power saving,
even in the absolute sum:

* $k\ell(d,e)^2\ge R^\epsilon$,
* $|D-E|\le B R^{-\epsilon}$,
* $\|j/d-j'/e\|\le R^{-\epsilon}/(8N)$.

For the last restriction use (C2) with $X$ decreased by that factor
(or apply the estimate with a smaller fixed $\epsilon$). In particular
a large common factor of the parent determinants can also be discarded,
since $(D,E)\le k\ell(d,e)$. The complementary region still requires
a signed estimate.

[FoldKernelComplete.lean](../../lean/GrossCrossings/Directional/FoldKernelComplete.lean)
checks the uniqueness of the second numerator and the injection
underlying the one-sided enlargement (C5), including the finite
inequality for an arbitrary complex function of the inverse variable.
The nonnegative extension here is carried out only after removing
the Gauss normalization. The coefficient estimates and the summation
over divisor ranges are paper arguments.

[GapOrthogonal](../../lean/GrossCrossings/Directional/GapOrthogonal.lean)
proves (C6) and its weighted version for all positive moduli, including
one. Use $A=-c$ and negate the output frequency. After splitting the
two signs, [GapProduct](../../lean/GrossCrossings/Directional/GapProduct.lean)
counts the positive integer products underlying (C7), including zero
residue. The sum over the lifts in Section 6 and the estimates for the
short geometric sums are on paper. See also the [lower bounds on the
two separate squares](completion-barrier-v21.md).
