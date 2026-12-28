# A quadratic height law for the energy of the surviving fractions

Use the [box, parameters and two coefficient conventions](height-cost-v23.md#1-results).
In particular $4/7\le\beta\le6/7$, $Q_*=H\sqrt R$, $Z=R/H^2$,
$V=\min(T,B)$, and $V_0=V$ for grouped coefficients or $V_0=T$
for individual ones. The test $\phi$ is fixed, smooth, compactly
supported, nonnegative and nonzero. The box has positive volume.
Write $W(\theta)=\min_{q\ge1,c\in\mathbb Z}\max(q,Q_*^2|q\theta-c|)$
and retain fractions of reduced denominator $d>Q=BH^\tau$,
$0<\tau<1/3$. All label sums below use this restriction unless
explicitly enlarged. Put $c_l=R e(n_0\theta_l)A_l$.
Define the height energy and its version with actual partners by
$$
 \begin{aligned}
 \mathcal E(Y)&=\sum_{W(\theta_l)\le Y}|c_l|^2,\\
 \mathcal P(Y)&=\sum_{\substack{D\ne E\\ W(\theta_l)\le Y}}
 |c_l|^2 \left(1-\|\theta_l-\theta_{l'}\|/\Delta\right)_+,
 \qquad\Delta=1/(8RB).
 \end{aligned}
$$
Distinct minors cannot give equal retained fractions since
$|D-E|\ll B<Q$. The second quantity counts **one** square over
ordered pairs, including proper denominators and common factors.

## 1. Statements

Write $1\le Y<Q_*/\sqrt2$, $y=Y/Q_*$, and $p(y)=2y^2/\zeta(2)$.
The symbol $\lesssim$ permits any fixed positive power of $R$.
For both conventions, uniformly in this range and in the local
interval, we have
$$
 \begin{aligned}
 |\mathcal E(Y)-p(y)\mathcal E(\infty)|
      &\lesssim TRH\,\frac{T}{V_0}\frac{YZ}{B},\\
 |\mathcal P(Y)-p(y)\mathcal P(\infty)|
      &\lesssim T^2R\left(\frac{YZ}{B}+\sqrt{H/V}\right).
 \end{aligned}                                                     \tag{HL1}
$$
The comparisons are
$$
 \mathcal E(\infty)\asymp TRH,\qquad
 TRV_0\lesssim\mathcal P(\infty)\lesssim TRV_0 .                     \tag{HL2}
$$
For fixed $0<y<1/\sqrt2$ both normalized distribution functions
therefore equal $p(y)$ up to a power-saving error for
$4/7\le\beta<3/4$. A direct estimate in Section 4 gives the same
conclusion for $3/4<\beta\le6/7$. At $\beta=3/4$ the error in (HL1)
can be as large as the main term. The separate
[critical estimate](height-critical-v23.md) proves the same limit
there for each fixed $y$ in the stated range. The argument for $p(y)$ uses
uniqueness of the primitive approximation and makes no assertion for
$y\ge1/\sqrt2$.

The formula has a simple geometric comparison. The determinant-one
lattice of vectors
$(q/Q_*,Q_*(q\theta-c))$ has shortest sup norm $W(\theta)/Q_*$
for large $R$. When $2y^2<1$, two independent lattice vectors cannot
fit into the square of radius $y$. The primitive-vector mean on
unimodular plane lattices therefore gives the same area factor
$4y^2/(2\zeta(2))$, as in
[Kleinbock and Yu, (1.10) and Remark 1.6](https://arxiv.org/pdf/1909.08253#page=5).
The square boundary has Haar-null incidence by the same mean
formula. Here the weights come from a finite family of
arithmetic labels. We prove the formula directly by counting
primitive approximations with these weights.

**The scale of the separate squares.** For $4/7<\beta<2/3$
and $Y\asymp R^{5/2-11\beta/4}$ in the grouped convention,
$$
 T^2 H^2\lesssim\mathcal P(Y)\lesssim T^2 H^2 .                     \tag{HL3}
$$
Indeed $y=o(1)$, $Z(V/T)y^2\asymp1$, and
$Z^2Y/B\ll R^{-3/2+9\beta/4}$ and $Z\sqrt{H/V}\ll R^{2\beta-3/2}$
both decay by a power. This includes $Y\asymp R^{17/20}$ at
$\beta=3/5$. For individual coefficients take $Y\asymp R^{2-2\beta}$
instead, since then $Zy^2\asymp1$ and $Z^2Y/B\ll R^{-2+3\beta}$.
The same comparisons hold when requiring **both** heights to be
at most $Y$, or just their minimum. Matched heights differ by a
factor at most $1+BH\Delta=1+O(h)$, so bracket by the one-sided
cutoffs $Y/(1+BH\Delta)$ and $(1+BH\Delta)Y$.
For the symmetric cutoffs both Cauchy squares coincide by exchange.
Thus the cutoffs in [the height upper bounds](height-cost-v23.md#1-results)
are sharp in this range for the method of separating the two squares.
The actual product, even in absolute value, may be smaller.

## 2. Primitive approximation and the full inverse polynomial

We prove the first line of (HL1), also allowing each minor a scalar
multiplier of modulus at most one. There is at most one coprime pair
$q,c$ with $1\le q\le Y$ and $|q\theta-c|\le Y/Q_*^2$. Indeed the
absolute cross determinant of two such pairs is at most $2y^2<1$,
and a primitive pair with positive first coordinate is determined
by its slope. Conversely any feasible pair can be made primitive
by dividing by its gcd. Thus the height indicator is an exact count.

Write $D=kd$, $\theta=j/d$ with $(j,d)=1$, and $S=Yd/Q_*^2$.
Since $d>Q\gg Y$, the integer $qj-cd$ cannot vanish.
Möbius inversion on $(q,c)$ writes the indicator as
$$
 \sum_{\ell\le Y}\mu(\ell)
 \sum_{1\le q\le Y/\ell}
 \sum_{0<|s|\le S/\ell}\mathbf 1_{s\bar j\equiv q\ (d)} .
 \tag{HL4}
$$
Here $q$ is the divided denominator and $s=qj-cd$ with the divided
numerator. In particular the inversion is on the original pair,
not on $(q,s)$, which can have extra factors from $d$.

Use the [dual polynomial and bounds (HC9)](height-cost-v23.md#3-two-height-estimates-for-the-energy).
Write $V_d(u)=\sum_i b_i e_d(-M_i\overline2\,u)$ for the truncated
polynomial at a fixed minor and denominator, or at a fixed block
and denominator in the individual convention. Up to negligible
tails $|A_l|=d^{-1/2}|V_d(\bar j)|$. The tail convention is that
of (HC9), with $\eta>0$ arbitrarily small. Put $L_d=\sum_i|b_i|$.

For each $\ell$ in (HL4), consider the sum with weight $|V_d(u)|^2$
over $u\bmod d$ subject to $(u,d)=1$ and $su\equiv q\bmod d$.
Insert $\sum_{b\mid(u,d)}\mu(b)$ and put $u=bv$, $d_b=d/b$.
Then $q=ba$ is necessary. For each frequency difference
$c_0=\overline2(M_i-M_{i'})\bmod d$ the contribution before its
coefficient and the Möbius factors becomes
$$
 \sum_{1\le a\le Y/(b\ell)}
 \sum_{0<|s|\le S/\ell}
 \sum_{\substack{t\bmod d_b\\st\equiv c_0\ (d_b)}} e_{d_b}(-ta).
$$
This is [the complete orthogonality identity (C6)](complete-sums-v21.md#4-frequencies-of-the-completed-variable)
on $d_b$, including $d_b=1$. Crucially the restriction to units is
recovered by summing over $b$ even for frequency differences that
vanish only modulo $d_b$.

The zero term $t=0$ requires $d_b\mid c_0$ and contributes
$$
 2\lfloor Y/(b\ell)\rfloor\lfloor S/\ell\rfloor
   =2YS/(b\ell^2)+O((Y/b+S)/\ell).
$$
For $t\ne0$ take centred representatives and group $|t|\asymp J$.
There are $\lesssim 1+SJ/(\ell d_b)$ pairs $s,t$ by factoring
the nonzero integer $st$ in one residue class. The sum over $a$
has size $O(\min(Y/(b\ell),d_b/J))$. The total nonzero cost is
$\lesssim (Y/b+S)/\ell$, uniformly even if $d_b\mid c_0$.

By orthogonality and Möbius inversion,
$$
 \sum_{b\mid d}\frac{\mu(b)}{b}\!
     \sum_{d_b\mid c_0} b_i\overline{b_{i'}}
 =\frac1d\sum_{u\bmod d}^{*}|V_d(u)|^2 ,
$$
where the inner sum on the left runs over pairs $i,i'$.
Furthermore $\sum_{\ell\le Y}\mu(\ell)/\ell^2
=1/\zeta(2)+O(1/Y)$. The resulting weighted count is
$$
 \sum_{j\bmod d}^{*}|V_d(\bar j)|^2\,\mathbf 1_{W(j/d)\le Y}
   =p(y)\sum_{u\bmod d}^{*}|V_d(u)|^2
       +O_\epsilon\big(R^\epsilon(Y+S)L_d^2\big) .                \tag{HL5}
$$
We used $YS/d=y^2$ and absorbed the tail of the Möbius sum via
$\sum_u|V_d(u)|^2\le dL_d^2$.
On a shell $k\asymp K_1$, multiply by $R^2/d\asymp K_1$ and use
the second estimate of (HC9). The cost is
$\lesssim R^{4\eta}(T^2/V_0)(Y+YZ/K_1)$.
Summing the shells and taking $\eta$ arbitrarily small proves
the first line of (HL1), since $TRH=TB$ and $Z\gg1$.

## 3. The triangular kernel with retained partners

For a source minor $D$ and full grid point $J/D$ define
$$
 L_D(J)=\sum_{E\ne D}\nu_E
 \sum_{\substack{j'\bmod E\\ E/(j',E)>Q}}
       (1-\|J/D-j'/E\|/\Delta)_+ ,
$$
with $\nu_E=1$ on occurring minors after grouping and $\nu_E=m_E$
individually. As in [the partner calculation](height-cost-v23.md#2-partner-counting-on-the-full-numerator-grid),
$\sum_E\nu_E^2\lesssim V_0^2/V$. Put
$$
 \lambda_D=\Delta\sum_{E\ne D}\nu_E
                    \sum_{\substack{d'\mid E\\d'>Q}}\varphi(d').
$$
This is the continuous mean. We claim that
$$
 D^{-1}\sum_{J\bmod D}|L_D(J)-\lambda_D|^2
 \lesssim \frac{V_0^2}{HV}.                                        \tag{HL6}
$$

A whole grid of denominator $e$ has triangular sum
$\sum_{n\bmod e}(1-\|\theta-n/e\|/\Delta)_+$ with Fourier series
at frequencies $te$, $t\in\mathbb Z$, of coefficients
$e\Delta\,\mathrm{sinc}^2(\pi te\Delta)$, where
$\mathrm{sinc}(x)=\sin(x)/x$ with value one at zero.
For the original full grids $e=E$ the nonconstant harmonics
$|t|\asymp J_0$ sampled at $J/D$ have integer frequencies
$t(E-D)$ of size $O(J_0B)$, all nonzero before reduction.
Each residue has $\lesssim 1+J_0 B/D$ representations by the
divisor bound. Orthogonality and Cauchy give a mean square at most
$$
 \lesssim (1+J_0 h)\,J_0\min(1/H,H/J_0^2)^2\sum_E\nu_E^2.
$$
Summation in the second norm costs $\lesssim H^{-1/2}(\sum\nu_E^2)^{1/2}$
because $Hh=o(1)$. One may truncate at $|t|\le R^{20}$ here and
below by the absolutely summable tails.

To subtract denominators $d'\mid E$, $d'\le Q$, impose primitive
numerators by Möbius inversion. This leaves whole grids $e\mid d'$,
$e\le Q$, with coefficients $\alpha_e$ satisfying, for $e\asymp F$,
$$
 \sum_{e\asymp F}|\alpha_e|^2
 \lesssim (1+B/F)\sum_E\nu_E^2 .
$$
Indeed one such $e$ divides at most $O(1+B/F)$ distinct minors in
the box and each minor supplies at most a divisor number of terms
up to subpowers. For $|t|\asymp J_0$ the frequencies $te$ now have
multiplicity per residue $\lesssim 1+J_0F/D$. With $\rho=F\Delta$
the corresponding mean square is
$$
 \lesssim (1+J_0F/D)\,J_0\min(\rho,1/(\rho J_0^2))^2
                       \sum_{e\asymp F}|\alpha_e|^2 .
$$
Summing in norm over $J_0$ and squaring costs
$\lesssim(\rho+F/D)(1+B/F)\sum\nu_E^2$.
This is $\lesssim H^{-1}\sum\nu_E^2$ since
$H(Q+B)/R^2\ll H^{2+\tau}/R=o(1)$ for $\beta\ge4/7$.
Summing the shells proves (HL6). The continuous zero terms combine
to $\lambda_D$ by the totient identity.

Pair (HL6) with (HC6) of the height estimate by Cauchy. Thus
$\mathcal P(Y)$ equals the height energy weighted by $\lambda_D$
up to $O_\epsilon(R^\epsilon T^2 R\sqrt{H/V})$ for any cutoff,
including infinity. Uniformly $\lambda_D\ll V_0/H$.
We also have $\lambda_D\gtrsim V_0/H$ since
$\sum\nu_E\gtrsim V_0$ by Cauchy and the primitive block count,
$\max_E\nu_E\lesssim V_0/\sqrt V$, and
$\sum_{d'\mid E,\ d'\le Q}\varphi(d')\lesssim Q=o(E)$.
The energy comparison in (HL2) follows from
[the grouped collision estimate](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal)
and the identical-vector lower bound given in
[the height argument](height-cost-v23.md#4-large-positive-mass-at-the-top).
For individual blocks the same upper bound follows by nonnegativity
on the entire grid. Since $(T/V_0)\sqrt{H/V}$ decays by a power,
this proves (HL2). Applying the weighted version of Section 2 gives
the second line of (HL1). The relative energy error at fixed $y$ is
$\lesssim R^{\gamma+2\beta-3/2}$, which proves the asserted range
below $3/4$.

## 4. A direct estimate for larger exponents

Fix $3/4<\beta\le6/7$ and $0<y<1/\sqrt2$, and take $Y=yQ_*$.
We prove $\mathcal E(Y)=p(y)\mathcal E(\infty)+O(TRH R^{-\sigma})$
for some $\sigma>0$, also with arbitrary scalar multipliers of
modulus at most one on the minors. This gives the same power-saving
conclusion for the normalized $\mathcal P$ by Section 3.

First include all $J\bmod D$. The discarded denominators
contribute $o(TRH)$ with a power saving by
[the low-denominator bound](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal).
This holds for either height condition since the energies are
nonnegative before the optional scalar multipliers.

For grouped coefficients, pairs of blocks of one minor with unequal
diagonal products can be dropped at a power saving. There are
$\lesssim H^4$ such pairs by factoring $u^2-u'^2=ab-a'b'$.
Their cost by Cauchy and the full-grid bound is
$\lesssim H^4RH$, and $H^4/T=H^2/U$ decays by a power.
When $ab=a'b'$, the equal products imply the traces agree since
$R|(a+b)-(a'+b')|\ll H^2=o(R)$. Thus the blocks agree up to
signed permutations, and each has $O(1)$ such partners. Rotating
or reflecting the vector of the second block accordingly, it suffices
to estimate a product on one block with possibly different tests
and parities. All occurrences of a given block have the same
height indicator.

**A trigonometric approximation.** For a small fixed $\eta>0$,
bracket the test $|q\theta-c|\le y/Q_*$ by smooth compactly
supported nonnegative tests $\psi_\pm((q\theta-c)Q_*/y)$ for the
interval $[-1,1]$, taking values in $[0,1]$, with integrals
$2+O(R^{-\eta})$ and derivatives of order $j$ bounded by
$O_j(R^{j\eta})$. Such tests follow by smoothing slightly enlarged
and shrunken intervals. They bracket after summing over primitive
pairs $1\le q\le Y$, $c\in\mathbb Z$. Apply this bracketing to
the nonnegative square for each minor or each block before expanding
products. Both smooth sums are bounded by one for large $R$ by the
strict inequality $2y^2<1$.

For either test use Möbius inversion on $(q,c)$, also allowing
$q\theta=c$. At divisor $\ell$ the new denominator is at most
$Y/\ell$, and periodization of the test of width $y/(Q_*\ell)$
gives the constant term
$$
 \sum_{\ell\le Y}\mu(\ell)\lfloor Y/\ell\rfloor
        \frac{y}{Q_*\ell}\int\psi_\pm
 =p(y)+O(R^{-\eta}+Q_*^{-1}\log R).
$$
Choose $\eta$ small enough that the powers below remain strict.
The remaining frequencies have form $n=tq'$ with
$1\le q'\le Y/\ell$, $0<|t|\le\ell Q_* R^{2\eta}$, up to
negligible tails by repeated integration by parts. Consequently
$0<|n|\le Q_*^2R^{2\eta}$ and each coefficient is
$\lesssim1/Q_*$ by the divisor bound and $\sum_{\ell\le Y}1/\ell$.

**A direct count of nearby bilinear values.** Write
$F=\operatorname{adj}C$. For two vectors $v,w$ in the support,
orthogonality of the full grid at one such $n$ requires
$$
 (v+w)^t F(v-w)\equiv-2n\bmod D.
$$
There is at most one possible $n$ in this range per vector pair,
since $Q_*^2 R^{2\eta}=o(D)$. The normalization $R^2/D$ in the
expanded product is bounded. The nonconstant contribution per
block pair is thus
$\lesssim Q_*^{-1}$ times
$$
 \#\big\{x,z\in\mathbb Z^2:\ |x|,|z|\ll U,\
               \|x^t C^{-1}z\|\le c R^{2\eta}/Z\big\}
$$
for some fixed $c$. We used the injective map $(v,w)\mapsto(v+w,v-w)$.

Let $K=\lfloor c' Z R^{-2\eta}\rfloor$ with a sufficiently small
fixed $c'>0$. A normalized squared geometric sum of length $K$
majorizes this condition up to a constant factor. Majorize the
$z$-box by a fixed nonnegative smooth bump on scale $U$.
After Poisson summation in $z$ and the triangle inequality the
count is bounded by
$$
 \ll \frac{U^2}K
 \left(U^2+\sum_{1\le t\le K}\sum_{|x|\ll U}
       \sum_{m\in\mathbb Z^2}(1+U|tC^{-1}x-m|)^{-8}\right).
$$
For $t>0$ put $J_1=R/U$. If $U|tC^{-1}x-m|\le L$ with $L\ge1$,
then $|m|\ll t/J_1+L/U$ and $|tx-Cm|\ll L J_1$.
Counting $m$ and then $x$ gives
$\ll L^4(1+t/J_1)^2(1+J_1/t)^2$ pairs. The dyadic sum over $L$
converges, so the count of nearby values is at most
$$
 \ll \frac{U^2}K\left(U^2+K+J_1^2+K^3/J_1^2\right).
$$
After division by $Q_*$ and by the per-block scale $RH=U^2$,
the error is
$$
 \lesssim R^{2\eta}
 \left(R^{3/2-2\beta}+Q_*^{-1}+R^{-1/2}+R^{4\beta-7/2}\right).
$$
Every exponent in parentheses is strictly negative for
$3/4<\beta\le6/7$. Summing the $O(T)$ relevant products and
combining with the constant term proves the claim. For complex
minor multipliers use the bracketing bound for the absolute error
at each minor before summing. The omitted unequal-product pairs
were already bounded in absolute value.
