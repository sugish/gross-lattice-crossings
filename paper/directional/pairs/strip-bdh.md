# A bilinear estimate above the cube root for one quadratic strip

This is a separate estimate for the [quadratic strip](strip-mean.md).
It gives a power saving for products with one factor just above the
cube root. A single modulus retains the characters of order dividing
two. Section 7 removes the nonprincipal ones on averaging the moduli.
No assertion about prime discriminants follows from this estimate alone.

## 1. The estimate

Fix

$$
 \frac16\le\theta<\frac2{11},\qquad
 2\theta<a<\frac{2-5\theta}{3}.
$$

The estimates are uniform on compact subsets of this region.
At $\theta=1/6$ the allowed interval for $a$ is $(1/3,7/18)$.
Write

$$
 M=P^a,\quad T=P^\theta,\quad V=P^{1/2}/T,\quad
 U=M/T,\quad N=P/M,\quad Y=P/T,\quad L=Y/M .
$$

Take an odd $d\asymp\sqrt P$, with $\ell^2\nmid d$ for every prime
$\ell\le P^{0.06}$. In particular, the larger primes need not enter
to the first power. Let $W(v)=w((v-v_0)/V)$ and $F$ be given by

$$
 F(s)=\mathbf1_{(s,d)=1}\left(
 \sum_{v^2\equiv-4s\bmod d} W(v)
 -\frac{\sum_{v\in\mathbb Z}W(v)}d
    \sum_{\chi\bmod d,\ \chi^2=\chi_0}\chi(-4s)\right).
$$

The sum in the first term is over all integers satisfying the
congruence. The real number $v_0$ is arbitrary. For smooth compactly
supported $w,\Psi$, $X\asymp P$, and coefficients of modulus at most
$P^{o(1)}$, there is a constant $c>0$ for which

$$
 \sum_{m\sim M,\ n\asymp N}
  \alpha_m\beta_n F(mn)\Psi((mn-X)/Y)
 \ll P^{-c}\,Y V/d .                                      \tag{1}
$$

All estimates allow fixed comparison constants and bounded smooth
families. To get (1), it suffices to prove the corresponding estimate
on boxes of sides $O(U),O(L)$, without $\Psi$, with $Y$ replaced
by $UL$. Indeed one can partition the $m$ interval into $O(T)$
pieces, each requiring a single $n$ interval of length $O(L)$.
On each box the smooth weight has bounded derivatives of every fixed
order in coordinates scaled by $U,L$ and is a sum of separated
weights with bounded coefficient $1$-norm, by Fourier expansion
after smooth extension to a doubled box. We will work over all
the boxes together, so a saving on average over them suffices.

## 2. Removing the coefficients

Here and below $P^{o(1)}$ absorbs divisor bounds. Write
$s_0=\#\{\rho\bmod d:\rho^2=1\}=P^{o(1)}$, and put

$$
 H=d/L\asymp MT/\sqrt P,\qquad B_0=V^2/d.
$$

In a box only unit $m$ matter. Partition these into square classes
modulo $d$, writing $m=m_0c_m^2\bmod d$ in each class. On the $n$
side only $n\equiv-s^2/(4m_0)$ with $s$ a unit can contribute to
that class. Each such $n$ has $s_0$ choices of $s\bmod d$. On
this support the expression for $F(mn)$ is

$$
 B_m(s)-s_0\mu,\qquad
 B_m(s)=\sum_{\rho^2=1}\ \sum_{v\equiv\rho c_m s\bmod d}W(v),
 \qquad \mu=\frac1d\sum_v W(v).
$$

Apply Cauchy–Schwarz on the $n$ side, majorizing the box indicator
in the square by a smooth nonnegative cutoff of length $O(L)$.
In the resulting nonnegative square, extend the $s$ sum to **all**
residues with weight $1/s_0$, keeping the displayed formula even
for nonunits. This extension takes place before expanding the square.
Thus no coprimality condition on the $v$ sums is needed.

Poisson summation over $n$ gives a factor $L/d=1/H$ and modes
$|h|\le H P^\epsilon$, with bounded multipliers, for any sufficiently
small fixed $\epsilon>0$. Rapid decay gives a negligible tail.
At $h=0$ we may replace $\sum_s B_m(s)$ by $s_0d\mu$ exactly.
For $h\ne0$ a single $B_m$ contributes
$O(P^{o(1)}(\sqrt d+V\sqrt{(h,d)/d}))$ before the factor $1/H$,
by completing the quadratic sum over $v$ modulo $d/(h,d)$.
The constant summand uses the complete bound $\sqrt{d(h,d)}$.
These bounds follow by squaring the complete quadratic sum,
differencing and using orthogonality, and then by Fourier completion
with smooth weights. Since
$\sum_{h\le HP^\epsilon}(h,d)^{1/2}\ll HP^{\epsilon+o(1)}$
and $H\sqrt d/V$ is power small, the mixed and constant terms
at nonzero modes are negligible on the scale $B_0$ per pair.
For the diagonal $m_1=m_2$, apply a positive majorant before Poisson summation. Use
$|B_m|^2\ll P^{o(1)}B_m^{\rm abs}$ with $|W|$ replaced by a
smooth majorant. The same single-sum bound, including its zero
mode, gives $O(P^{o(1)}V)$ before the factor $1/H$. This costs
$o(UB_0)$ with a power saving since $d/(UV)\asymp T^2/M$.

It remains to sum a two-variable discrepancy over the distinct
unit pairs $m_i\asymp M$ with $|m_1-m_2|\ll U$ and over
$\rho^2=m_2/m_1\bmod d$. There are at most $MU P^{o(1)}$ such
triples. Indeed the two $B$ factors, after summing over $s$
and the two square roots of unity with the normalization $1/s_0$,
give once each the sums

$$
 S_h=\sum_{v_2\equiv\rho v_1\bmod d}
 W(v_1)\overline{W(v_2)}
 e_d(h\overline{4m_1}v_1^2).
$$

Here $e_d(x)=\exp(2\pi i x/d)$ and bars on integers denote modular
inverses. Either sign of $h$ can occur. The target is

$$
 \sum_{m_1,m_2,\rho}
 \left(\left|S_0-d|\mu|^2\right|
       +\sum_{0<|h|\le HP^\epsilon}|S_h|\right)
 \ll P^{-c_1}MU B_0                                       \tag{2}
$$

for some $c_1>0$, since each pair appears in at most one box.
Indeed Cauchy across the boxes then gives (1) with a smaller
power saving.

## 3. The zero mode

The lattice $v_2\equiv\rho v_1$ has determinant $d$. If its
shortest length is $l$, a reduced basis gives discrepancy
$O(1+V/l)$ for $S_0$ from $V^2|\int w|^2/d$ by summing the
weights in the two basis coordinates. More explicitly, for
$l\le d/V$ count the $O(1+Vl/d)$ parallel lines and
$O(1+V/l)$ points per line. Otherwise tile by basis
parallelograms of diameter $O(d/l)$ and use the gradient bound
$O(1/V)$ on $O(V^2/d)$ cells. Smooth summation replaces the
integral main term by $d|\mu|^2$ at negligible cost.

There are $\ll Z^2P^{o(1)}$ slopes $\rho$ with $l\le Z$ for
$1\le Z\ll\sqrt d$: a nonzero vector of that length gives at most
$(v_1,d)$ choices, and this gcd divides both coordinates.
For any set of $J$ slopes the number of triples above it is

$$
 \ll P^{o(1)}(J MU/d+\sqrt{J MU}).                         \tag{3}
$$

Indeed count the lattice points
$(m_1,m_2-m_1)$ with $m_2\equiv\rho^2 m_1$, scaling the two
coordinates by $M,U$ respectively. If the shortest scaled length
is $\beta$ the count is $O(MU/d+1/\beta+1)$. The number of slopes
with $\beta\le b\ll1$ is $\ll P^{o(1)} b^2 MU$ for shortest
vectors whose two coordinates are nonzero: a vector $(x,y)$
determines $\rho^2$ modulo $d/(x,d)$, so it gives at most
$(x,d)P^{o(1)}$ choices and $(x,d)\mid y$. A shortest vector on
the vertical axis is impossible at this scale. For a horizontal
shortest vector the unit requirement on $m_1$ is not needed:
if the triple exists then a second, independent, scaled lattice
vector of bounded length exists since $m_1\ne m_2$. Hence
$1/\beta\ll MU/d$ in this case by the determinant. Summing the
bound for other shortest vectors dyadically proves (3), since
$MU/d\gg1$. Apply (3) with $J\ll Z^2P^{o(1)}$ on dyadic shortest
lengths. The summed $V/l$ term is
$\ll P^{o(1)}V(MU/\sqrt d+\sqrt{MU})$, power small relative
to $MU B_0$.

## 4. The resonance lattice

Fix a triple and a nonzero $h$. Set $a_i=2m_i$, $b=a_1-a_2$,
$w_*=a_1\rho\bmod d$ and

$$
 A=\begin{pmatrix}a_1&w_*\\ w_*&a_2\end{pmatrix}.
$$

In the following four-dimensional lattice take integer columns
$z=(z_1,z_2)^t$, $u=(u_1,u_2)^t$ with

$$
 u_2\equiv\rho u_1,\qquad
 a_1(z_1+\rho z_2)\equiv h u_1\pmod d.
 \tag{4}
$$

Thus $Az\equiv hu\bmod d$. Scale $z$ by $T$, $u$ by $V$,
meaning the norm is $\max(|z|/T,|u|/V)$. Denote by $D_h$ the
number of lattice vectors of scaled length $\le P^{2\epsilon}$.
Then

$$
 |S_h|^2\ll B_0 D_h+O(P^{-100}).                           \tag{5}
$$

Indeed difference by $u$ in the two $v$ variables. For each $u$
the residual linear phase is $e_d(h\overline{2m_1}u_1 v_1)$.
Poisson on the $v$ lattice of determinant $d$ costs $V^2/d$
times a rapidly decreasing sum over the shifted dual lattice.
The dual is given by $z/d$ with $z_1+\rho z_2\equiv0\bmod d$,
so the shifted points within $P^\epsilon/V$ are exactly of the
form in (4) up to sign and fixed constants. No inversion of $h$
is involved.

Write $\lambda_1\le\cdots\le\lambda_4$ for the scaled successive
minima. The integral alternating pairing $z\cdot u'-z'\cdot u$
is divisible by $d$ on this lattice by (4), since
$z\cdot u'\equiv (z_1+\rho z_2)u'_1\equiv h\bar a_1u_1u'_1\bmod d$.
This uses only the inverse of $a_1$. Thus
$\lambda_1\lambda_4,\lambda_2\lambda_3\gg1$, by nondegeneracy
and $VT\asymp d$. The standard lattice point bound in fixed
dimension yields

$$
 D_h\ll P^{O(\epsilon)}
     (1+\lambda_1^{-1}+(\lambda_1\lambda_2)^{-1}).
$$

By Cauchy in (2), it suffices to show with a power saving

$$
 \sum_{m_1,m_2,\rho,h} D_h
 \ll P^{-c_2}MU B_0/H,\quad
 MU B_0/H\asymp P^{1+a-4\theta}.                            \tag{6}
$$

We may ignore $P^{O(\epsilon)+o(1)}$ throughout the proof of
(6), taking $\epsilon$ last. The raw number of terms $MUH$
has exponent $3a-1/2$, so choose

$$
 3\theta-1/2 < a+\theta-1/2 < \delta < 3/2-4\theta-2a.
$$

The last gap is positive since $3a+5\theta<2$. It suffices
to treat the first inverse minimum for $\lambda_1<P^{-\delta}$
and the second weight for $\lambda_1\lambda_2<P^{-\delta}$.
Also $a+\theta-1/2<1/18$, so $|h|\le P^{0.06}$.

## 5. One short vector

Group $\lambda_1$ in dyadic intervals $(\lambda/2,\lambda]$
with $\lambda\ll P^{-\delta}$. Put $Z=\lambda T$,
$G=\lambda V$. A nonzero shortest vector $(z,u)$ must have
$z\ne0$, since $|h|V=o(d)$. Thus $Z\gg1$.
Equation (4) implies

$$
 h(u_1^2-u_2^2)-b(z_1u_1+z_2u_2)=j d,\qquad
 |j|\ll P^{O(\epsilon)} U\lambda^2 .                        \tag{7}
$$

Indeed $h u_i^2\equiv a_i(z\cdot u)$, and $HV^2/d\asymp U$.
Completing the squares gives

$$
 (2hu_1-bz_1)^2-(2hu_2+bz_2)^2
   = b^2(z_1^2-z_2^2)+4hjd .
$$

**Generic case.** Suppose this right side and $z_1^2-z_2^2$
are both nonzero. For fixed $b,h,j,z$ the divisor bound gives
$P^{o(1)}$ choices of $u$. Recovering $a_1$ and $w_*$ from
$Az\equiv hu$ with $a_2=a_1-b$ gives at most
$(d,z_1^2-z_2^2)P^{o(1)}$ possibilities: multiply by the
adjugate of the matrix with rows $(z_1,z_2),(z_2,z_1)$ to
determine $a_1$ up to this gcd, then use the square-root bound
for $\rho$. We have

$$
 \sum_{\substack{|z_i|\ll Z\\z_1^2\ne z_2^2}}
 (d,z_1^2-z_2^2)\ll P^{o(1)}Z^2
$$

by separating the two nonzero factors $z_1\pm z_2$.
Consequently the contribution to (6) from $\lambda_1^{-1}$
on this block is bounded, up to the allowed losses, by

$$
 H\min\{MU/\lambda,\ U T^2\lambda+U^2T^2\lambda^3\}
 \ll H(UT^2+MU T^{1/4}).
$$

For the second term compare the bounds at $\lambda=T^{-1/4}$.
The two exponents are $2a+2\theta-1/2$ and
$3a-1/2+\theta/4$, both below $1+a-4\theta$. Indeed
$a<3/2-6\theta$ and $a<3/4-17\theta/8$ follow from Section 1.

**Zero right side.** If $z_1^2\ne z_2^2$ but the right side
vanishes, then
$2h(u_1\mp u_2)=b(z_1\pm z_2)$ for one choice of signs.
Substituting (4) gives
$(1\mp\rho)^2(z_1\mp z_2)\equiv0\bmod d$.
In particular $d\mid b^2(z_1\mp z_2)$. Thus $b$ is a nonzero
multiple of a divisor of $d$ of size $\gg\sqrt{d/Z}$: take
the product of the prime powers required by
$d/(d,z_1\mp z_2)\mid b^2$. The cost is at most

$$
 HMU\sqrt{Z/d}/\lambda \ll HMU T/\sqrt d,
$$

using $\lambda\gg1/T$. This also applies whenever $d\mid b^2 z_i$
for a nonzero coordinate $z_i$.

**Equal absolute coordinates.** Suppose $z_1=z$, $z_2=\pm z$,
$0<|z|\ll Z$. From (4) we have

$$
 h(u_1\mp u_2)=bz,\qquad
 h(u_1\pm u_2)\equiv y z\bmod d,\quad y=a_1+a_2\pm 2w_* .
$$

The first relation is exact since the two sides are $o(d)$.
Moreover $y(2(a_1+a_2)-y)\equiv b^2\bmod d$. Thus if
$s=u_1\pm u_2=0$, then $d\mid b^2z$ as just treated.
Otherwise, for fixed $b,z,h,s$, the congruence

$$
 2(a_1+a_2)hsz\equiv (hs)^2+b^2 z^2\bmod d
$$

gives $O((hsz,d))$ possibilities for $a_1$ since $d$ is odd.
Here $h\mid bz$, and $(hz,d)\le(b,d)(z,d)$ since every
prime dividing $h$ occurs at most once in $d$. Summing first
over $0<|s|\ll G$ and $h\mid bz$ and then over nonzero $b,z$
costs, after the factor $\lambda^{-1}$,

$$
 U ZG/\lambda=U T V\lambda .
$$

The exponent of $UTV$ exceeds that of the target by
$3\theta-1/2<\delta$, so $\lambda\ll P^{-\delta}$ suffices.

## 6. Two short vectors

Group $\lambda_1\lambda_2$ dyadically at
$\Lambda\ll P^{-\delta}$. Choose two independent lattice
vectors realizing the minima. Write $Z,U_*$ for the two-by-two
matrices of their upper and lower coordinates as columns, so

$$
 AZ\equiv hU_*\pmod d,\qquad
 D=\det Z\ll T^2\Lambda,\qquad
 K=\det U_*/d\ll V^2\Lambda/d.
$$

The quantity $K$ is integral by (4). Both upper columns are
nonzero: $\lambda_1\gg 1/T$ as above, hence
$|h|\lambda_2 V\ll |h|\Lambda TV=o(d)$.
We have $D\ne0$: otherwise
the two nonzero upper columns are multiples $l_1,l_2$ of a
primitive vector. The corresponding combination
$h(l_2u^{(1)}-l_1u^{(2)})$ is zero modulo $d$ and has size
$O(|h|\Lambda T V)=o(d)$, contradicting independence.

Put $C=hU_*\operatorname{adj}Z$. As $C\equiv D A\bmod d$
and $|C_{ij}|\ll |h|TV\Lambda=o(d)$, it is exactly symmetric.
Also $|Db|\ll T^2\Lambda U=o(d)$, so $C_{11}-C_{22}=Db$
exactly, giving $h\mid Db$. Now

$$
 (C_{11}+C_{22})^2-4 C_{12}^2=b^2D^2+4h^2dKD .              \tag{8}
$$

If the right side is nonzero, each $b,D,K$ admits only
$P^{o(1)}$ choices of $h$ and $C$. Since $C_{11}\equiv Da_1$
there are at most $O((d,D))$ choices of $a_1$ and the number
of $\rho$ is $P^{o(1)}$. Summing the gcd over nonzero $D$, the
contribution including $\Lambda^{-1}$ is at most

$$
 U T^2(1+V^2\Lambda/d)\ll U T^2 + U d\Lambda .
$$

The second term saves a power by $\Lambda\ll P^{-\delta}$
as in Section 5. If the right side of (8) vanishes then $K\ne0$,
so $\Lambda\gg d/V^2$. Furthermore $d\mid b^2D$, forcing $b$
to be a nonzero multiple of a divisor of $d$ of size
$\gg\sqrt d/(T\sqrt\Lambda)$. Thus the cost is at most

$$
 HMU\,\frac{T}{\sqrt{d\Lambda}}\ll HMU .
$$

This proves (6), hence (2) and (1). All strict margins used
above are uniform on the indicated compact subsets, taking
$\epsilon$ sufficiently small.

## 7. Averaging the strips

Use a family of distinct moduli $d$ per label $r$, as in the
[supply of moduli, (2)](strip-primes.md#1-positive-weights-on-witnesses).
Here are the precise conditions needed, stated separately since
the width may be smaller than in that test. For each $r$ suppose
the moduli have no prime factor below $P^\kappa$ for some fixed
$\kappa>0$. With $D_*=P^{1/2-2\theta}$ and $J=P^{1/4-\theta}$ assume

$$
 \#\{d:f\mid d\}\ll D_*P^{o(1)}(1/f+1/J)
 \quad(f\ge1).
$$

For one label let $X$ be fixed across its moduli. The functions
$W_d$ of $v$ may vary in the families of Section 1. Set

$$
 A_d(s)=\sum_{4s+v^2\equiv0\bmod d} W_d(v),\qquad
 \mu_d=\frac1d\sum_v W_d(v).
$$

In (1) we can replace $F(mn)$ by $\sum_d(A_d(mn)-\mu_d)$
and replace the right side by $P^{-c'}D_* Y V/\sqrt P$
for some $c'>0$. The same holds on summing the resulting bound
over labels. For example a sum over $O(R)$ labels with
$R D_*P^{o(1)}$ total moduli allows the normalization used
in [the Type I bound](strip-mean.md).

First, the moduli excluded by the small-square condition of
Section 1 number at most
$D_*P^{o(1)}(P^{-\kappa}+P^{0.06}/J)$ by the divisor hypothesis.
Here $1/4-\theta>0.06$. For each such modulus the trivial
bound is $P^{o(1)}YV/d$ by fixing $v$, counting the one class
for $mn$, and using the divisor bound. Likewise discarding
$(mn,d)>1$ for each retained modulus costs at most

$$
 P^{o(1)}\sum_{\ell\mid d,\ \ell\ {\rm prime}}
 ((1+V/\ell)(1+Y/d)+(V/d)(1+Y/\ell))
 \ll (YV/d)P^{-\min(\kappa,1/4)+o(1)}.
$$

Indeed a common prime factor divides $v$. Now apply (1).
The principal term gives exactly $\mu_d$ on units. For the
remaining characters, fix $m$ and use Cauchy in the interval
of $n$ of length $O(L)$ imposed by the smooth weight. It
suffices to save a power over $L D_*^2$ in the squared
mean of

$$
 \sum_d\sum_{\substack{\chi\bmod d\\
             \chi^2=\chi_0,\ \chi\ne\chi_0}} c_{d,\chi}(m)\chi(n),
 \qquad |c_{d,\chi}(m)|\ll1 ,
$$

after factoring out $V/\sqrt P$. The characters per modulus
number $P^{o(1)}$. A pair inducing the same primitive character
has common conductor $f\ge P^\kappa$, so for each first term
there are at most $D_* P^{o(1)}(P^{-\kappa}+1/J)$ possible
second terms. Every other product induces a nonprincipal primitive
character of modulus $\ll P$. Its interval sum is
$\ll P^{3/16+o(1)}L^{1/2}$ by the
[Burgess bound with parameter two, opening display](https://arxiv.org/pdf/2511.17778#page=1),
including any induced coprimality restrictions by Möbius
inversion over the extra prime factors. Since $1-a-\theta>3/8$
this saves a power over $L$, proving the assertion.
