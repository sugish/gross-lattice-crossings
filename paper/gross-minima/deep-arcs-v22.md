# Extending the removable arcs by separating the coprime phase

Use the [setup of (A1)](arcs-v22.md). Put $1\le L\le H^{1/2}$.
The test, parity and boxes are fixed, $4/7\le\beta\le6/7$,
$H^{7/3}\ll R\ll H^7$, $U^2=B=RH$, $h=H/R$, $Z_0=R/H^2$,
$T=H^2U$, and $\Delta=1/(8RB)$. In particular $U\gg H^{5/3}$.
Write $\lesssim$ for a bound up to $R^{o(1)}$.

**Proposition.** For ordered block pairs with distinct minors $D,E$ and
retained full-grid fractions $\theta=j/D,\theta'=j'/E$, we have
$$
 \sum_{\substack{0<\|\theta-\theta'\|\le\Delta\\
              \min(W(\theta),W(\theta'))\le HL}}
       |R A_C(\theta)|\,|R A_{C'}(\theta')|
      \lesssim T^2(H+L^4),\qquad
 W(\theta)=\min_{\substack{q\in\mathbb Z_{\ge1}\\ c\in\mathbb Z}}
       \max(q,BH|q\theta-c|).
 \tag{DA1}
$$
Hence one can delete the arcs up to $H^{3/2-\epsilon}$ in the
[original sum (8)](diagonal-v20.md#6-what-remains) with a power saving
against $(Th)^2$ for any fixed $0<\epsilon<1/2$. This is a deletion
before forming the weighted gaps. It leaves the complement open.
[Section 5](#5-bands-below-h) removes the $H$ term from the bound.

## 1. Two counts for a partner

For a matched pair, $W(\theta')\le(1+BH\Delta)W(\theta)$ by using
the same $q$ and adjusting the integer translate. By symmetry and
$2|xy|\le |x|^2+|y|^2$ we may count partners against the source square
with $W(\theta)\le 2HL$. Matches having either size at most $2H$ are
already covered by (A1) with a fixed constant. Use dyadic bands
$H\le Y\le 2HL$, $Y\le W(\theta)<2Y$, and choose one minimizing
$(q,c)$ per label. Then $(q,c)=1$, $q\le2Y$, and
$$
 s=qj-cD,\qquad 0<|s|\ll Y Z_0,\qquad r=(q,s)=(q,D).
$$
Here $s\ne0$ since the reduced denominator is $>BH^\tau$.
In particular $r$ is odd. Split $s$ into dyadic intervals of one
sign with $S\le|s|<2S$.

At each source the number of partners is bounded by each of
$$
 \lesssim TL/H,\qquad \lesssim TY/(Hq). \tag{DA2}
$$
Indeed $\|E\theta\|\ll1/H$ gives an integer $z=cE+s-nq$ with
$|z+s(E-D)/D|\ll q/H$, so there are $O(Y/H)$ choices. For each,
$E=a'b'-x^2$ is fixed modulo $q$. At fixed $a',x$ the available
$b'$ lie in an interval of length $O(Hq/Y)$, using the original
box and the inequality with $z$ fixed. As in
[the partner count](arcs-v22.md#4-returning-to-the-original-sum),
summing $O(1+H(a',q)/Y)$ over $a'$ costs
$\lesssim H+H(H+q)/Y\ll H$. This gives the first estimate.

For the second, let $E_0$ be the required residue of $E$. At fixed
$a',b'$ the number of $x$ is
$\lesssim(U/q)\sqrt{(a'b'-E_0,q)}$, since $q\ll U$.
This uses the prime-power root bound, including at most four unit
roots at powers of two after removing any square factor. Uniformly
in $z_0$ and $d\ll H^{3/2}$,
$$
 \sum_{a',b'}\sqrt{(a'b'-z_0,d)}\lesssim H^2+H\sqrt d\ll H^2.
 \tag{DA3}
$$
Indeed for each $l\mid d$ and fixed $a'$ there are
$O(1+H(a',l)/l)$ possible $b'$ for the congruence modulo $l$.
Sum over $a'$ using $\sum_{a'}(a',l)\lesssim H+l$, multiply by
$\sqrt l$ and sum over divisors. This proves the second estimate
in (DA2), since each block allows at most one partner numerator.

## 2. Separating the finite sum

Put $M=S\sqrt h$. In the [Poisson expansion](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
the finite factor is
$$
 G(m)=\sum_{v\bmod 2q,\ v\equiv\varepsilon\ (2)}
        e_{2q}\big(c v^t Fv + m^t v\big),
 \quad F=\operatorname{adj}C,\qquad e_d(x)=\exp(2\pi i x/d).
$$
The bound $|R A_C|\ll(\sqrt r/S)(1+M+M^2/r)$ still holds.
When $SH/q\gg1$ use the proof of (S4). For $SH/q\ll1$ the integral
is bounded at zero and the other modes are rapidly decreasing in
$U|m|/q$ by integration by parts, with $U/q\gg H^{1/6}$.
Thus $|R A_C|\ll H\sqrt r/q\ll\sqrt r/S$ in this case.

If $M<r$, the square is $\ll r(S^{-2}+h)$. At fixed $C$ sum
over $r\mid D$, $O(Y/r)$ choices of $q$, $O(S/r)$ nonzero multiples
$s$ of $r$ and at most $r$ values of $j$ for each $q,s$.
This costs $\lesssim Y(1/S+Sh)\ll YL$ per block.
The same bound applies to the axes in the expansion below, since
their size is $O(\sqrt{rh})$. By the first bound in (DA2)
these terms cost $\lesssim T^2L^3$ in (DA1).

Now $M\ge r$, hence $SH/q\gg h^{-1/2}/L\gg H^{1/6}$.
Write $q=q_1q_2$, with $q_1$ the largest divisor coprime to $2s$.
At fixed $q,r$ this splitting is fixed: $q_2$ contains the full
prime powers of $q$ whose primes divide $2r$. Thus $r\mid q_2$.
The simultaneous restrictions in the next computation are
$$
 a,b,q,r\ \text{fixed},\qquad
 u\bmod q_2,\quad s\bmod q,\quad c\bmod q_2\ \text{fixed}.
 \tag{DA4}
$$
Take a rectangle of this kind containing an eligible label.
In particular $D=ab-u^2$ is fixed modulo $q_2$, and $cD\equiv-s\bmod q_2$
has at most $r$ solutions for $c\bmod q_2$. Modulo $q_1$ the entry
$D$ can vary. At eligible points it is a unit there and
$c\equiv-s\overline D\bmod q_1$ is determined. Together these data
determine at most one $j\bmod D$ at each $u,s$.

Write $P=c v^t Fv + m^t v$. By CRT the finite sum factors into
the sums of $e_{q_1}(\overline{2q_2}P)$ over $v\bmod q_1$ and of
$e_{2q_2}(\overline{q_1}P)$ over $v\bmod 2q_2$ of the specified parity.
The latter factor $G_2(m)$ is fixed on (DA4): changes of $u$ by
$q_2$ alter $v^t Fv$ by multiples of $2q_2$, and $v^t Fv$ is even.
In the odd unit factor, completing the square gives
$$
 G(m)=G_2(m)\,\gamma\,e_{q_1}(\kappa m^t C m),\qquad
 |\gamma|=q_1,\quad
 \kappa=\overline{8q_2s}\pmod{q_1}.
 \tag{DA5}
$$
Indeed the constant is $-\overline{8q_2 cD}\,m^tCm\bmod q_1$.
The remaining homogeneous sum has squared modulus $q_1^2$ by
differencing, since $2cF$ is invertible there. Take $\kappa=0$
and $\gamma=1$ when $q_1=1$. Crucially $\kappa$ is constant on
(DA4) as $s$ varies, and $\gamma/q_1$ is independent of $m$,
so it drops out of the squared modulus. We have
$|G_2(m)|\ll q_2\sqrt r$ by the original Gauss bound.

There is a further support restriction:
$$
 G_2(m)\ne0\quad\Longrightarrow\quad C m\equiv0\bmod r .
 \tag{DA6}
$$
At any eligible point translate $v$ in $G$ by $2(q/r)Cw$ for integral
$w$. The quadratic part of the exponent changes by an integer,
using $FC=D I$ and $r\mid q,D$. The linear part changes by
$m^tCw/r$, proving the claim. The condition stays fixed in (DA4).
The kernel lattice has index $r$ by primitivity of $C$ and $r\mid D$
(Smith factors $1,D$). Consequently its disk of radius $O(M)$
contains $O(1+M+M^2/r)=O(M^2/r)$ points by slicing.

## 3. A rectangle with two different strides

By [the translated integral computation (A3)](arcs-v22.md#1-a-band-estimate-on-the-source-grid)
and (DA5), the nonaxis sum after extracting $\sqrt r/S$ and the
common unit phase $\gamma/q_1$ is, to negligible error,
$$
 V(u,s)=\sum_{\substack{|m|\le c_4 M\\P_m=m_1m_2\ne0}}
 b_m(u/U,s/S)
 e\left(\left(\frac{\kappa}{q_1}-\frac1{8qs}\right)m^t C m\right).
 \tag{DA7}
$$
Here $b_m$ includes $G_2(m)/(q_2\sqrt r)$, which is fixed on (DA4)
and vanishes off (DA6). All first and mixed first derivatives of
$b_m$ in the indicated variables are bounded. Indeed the translation
$Cm/(2sU)$ and the change of variables
$z=((|s|/S)RC^{-1})^{1/2}x$ in (A3) keep the phase of the integral
fixed and the transformed test uniformly smooth. The tail is negligible
by the power lower bound on $SH/q$. Extend these amplitudes to the
whole rectangle using the fixed $G_2$ and $\kappa$. The extension
agrees with the sum in modulus on the eligible points. Elsewhere
we only need its square to be nonnegative.

At any $s_0$ in the chosen progression, the coefficient of $P_m$
on advancing $u$ by $q_2$ at $s=s_0$ is
$$
 \frac{a_*}{4s_0},\qquad
 a_*=\frac{8\kappa q_2s_0-1}{q_1}\in\mathbb Z,\qquad (a_*,4s_0)=1 .
 \tag{DA8}
$$
The inverse defining $\kappa$ gives integrality and the numerator
is coprime to $4s_0$. We need $s_0$ to be an actual integer on this
progression. A real midpoint would not suffice.

For $S<UL$ keep $s$ fixed, taking $s_0=s$. Each product residue
modulo $4|s|$ contains $O(1+M^2/S)=O(L)$ possible products,
each with divisor multiplicity since the axes were removed.
Using (DA6) and orthogonality on full periods gives
$$
 \sum_{u\ {\rm on\ progression}}|V(u,s)|^2
 \lesssim (U/q_2+S)L M^2/r
 \ll (U/q_2) M^2 q_2 L^2/r .                                   \tag{DA9}
$$
As in [the short rectangle estimate](wide-arcs-v22.md#2-shorter-rectangles-in-the-two-progressions),
one can extend an incomplete period by positivity for constant
coefficients. For the varying amplitudes integrate the derivative
and apply the constant bound on subintervals in the $\ell^2$ norm.

For $S\ge UL$ split each $s$ progression into $O(UL/q)$ intervals of
width at most $J_0=qS/(UL)\ge q$. In each nonempty piece choose an
$s_0$ on the progression in the piece. We prove
$$
 \sum_{u,s\ {\rm in\ rectangle}}|V(u,s)|^2
 \lesssim (U/q_2)(S/(UL)) M^2 q_2 L^2/r .                       \tag{DA10}
$$
Expand $1/s$ about $s_0$. The CRT part of the phase is already
linear in $u$ and constant in $s$ on the progression. Up to a
constant depending on $m$, retain
$$
 \left(\frac{2\kappa}{q_1}-\frac1{4qs_0}\right)uP_m
 +\frac{R N_m(s-s_0)}{8qs_0^2},
 \qquad N_m=m_1^2+m_2^2 .
$$
As in (W4), the remainder and its first and mixed first derivatives
in $u/U,(s-s_0)/J_0$ cost
$$
 \ll\frac{UM^2J_0}{qS^2}+\frac{RM^2J_0^2}{qS^3}
 =\frac{M^2}{SL}+\frac{HqS}{U^2L^2}\ll1 ,
$$
since $S\ll L R/H$ and $q\ll HL$. Absorb its exponential into
the amplitudes. After expanding the square and dividing by
$(U/q_2)(S/(UL))$, two partial summations give weights bounded by
a constant times
$$
 b(t)c(k)=
 \min\left(1,\frac{q_2}{U\|a_* t/(4s_0)\|}\right)
 \min\left(1,\frac{UL}{S\|R k/(8s_0^2)\|}\right),
$$
with $t=P_m-P_{m'}$, $k=N_m-N_{m'}$ and value one at zero distance.
The two strides used here are $q_2$ for $u$ and $q$ for $s$.

For **each** residue $t_0$ or $k_0$ modulo $r$ and $|t|,|k|\ll M^2$,
$$
 \sum_{t\equiv t_0\ (r)} b(t)\lesssim \frac{L q_2 S}{rU},
 \qquad
 \sum_{k\equiv k_0\ (r)} c(k)\lesssim \frac{M^2 UL}{r S}.
 \tag{DA11}
$$
Indeed $r\mid s_0$ and (DA8) permutes residues modulo $4|s_0|$.
The first sum is bounded by $\lesssim L(1+q_2 S/(rU))$
by harmonic summation on a grid of spacing $r/(4|s_0|)$,
and $q_2 S/(rU)\ge1$. In the second sum the phase crosses
$O(1+R M^2/S^2)=O(H)$ unit intervals, each costing
$\lesssim1+UL S/(Rr)$. Since $S\ge UL$ and $r\ll HL$,
$UL S/(Rr)\gg1$. This proves (DA11).

To gain the factor $1/r$, take the dot product of (DA6) with
$(m_2,m_1)$ and subtract the equation for $m'$. Thus
$$
 (a+b)t+u k\equiv0\pmod r .
$$
This congruence is fixed on (DA4) and primitive: a prime dividing
$a+b,u,r$ divides $ab-u^2$, hence divides $a,b,u$, impossible at
the eligible block. There are therefore exactly $r$ allowed residue
pairs modulo $r$. When $k+2t$ and $k-2t$ are both nonzero, the
two factorizations
$(m_1\pm m_2)^2-(m_1'\pm m_2')^2=k\pm2t$
give divisor multiplicity for fixed $t,k$. Summing (DA11) over
the $r$ pairs costs $\lesssim M^2 q_2 L^2/r$.
If one right hand side vanishes, the multiplicity is $\lesssim M$.
Using $c(k)\le1$, sum $b(t)$ over all classes at cost
$\lesssim M Lq_2 S/U\ll M^2 q_2 L^2/r$, since $M=SH/U$
and $r\ll HL$. If both vanish, each supported $m$ gives at most
four $m'$ and there are $O(M^2/r)$ choices of $m$. This proves (DA10).

## 4. Summing the remaining bad factors

At fixed $a,b,q,r$, there are $\lesssim (q_2/r)\sqrt{(ab,r)}$
possible progressions for $u$ by $u^2\equiv ab\bmod r$.
By (DA3) the square-root factor costs $\lesssim1$ on average
even for $r>H$. Each permits at most $r$ classes of $c$ per
$s$ class. For (DA9) take $O(S/r)$ actual nonzero multiples $s$
of $r$. In (DA10) take at most $q/r$ residue classes of $s$ and
$O(UL/q)$ pieces per class, giving the factor
$(q/r)(UL/q)(S/(UL))=S/r$ again. Thus at fixed $q,r,S$ the
nonaxis square sum over source labels, divided by $T$, is
$$
 \lesssim
 \frac r{S^2}\frac{q_2}{r}\,r\,\frac S r
 \frac1{q_2}\frac{M^2 q_2 L^2}{r}
 =\frac{q_2}r S h L^2 .
$$
Use the second bound in (DA2). The cost divided by $T^2$,
at fixed $Y,S$, is bounded up to subpowers by
$$
 \frac YH S h L^2 \sum_{q\le 2Y}\frac1q\sum_{r\mid q}\frac{q_2}r
 \lesssim L^4.
$$
Indeed $Y/H,Sh\ll L$. Writing $d=q_2$ gives $r\mid d$ and
$\operatorname{rad}(d)\mid 2r$. Summing $1/q_1$ first and dropping
extra restrictions gives a bound on the double sum of
$$
 O(\log(2Y))\sum_{d\le2Y}\frac{2\tau(d)}{\operatorname{rad}(d)}
 \lesssim1.
$$
For every $\eta>0$ the infinite sum with an extra $d^{-\eta}$
converges by the Euler product with factors
$1+p^{-1}\sum_{j\ge1}(j+1)p^{-j\eta}=1+O_\eta(p^{-1-\eta})$.
This proves the subpower estimate. Summing the bands, the small
frequencies and axes, and the original (A1) gives (DA1).

The conclusion concerns the original signed sum by an absolute
bound. It supplies no power saving on the unrestricted nonzero
shift sum for the surviving labels.

## 5. Bands below H

In fact the right side of (DA1) can be replaced by $T^2L^4$ up to
subpowers. If the smaller endpoint has $W\le2H$, both have $W\le4H$
for large $R$. Set $L=1$ and use dyadic bands $1\le Y\le4H$.
Now $|z|\ll Y/H$ gives $O(1)$ choices even for $Y=o(H)$. The first
count in (DA2) costs $\lesssim H+H(H+q)/Y\ll H^2/Y$ at fixed
$x,z$ since $q\le 2Y$. The second count still uses (DA3).
The partner bounds are therefore $\lesssim T/Y$ and $\lesssim T/q$.

The small-$M$ terms and axes cost $\lesssim TY$ before the first
partner bound, giving $\lesssim T^2$ in total. For the remaining
terms the rectangle estimates only require the upper bounds
$q\ll H$ and $Sh\ll1$ when $L=1$. After division by $T^2$,
the second partner bound therefore gives a cost
$$
 \lesssim Sh\sum_{q\le2Y}\frac1q\sum_{r\mid q}\frac{q_2}r
 \lesssim Y/H\ll1 .
$$
This includes $Y=1$. Summing all bands proves the stronger bound.
The period calculation in (DA8) is also checked in
[ShiftModulus](../../lean/GrossCrossings/Directional/ShiftModulus.lean).
