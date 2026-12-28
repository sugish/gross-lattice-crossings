# A reduction to distinct minors at the cubic return scale

**Result.** In the primitive, parity-resolved box count of
[the Haar return note, §1](return-haar-v19.md#1-a-box-count), the
contribution of equal leading minors to the high-frequency second
moment saves a power throughout $0<\alpha<2/7$. We can also discard a
whole initial range of denominators, including every repetition of a
reduced fraction across different minors. Both assertions include
arbitrarily large square factors in the minors.

The one estimate still needed for this method is a signed sum over
**different minors and distinct but close fractions**, given in (8).
The reduction does not prove the Haar asymptotic up to $2/7$. At the
endpoint itself the diagonal estimate ceases to save a power.

## 1. Parameters and coefficients

Fix the box $\Omega$, the smooth compactly supported test $\phi$, the
parity $\epsilon$ of $v=(x,y)^t$, and the interval $I$ as in (H2) of
the Haar return note. We use the local radius $R=(2\inf I)^{1/3}$,
comparable to $P^{1/3}$, and set
$$
 \beta=3\alpha,\quad h=(\inf I)^{-\alpha}\asymp R^{-\beta},\quad
 H=Rh,\quad U=R\sqrt h,\quad B=U^2,\quad
 T=H^2U,\quad N=R U^2 .
$$
Here $|I|\asymp N$ and $|I|\le 2N$, with constants depending on the
fixed subdivision parameter. Write $\lesssim$ for an upper bound
allowing $R^{o(1)}$. All powers saved below can depend on $\alpha$.

The blocks $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$
satisfy $((a-R)/H,(b-R)/H,u/U)\in\Omega$, $a,b$ even, $u$ odd, and
$\gcd(a,b,u)=1$. Thus $D=ab-u^2$ is odd, $D=R^2+O(B)$, and the two
eigenvalues of $C$ are comparable to $R$. Put
$Q_C(v)=v^t(\operatorname{adj} C)v$ and $e_d(x)=\exp(2\pi i x/d)$.
For integers $n$ count the solutions
$n+\overline 2 Q_C(v)\equiv0\bmod D$ with weight $\phi(v/U)$ and
$v\equiv\epsilon\bmod 2$. Call this count $F(n)$. A bar denotes
inversion modulo the relevant odd modulus. The summand at the reduced
frequency $j/d$ in the expansion of $F$ is
$$
 A_C(j/d)=D^{-1}\sum_{v\equiv\epsilon\ (2)}
       \phi(v/U)e_d(j\overline2 Q_C(v)),\qquad
 A_D(j/d)=\sum_{\det C=D} A_C(j/d)
 \qquad (d\mid D).
$$
Here and below the sum over $C$ runs over the specified blocks only.
The label $(D,d,j)$ contributes $A_D(j/d)e_d(jn)$, with $j$ a unit
modulo $d>1$. The constant term is denoted by $M_0$.

If $m_D$ counts the blocks of minor $D$, then
$$
 \sum_D m_D\ll T,\qquad
 \sum_D m_D^2\lesssim T+H^4=T(1+H^2/U).
 \tag{1}
$$
For $ab=a'b'$ there are at most $R^{o(1)}$ choices of the second
diagonal pair per block, and $u'=\pm u$. Otherwise the factorization
$(u-u')(u+u')=ab-a'b'$ costs $R^{o(1)}$ choices per quadruple. In
particular $T$ and $H^4$ are comparable at $\beta=2/3$, and $T$
dominates when $\beta>2/3$.

## 2. Square collisions without a squarefree restriction

For any $C$, choose $e\in\mathbb Z^2$ with $A=Q_C(e)$ coprime to $D$.
At each odd prime dividing $D$, primitivity and evaluation at the two
basis vectors and their sum give a nonzero value. Combine these choices
by CRT. Then $s(v)=e^t(\operatorname{adj} C)v$ satisfies
$$
 A Q_C(v)=s(v)^2+D\det(e,v)^2,\qquad
 \ker(s\bmod D)=C\mathbb Z^2 .
$$
Indeed $s(e)=A$ gives surjectivity, and the included sublattice on the
right has index $D$. On a fixed box $[-cU,cU]^2$ large enough to contain
all sums and differences of supported $v$, the map $s\bmod D$ is
injective for large $R$. Distinct points in a common fibre would differ
by a nonzero vector of length $\gg R$, whereas $U=o(R)$.

Write $L(r)$ for the number of integer points in this larger box with
$r\mid s(v)$, for $r\mid D$. We have both bounds
$$
 L(r)\ll U+U^2/r,\qquad L(r)\le D/r .
 \tag{2}
$$
The second follows from injectivity. For the first, write
$s(v)=f x+g y$ and $g_0=\gcd(g,r)$. As $\gcd(f,g_0)=1$, $x$ must
be a multiple of $g_0$ and then $y$ is fixed modulo $r/g_0$. The
count is $O((1+U/g_0)(1+Ug_0/r))$, which suffices even when neither
coefficient is invertible modulo $r$.

For $d\mid D$ let $E_C(d)$ count ordered pairs in the support with
$Q_C(v)\equiv Q_C(v')\bmod d$. This implies
$d\mid s(v-v')s(v+v')$. Take $r=\gcd(d,s(v-v'))$ and $s_1=d/r$.
Then $s_1\mid s(v+v')$, including when the two factors share primes.
As the map to the sum and difference is injective over the integers,
$$
 E_C(d)\le\sum_{r s_1=d} L(r)L(s_1)
     \lesssim U^4/d+U^3,\qquad E_C(D)\lesssim U^2 .
 \tag{3}
$$
The first estimate expands (2). For the second, if $r\le U$, the
product is $O((U^2/r)r)$ by the two different bounds in (2). The
case $s_1\le U$ is symmetric. When both exceed $U$ each factor is
$O(U)$. This is why no block needs to be removed for a large square
divisor. Parity restrictions can only decrease the collision count.

Orthogonality over **all** $j\bmod d$ bounds the sum of the squared
coefficients of one block by $\|\phi\|_\infty^2 d E_C(d)/D^2$.
The full grid modulo $D$ is the disjoint union of its reduced grids,
including zero. By Cauchy–Schwarz over the blocks of each minor,
$$
 \begin{aligned}
 \sum_{j\bmod d}^{*}|A_D(j/d)|^2
    &\lesssim m_D^2 h^2(1+d/U),\\
 \sum_{d\mid D,\ d>1}\sum_{j\bmod d}^{*}|A_D(j/d)|^2
    &\lesssim m_D^2 h .
 \end{aligned}
 \tag{4}
$$
The second estimate uses (3) directly at $D$, rather than summing the
first estimate over the divisors.

For $\beta>1/2$ a [four-dimensional argument](equal-minors-v20.md)
identifies the leading diagonal with signed-permutation pairs,
up to a power-saving additive error on the $Th$ scale.

## 3. The constant and very small denominators

Take $0<\eta<\min(\beta,1-\beta)/100$, $Y=R^\eta$ and
$z=R^{\eta/10}$. The constant coefficient is
$$
 M_0=\frac{Th}{28\zeta(3)}|\Omega|\int\phi+O(Th R^{-\delta})
$$
for some $\delta>0$. Here is the error accounting. For odd content
divisors $r\le Y$, the prescribed parity classes and divisibility by
$r$ give a lattice of period $2r$ in each coordinate. Counting full
cells gives $T|\Omega|/(8r^3)$ with error $O((T/r^3)r/H)$.
The absolute tail of the content sieve costs
$O(T/Y^2+HU/Y+U\log R)$ by (H4), since $u$ is nonzero.
The odd Möbius sum contributes $1/(7\zeta(3))$ after the factor $1/8$.
The parity sum in $v$ is $(U^2/4)\int\phi+O(U)$, and
$R^2/D=1+O(h)$ uniformly.

At primes $p\in I$ all terms with $1<d\le z$ together contribute
$O(Th R^{-\delta})$. For clarity, summing $\phi(v/U)$ on each
specified residue modulo $d$ and parity modulo two gives
$$
 \frac{U^2}{4d^2}\int\phi + O_\phi(U/d).
$$
This follows by comparing the value at one point per square of side
$2d/U$ with the integral on that square, using a bounded gradient and
$O_\phi((U/d)^2)$ squares. The error is uniform in the residue and
in the location of the grid. Thus the coefficient of one block is
$(h/4)(\int\phi) B_C(j,d)+O_\phi(h(h+d/U))$, where
$B_C(j,d)=d^{-2}\sum_{v\bmod d}e_d(j\overline2 Q_C(v))$.
The total error costs $O(Th z^2(h+z/U))$.

For the leading terms use the complete cancellation of
[the Haar return note, §2](return-haar-v19.md#2-the-low-frequencies-cancel-at-primes).
For a square $d>1$, $B_C$ is independent of $j$ and the sum over $j$
at $p$ is $\mu(d)=0$. For nonsquare $d$, scaling the primitive residue
triple by a unit of Jacobi symbol $-1$ changes the sign. Impose
primitivity at primes of $d$ locally and use Möbius inversion at the
remaining odd primes. For $r\le Y$ coprime to $2d$, full cells of side
$2rd$ cancel. The boundary cells cost $O((T/r^3)rd/H)$ points
divisible by $r$, since $2Yz=o(H)$. Summing gives a relative cost
$$
 \ll z^2(z/H+Y^{-2}+(HY)^{-1}+H^{-2}\log R).
$$
All these errors save powers for the stated choice of $\eta$. No
short-interval asymptotic for primes is used.

## 4. An exact spacing identity

For each $I$ choose an integer $n_0$ nearest its midpoint. Put
$\Delta=1/(8N)$ and
$w(m)=(\sin(\pi\Delta m)/(\pi\Delta m))^2$ with $w(0)=1$.
Then $w(n-n_0)\gg1$ on $I$, since $|n-n_0|\le N+1$.
For any finite labelled frequency sum $G(n)=\sum_\theta c_\theta e(n\theta)$,
$$
 \frac1N\sum_{n\in\mathbb Z}w(n-n_0)|G(n)|^2
 =8\sum_{\theta,\theta'} c_\theta\overline{c_{\theta'}}
      e(n_0(\theta-\theta'))(1-\|\theta-\theta'\|/\Delta)_+ .
 \tag{5}
$$
Here $\|\cdot\|$ is distance to the nearest integer and $e(x)=e^{2\pi i x}$.
The triangular factor is the autocorrelation of the interval of length
$\Delta$ on the circle divided by $\Delta$. Its Fourier coefficients
are $\Delta w(m)$ and are absolutely summable. This proves (5)
including the phase from the integer centre. In particular no residual
spacing-error sum is incurred. The price is the signed correlation on
the right. For reduced denominators at most $X$, after equal fractions
are added, distinct fractions have circular spacing at least $X^{-2}$.
Each has $O(1+X^2/N)$ neighbours in (5). The left side is thus
$\ll(1+X^2/N)\sum_\theta |c_\theta|^2$ for the combined coefficients.

## 5. Removing every repeated fraction

Choose
$$
 0<\tau<\min\{1/3,\beta/(6(1-\beta))\},\qquad Q=B H^\tau .
$$
In particular any $0<\tau<1/3$ works for $2/9\le\alpha<2/7$.
Split the remaining frequencies into $z<d\le U$, $U<d\le Q$ and
$d>Q$. Bound their moments separately, using the triangle inequality
in weighted $L^2$.

Let $T_d=\sum_{d\mid D} m_D$. Uniformly,
$T_d\lesssim T/d+T/H$. Indeed for each $a,u$ the congruence
$ab\equiv u^2\bmod d$ admits $O(1+H\gcd(a,d)/d)$ values of $b$,
and the sum of $\gcd(a,d)$ over $a$ is
$\ll\sum_{r\mid d} r(1+H/r)\lesssim d+H$.
For $z<d\le U$, the triangle inequality in the $j$-norm and (4)
bound the combined energy at $d$ by $\lesssim h^2 T_d^2$.
Using (5), $U^2/N=1/R$ and $\sum_d T_d\lesssim T$, this range
costs at most
$$
 \lesssim z^{-1}+H^{-1}
$$
in the moment divided by $(Th)^2$.

For $U<d\le Q$, at most $O(1+B/d)$ different minors can give a
particular reduced fraction. Cauchy–Schwarz, (4) and the divisor
bound give combined energy at most
$$
 \lesssim h^2\sum_D m_D^2 \sum_{d\mid D,\ U<d\le Q}
                  (1+B/d)d/U
 \lesssim h^2(T+H^4) Q/U .
$$
Since $Q^2/N=H^{1+2\tau}$, the normalized cost in (5) is
$$
 \lesssim H^{3\tau-1}(1+H^2/U)
       \ll H^{3\tau-1}+R^{3\tau(1-\beta)-\beta/2}.
 \tag{6}
$$
Both exponents save a power. When $d>Q$ the interval containing
the minors has length $O(B)<d$ for all sufficiently large $R$.
Each reduced fraction then identifies a unique minor.

## 6. What remains

Write $\mathcal L_I$ for the reduced labels $(D,d,j)$ with $d>Q$.
For such a label $l$ put $\theta_l=j/d$ and $c_l=A_D(j/d)$.
The equal-frequency contribution in (5), without its factor eight and
normalized by $(Th)^2$, is
$$
 \frac{\sum_{l\in\mathcal L_I}|c_l|^2}{(Th)^2}
  \lesssim \frac{T+H^4}{T^2 h}
  =\frac1{Th}+\frac1{H^2}
  \asymp R^{-3+7\beta/2}+R^{-2+2\beta}.
 \tag{7}
$$
The first inequality is (4) and (1). Distinct frequencies of the same
minor have spacing at least $1/D>\Delta$ since $N/D\asymp H\to\infty$.
Consequently all other nonzero terms are in the real signed sum
$$
 \mathcal C_I =
 \sum_{\substack{l,l'\in\mathcal L_I,\ D\ne D'\\
                    0<\|\theta_l-\theta_{l'}\|<\Delta}}
 c_l\overline{c_{l'}} e(n_0(\theta_l-\theta_{l'}))
      (1-\|\theta_l-\theta_{l'}\|/\Delta).
 \tag{8}
$$
The pairs are ordered. Equivalently the least absolute residue of
$jd'-j'd$ modulo $dd'$ lies strictly between $0$ and $dd'/(8N)$
in absolute value. Also $D/d\ll h^{-1}H^{-\tau}$.

**Sufficient remaining estimate.** For some $\kappa>0$ require only
$$
 \sum_I \frac{N_I}{(T_I h_I)^2}\,\mathcal C_I
       \ll P^{1-\kappa}
 \tag{9}
$$
as a one-sided upper bound, for each fixed choice of box, parity, test
and subdivision parameter. All scales inside the sum are local to $I$.
Equations (5) and (7) show that this upper bound is also necessary for a
power saving in the aggregate weighted high-frequency second moment,
up to changing $\kappa$. No such necessity is claimed for a count
restricted to primes.

Indeed $\sum_I N_I\ll P$. The terms (6), (7) and the first range in
§5 therefore cost $O(P^{1-\delta})$ in the sum of squared errors
normalized pointwise by $(T_I h_I)^2$. For primes, add §3. By (9)
the same bound holds for the remaining range after decreasing
$\delta>0$. Thus outside $O(P^{1-\delta/2})$ primes we have
$F(p)=M_0+O(T_I h_I P^{-\delta/4})$. This gives the box asymptotic
in aggregate over the subdivision and hence (H1) by the finite
bracketing and multiplicity argument in
[§§4–5](return-haar-v19.md#4-which-matrices-are-in-the-window).
A separate bound $\mathcal C_I\ll (T_I h_I)^2 R^{-\kappa}$ for
each $I$ would give exceptional-set control on each interval.

## 7. Scope and comparisons

The estimates here retain the signed block coefficients in (8).
[Baker, Munsch and Shparlinski](https://arxiv.org/abs/2103.12659)
treat large sieves for sparse moduli using additive energies, and
[Baier, Corrigan, Lynch and Zhao](https://arxiv.org/abs/2611.38704v2)
study polynomial moduli. A uniform estimate in arbitrary coefficients
loses the information in (8), as the
[concentration example](return-v19.md#6-why-an-estimate-uniform-in-the-coefficients-cannot-save-the-factor-r)
illustrates. Work on [large square divisors in short intervals](https://arxiv.org/abs/2401.13981)
concerns a separate counting problem. Here (3) keeps every primitive
block, including those with large square divisors. These comparisons
do not establish priority.

## 8. Formal scope

[DiagonalSplit](../../lean/GrossCrossings/Directional/DiagonalSplit.lean)
checks the product decomposition and the injection into a union of
kernel products. [DiagonalKernel](../../lean/GrossCrossings/Directional/DiagonalKernel.lean)
proves the $D/r$ bound in (2) given injectivity.
[DiagonalSlice](../../lean/GrossCrossings/Directional/DiagonalSlice.lean)
proves the first bound in (2) by coordinate slicing, including
nonunit coefficients.
[DiagonalDivisor](../../lean/GrossCrossings/Directional/DiagonalDivisor.lean)
gives the product estimate at every divisor.

Here $W$ denotes a finite set containing the sums and differences,
inside an integer rectangle with coordinate spans at most $L\ge1$.
This $L$ is a fixed multiple of $U$ rounded up in the application.
The inequalities behind (3) take the explicit forms
$$
 d E_C(d)\le \tau(d)(L^4+15L^3d),\qquad
 E_C(D)\le 16\tau(D)L^2,
$$
where $\tau(n)$ in this display counts the positive divisors of $n$.
[DiagonalBlock](../../lean/GrossCrossings/Directional/DiagonalBlock.lean)
proves both estimates directly for the integral binary form
($\mathtt{divisor\_form}$ and $\mathtt{full\_form}$), given a unit
value. For the full modulus it proves injectivity from the explicit
inequality $2L\max(|a|,|b|,|u|)<D$, automatic here for large $R$.
The analytic estimates and passage to the geometric count in this
note use paper arguments.
