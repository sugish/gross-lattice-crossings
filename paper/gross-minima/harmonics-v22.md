# A positive lower bound for the full signed sum at the endpoint

At $\beta=6/7$ there is a fixed box, parity and smooth vector test
for which the **whole** [signed sum (8)](diagonal-v20.md#6-what-remains)
stays positive, bounded away from zero. This includes the actual
partner coefficient, every allowed reduced denominator, and all
multiplicities. The equal-minor contribution is removed in full.
The earlier [shared-entry construction](mixed-v20.md#2-an-unweighted-lower-bound)
gives a lower bound on a selected family of pairs. Here the key
additional step is to control what the other pairs can subtract.

This is an integer second-moment result. The exponent $\beta=6/7$
is outside the open interval in the prime-counting reduction.
The result does not preclude cancellation there or decide a law on primes.

## 1. The endpoint statement

Use the [local parameters and primitive blocks](diagonal-v20.md#1-parameters-and-coefficients)
$$
 h\asymp R^{-\beta},\qquad H=Rh,\quad U=R\sqrt h,\quad T=H^2U,\quad
 N=RU^2=R^2H,\quad \Delta=1/(8N),\quad Q=U^2H^\tau ,
$$
where $0<\tau<1/3$. Fix the comparison constants for $h$.
Take any integer $n_0$ with $|n_0-R^3/2|\le N+1$.
Put $\nu(n)=\Delta\operatorname{sinc}^2(\Delta(n-n_0))$,
where $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$ with value one
at zero. Write $\|f\|^2=\sum_{n\in\mathbb Z}\nu(n)|f(n)|^2$.
The notation $\lesssim$ allows $R^{o(1)}$ losses.

Write $C=(a,u;u,b)$ for the symmetric block with $a,b$ even, $u$ odd,
$\gcd(a,b,u)=1$, $D=ab-u^2$, and $q_C(v)=v^t(\operatorname{adj}C)v/2$,
an integer. Use $w(v)=\mathbf1_{v\equiv\epsilon\bmod2}\phi(v/U)$.
For each $C$ let
$$
 F_C(n)=\sum_v w(v)\mathbf1_{D\mid n+q_C(v)},\qquad
 F_D=\sum_{\det C=D}F_C,\qquad F=\sum_D F_D .
$$
In particular, with $c_d(k)=\sum_{j\bmod d}^*e(jk/d)$ and
$e(x)=\exp(2\pi i x)$, the entire reduced grid at $d\mid D$
contributes
$$
 \frac1D\sum_v w(v)c_d(n+q_C(v)).
 \tag{Harm1}
$$
This follows by splitting the additive indicator according to the
reduced denominator, including $d=1$. It keeps the shift of every
norm. For $L=\lfloor H\rfloor$, split each function into $P,M,G$
at $d\le L$, $L<d\le Q$, $d>Q$, respectively, retaining subscripts
as needed. Set
$$
 B_0=\sum_D\|F_D\|^2,\qquad B_G=\sum_D\|G_D\|^2 .
$$
The [triangle identity (5)](diagonal-v20.md#4-an-exact-spacing-identity)
has Fourier kernel $e(n_0\xi)(1-\|\xi\|/\Delta)_+$ for this normalization.
Within a single minor every distinct frequency is separated by at
least $1/D>\Delta$. Hence $B_G\le B_0$. Across distinct minors
$D,E$, equal reduced labels above $Q$ are impossible as their
denominator would divide $D-E=O(U^2)$. Thus exactly
$$
 \mathcal C_I=\|G\|^2-B_G .
 \tag{Harm2}
$$

**Theorem.** Let $\beta=6/7$. Fix a nonnegative smooth function
$\phi_*$ supported in $[1/2,3]^2$ and equal to one on $[1,2]^2$.
For $c>0$ use $\phi(z)=\phi_*(z/c)$, both entries of $v$ odd, and
the box
$$
 0<a-R<cH,\qquad 2cH<b-R<3cH,\qquad cU<u<2cU .
$$
There are positive constants $c_0,\kappa$ such that for every fixed
$0<c<c_0$ and all sufficiently large $R$ depending on $c$,
uniformly in the specified $n_0$,
$$
 \mathcal C_I\ge\kappa c^6 Th .
 \tag{Harm3}
$$
Here $Th=R^3h^{7/2}\asymp1$. In particular a power saving after
division by $(Th)^2$ fails for these data.

## 2. Proof of the theorem

**A surplus above the whole equal-minor term.** By the
[primitive count](return-haar-v19.md#1-a-box-count), the number of blocks is
$(1+o_c(1))c^3T/(7\zeta(3))$. Discard repeated minors for the
construction of witnesses only. Equal products $ab=a'b'$ give
$a+b-a'-b'=O(H^2/R)=o(1)$, so the sums agree. The separate
diagonal intervals and the sign of $u$ force the same block if
the minors also agree. For unequal products, factor
$(u-u')(u+u')=ab-a'b'$. The lost blocks number $\lesssim H^4=o(T)$.
Cauchy over the $O(cH)$ first entries gives
$\gg c^5T^2/H$ ordered pairs of surviving blocks with common $a$
and different minors, after deleting the $O(T)$ self-pairs.

For $C=(a,u;u,b)$ and $C'=(a,x;x,\ell)$ in this family, every odd
$y$ in $(cU,2cU)$ gives
$$
 2n=(ab-u^2)\ell-(bx^2-2uxy+ay^2)
    =(a\ell-x^2)b-(\ell u^2-2xuy+ay^2).
$$
The two vectors $(x,y)$ and $(u,y)$ have weight one. Their products
count separately even if $n$ repeats. As $n-R^3/2=O(cN)$ uniformly
for $c<1$, taking $c$ sufficiently small gives $|n-n_0|\le2N$ and
$\nu(n)\gg1/N$. All remaining products of **full** counts are
nonnegative. In particular, for some $k_1>0$ independent of $c$,
$$
 \|F\|^2\ge B_0+k_1c^6(T^2/H)U/N=B_0+k_1c^6 Th .
$$
Both $F$ and $B_0$ here include the discarded blocks and all pairs
of different blocks at a common minor.

**The low grid.** Each reduced label at $d\le L$ has distance at
least $1/(L\max D)>\Delta$ from every different label on any grid.
Thus $\|F-P\|^2=\|F\|^2-\|P\|^2$. We show
$\|P\|^2\le k_2c^{10}(Th)^2+o_c(1)$ with $k_2$ independent of $c$.

For a unit $j\bmod d$, the coefficient $A_C(j/d)$ has size
$\ll c^2h/\sqrt d$ for all $d\mid D$, $d\le L$, including zero at
$d=1$. Indeed, summing the smooth weight in a residue class modulo
$d$ with the given parity gives
$(cU)^2\int\phi_* /(4d^2)+O(cU/d)$ by comparison with the integral
on cells of side $2d/(cU)$. The normalized complete quadratic sum
has modulus $d^{-1/2}$ by [the primitive Gauss calculation](return-haar-v19.md#2-the-low-frequencies-cancel-at-primes).
The total cell error is $O(cUd/D)$, absorbed since $H^{3/2}/U=o(1)$
and $c$ is fixed.

Let $T_d$ count blocks with $d\mid D$. For $d\le cH$,
$T_d\ll c^3T\tau_0(d)/d$, with $\tau_0$ the divisor count.
Indeed each $a,u$ leaves $O(1+cH\gcd(a,d)/d)$ choices of $b$
and $\sum_a\gcd(a,d)\ll cH\tau_0(d)$ by expanding over divisors.
For $cH<d\le L$ use the same argument with all side lengths
enlarged to $O(H),O(H),O(U)$. This gives $T_d\ll T\tau_0(d)/d$.
Combine the coefficients at the same reduced label before squaring.
The low-grid orthogonality gives
$$
 \|P\|^2\ll c^4 h^2\sum_{d\le L}T_d^2
 \ll (Th)^2\left(c^{10}\sum_{d\ge1}\frac{\tau_0(d)^2}{d^2}
 +c^4\sum_{d>cH}\frac{\tau_0(d)^2}{d^2}\right).
$$
The second series tends to zero at fixed $c$ and the first converges.

**The middle grid and subtraction.** The estimates in
[the denominator reduction](diagonal-v20.md#5-removing-every-repeated-fraction)
give
$$
 \|M\|^2/(Th)^2
 \lesssim H^{-1}+H^{3\tau-1}(1+H^2/U).
$$
For clarity, on $L<d\le U$ the spacing exceeds $\Delta$ and
the combined squared mass at $d$ is $\lesssim h^2 T_d^2$.
Here $T_d\lesssim T/H$ and $\sum_d T_d\lesssim T$.
On $U<d\le Q$ the squared mass is
$\lesssim h^2(T+H^4)Q/U$ before the spacing cost $O(1+Q^2/N)$.
These estimates apply at equality $\beta=6/7$ and give
$\|M\|\ll_c R^{-\sigma}$ for some $\sigma>0$.
Also $B_0\lesssim h(T+H^4)\lesssim1$, by the
[full-grid bound](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction)
and Cauchy within each minor. Subpowers here are harmless.

Choose $c_0$ so $k_2c^{10}(Th)^2\le k_1c^6Th/4$ uniformly.
For each fixed smaller $c$ and large $R$,
$\|F-P\|^2\ge B_0+k_1c^6Th/2$.
Since $G=F-P-M$,
$$
 \|G\|\ge\sqrt{B_0+k_1 c^6Th/2}-\|M\|.
$$
The right side is positive and squaring it costs only $o_c(1)$,
since $\sqrt{B_0}\le R^{o(1)}$. Now subtract **all** of $B_G\le B_0$
using (Harm2), proving (Harm3).

## 3. Extracting the permutation contribution

Now take any of the fixed boxes and real smooth compactly supported
tests in the original setup, any prescribed vector parity, and
$1/2<\beta\le6/7$. Write
$$
 M(C,v,\ell)=
 \begin{pmatrix}C&v\\v^t&\ell\end{pmatrix}.
$$
Let $\mathcal P$ be the ordered tuples $(C,v,C',v')$ in the supports,
$D=\det C\ne E=\det C'$, for which there exist even integers
$\ell,\ell'$ such that $M(C',v',\ell')$ is a conjugate of
$M(C,v,\ell)$ by a signed permutation matrix of size three. Count
each tuple once. Define
$$
 n_*=\ell D/2-q_C(v)=\ell'E/2-q_{C'}(v').
$$
The leading edge must change since $D\ne E$, so both last diagonals
are among the prescribed diagonal entries of the other block.
In particular $n_*=R^3/2+O(N)$. Any two choices differ in $n_*$
by a multiple of $L_*=DE/\gcd(D,E)$. Since
$\gcd(D,E)\le |D-E|\ll U^2$, we have $N/L_*\ll Rh^2=o(1)$.
This proves uniqueness of $n_*$, hence of both last diagonals.

Let $\mathcal P_I$ denote the contribution to (8) obtained by expanding
both actual coefficients in their vector sums and keeping these tuples.
Then, for some $\sigma_1>0$,
$$
 \mathcal P_I=
 \sum_{(C,v,C',v')\in\mathcal P}w(v)w(v')\nu(n_*)
 +O(Th\,R^{-\sigma_1}),\qquad |\mathcal P_I|\ll Th .
 \tag{Harm4}
$$

**Proof.** For each tuple, the phase with both coefficient phases
included is $e((n_0-n_*)\xi)$, where $\xi=j/d-j'/e$ modulo one.
Use the weights $w(v)w(v')/(DE)$ as in (Harm1).
First restore the full numerator grids, including zero.
By the triangle identity the answer per tuple, apart from $w(v)w(v')$,
is exactly
$$
 \sum_{k\in\mathbb Z}\nu(n_*+kL_*)
 =\nu(n_*)+O\big(N^{-1}(N/L_*)^2\big).
$$
Indeed the two congruences hold simultaneously exactly on this
progression. The error follows by summing $k^{-2}$.

To return to the prescribed grids, zero differences cost at most
$\gcd(D,E)/(DE)=1/L_*$. On grids of sizes $d$ and $E$ the difference
map has fibres of size $\gcd(d,E)$ and image of spacing
$\gcd(d,E)/(dE)$. Hence the number of ordered pairs with
$0<\|\xi\|<\Delta$ is at most $2dE\Delta$.
Removing $d\mid D$, $d\le Q$, and likewise the other low grid,
therefore costs $\lesssim N^{-1}Q/R^2$ per tuple. In particular the
combined error is $\lesssim N^{-1}(Rh^2+hH^\tau)$, saving a power
relative to $N^{-1}$.

There are $O(T^2/H)$ ordered block pairs sharing a diagonal, since
one fixed diagonal leaves $O(HU)$ choices. Each signed permutation
changing the leading edge fixes one entry of $v$ up to sign by the
new leading off-diagonal and determines $v'$ once the remaining
entry of $v$ is chosen. There are $O(U)$ choices. This proves (Harm4)
by $T^2U/(HN)=Th$. In the box of (Harm3) the explicit witnesses
give a lower bound $\gg c^6Th$ for the main term. For $\beta<6/7$
the entire permutation contribution divided by $(Th)^2$ saves
a power, of order at most $(Th)^{-1}$.

## 4. What a residual estimate would have to bound

In the [moving gap sum](gap-covariance-v21.md#1-one-condition) write
$b=(D,E,d,e)$, $a_b=\gcd(d,e)$, and let $Z_b^{\mathcal P}(g)$ retain
just the tuples in Section 3 in the expansion defining $Z_b(g)$.
The subtraction $Z_b^\circ=Z_b-Z_b^{\mathcal P}$ preserves all
remaining numerator phases. In the range $4/7\le\beta\le6/7$,
$$
 \sum_b\sum_g|Z_b^{\mathcal P}(g)|^2\lesssim T^2/R .
 \tag{Harm5}
$$
Indeed for each block pair there are $O(U)$ vector pairs and at
most $a_b$ lifts per gap. With $m_D,m_E$ the block multiplicities,
the normalization $R^2/(a_b^{1/4}m_E)$ gives
$|Z_b^{\mathcal P}(g)|\ll m_D U a_b^{3/4}/R^2$.
There are $O(X/a_b)$ possible nonzero gaps since $a_b\mid g$
and $X=R/h$. Thus (Harm5) follows from
$\sum_b \sqrt{a_b}m_D^2\lesssim T^2$ in
[the common-factor estimate](gap-covariance-v21.md#2-two-unconditional-bounds)
and $XU^2/R^4=1/R$.

Consequently the shift diagonal of $Z_b^\circ$ still costs
$\lesssim R^2h^2T^2$. A bound of the form (G) **for this residual**
would suffice for a power saving in (8) when $\beta<6/7$, by the same
moving sum identity and (Harm4). This is a sufficient condition only.
No bound on the remaining nonzero shifts is proved here.

## 5. Comparisons

[Chan and Kumchev](https://arxiv.org/abs/1009.4432) take moments of
Ramanujan sums over a range of moduli with a common argument.
In (Harm1) the argument shifts with both the binary block and its
vector. [Matthiesen](https://arxiv.org/abs/1106.4690) studies linear
correlations of representation functions of fixed positive definite
binary forms. [Heimrath's preprint](https://arxiv.org/abs/2611.32160)
derives a conditional Poisson law for represented integers in short
intervals at fixed discriminant. Here the discriminants move, and
an exact equality of two ternary determinants gives the surplus.
These comparisons give context and carry no claim of priority.
