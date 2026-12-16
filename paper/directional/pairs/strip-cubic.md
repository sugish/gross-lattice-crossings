# Eight prime factors in a short strip at the cubic coefficient

Use the [two orders and the collision exclusion](delay-cubic-order.md).
Let $t=1$ or $-1$, and take $a_t=31$ or $5$, respectively. Set

$$
 G(T)=13T^4+2T^2-3,\quad F(T)=G(T)^2+4(T+t)G(T)-12(T+t)^2,
 \qquad N(r,j)=\frac{F(r)-16jG(r)}{48}.
$$

Thus $N=X_r-4qj$ with $q=G(r)/12$. Let $\Omega$ count prime factors
with multiplicities and let $P^-$ denote the smallest prime factor.

**Theorem.** Fix $0<\lambda_0<\lambda_1$ and $1<c_0\le2$. Uniformly
for $R^{0.999}\le J\le R$, in every sufficiently large box

$$
 R<r<c_0R,\quad r\equiv a_t\bmod288,\quad r\text{ prime},
 \qquad \lambda_0J<j<\lambda_1J,\quad j\in\mathbb Z,
$$

the number of distinct $N=N(r,j)$ satisfying

$$
 \Omega(N)\le8,\qquad P^-(N)\ge R^{0.195}
$$

is $\asymp RJ/(\log R)^2$. In particular this gives an upper bound
of the same order on prime outputs. The constants may depend on
the fixed box. This averages over the
prime index $r$. The [nine-factor result](delay-cubic-attainment.md)
works separately at each permitted prime index and reaches thinner
strips. Here each selected value gives the actual pair of orders
with first signed primitive excess $h_X$ satisfying

$$
 \frac{CN^{3/4}-D_0\sqrt N-h_X}{x_N^3}
   =\frac{11}{6}+O(J/R),
 \qquad x_N=(48N/169)^{1/8}.
$$

Thus $J=o(R)$ suffices for convergence to $11/6$, with error
$O(R^{-0.001})$ at $J=R^{0.999}$.
Indeed $4j\le r^2$ eventually, so the cited construction and its
uniform expansion apply. Within a row the step is nonzero. Across
rows $N=(169/48)r^8+O(R^6)$ and consecutive leading terms differ by
$\gg R^7$. Taking $J=R^{0.999}$ and the leading terms inside $[1.1X,1.9X]$ gives
$\gg X^{1.999/8}/(\log X)^2$ such values in $(X,2X]$.
We do not assert that the orders are maximal or that $N$ is squarefree.
This leaves the [infinitude of prime outputs](unequal-prime-routes.md)
open.

## 1. Squarefree levels above the length of a row

The analytic input is the squarefree-modulus trace estimate of
[B. Löffel, *Algebraic Twists of Modular Forms and Sums over Primes to
Squarefree Moduli*, ETH doctoral thesis (2016), Theorem 2.6.3](https://doi.org/10.3929/ethz-a-010782363).
We use its **smooth** estimate. This is a paper proof using the
stated theorem. The [numerical certificate](check_strip_cubic.py)
only checks the exponents and the final sieve inequality.
[StripAlmost.lean](../../../lean/GrossCrossings/Directional/StripAlmost.lean)
checks the row identities, coprimality, exponents and the deduction
from the rational bounds. It does not formalize the trace theorem,
the linear sieve or the integral bounds.

More generally set $J=R^\eta$, $D=R^\theta$ with

$$
 24/25<\eta\le1,\qquad 1\le\theta<\frac89(\eta+1/6).
 \tag{1}
$$

Take fixed nonnegative, nonzero smooth functions $\phi,\psi$ of
compact support inside $(1,c_0)$ and $(\lambda_0,\lambda_1)$.
Give each pair in the box weight $(\log r)\phi(r/R)\psi(j/J)$.
Let $A_d$ be the weight with $d\mid N(r,j)$ and put

$$
 X_0=\frac{RJ}{\varphi(288)}\int\phi\int\psi,\qquad
 g(2)=g(3)=0,\quad
 g(\ell)=\frac1\ell\left(1-\frac{\rho(\ell)}{\ell-1}\right)
 \quad(\ell\ge5),
$$

where $\ell$ denotes a prime, $\rho(\ell)$ counts the roots of $G$
modulo $\ell$, and $g,\rho$ are extended multiplicatively on the
relevant squarefree integers. Then for all fixed $A,K>0$,

$$
 \sum_{d\le D}\mu^2(d)K^{\omega(d)}|A_d-X_0g(d)|
 \ll_{A,K} RJ(\log R)^{-A}.                                   \tag{2}
$$

Constants can also depend on the test functions and a fixed positive
margin in the two strict inequalities of (1).
Here $\omega$ counts distinct prime divisors. We first compute the
zero frequency and then prove the saving for all other frequencies.

**Congruences.** On either class $a_t\bmod288$, $q$ is odd and
divisible by three, $4\mid r+t$ and $3\nmid r+t$. This follows by
checking $G(a_t)/12$ and using $288/12=24$.
Thus $N=3q^2+(r+t-4j)q-((r+t)/2)^2$ is integral and coprime to six.
For $(d,6)=1$ squarefree we have

$$
 d\mid N(r,j)
 \quad\Longleftrightarrow\quad
 (G(r),d)=1,\quad j\equiv f(r):=\frac{F(r)}{16G(r)}\pmod d .
$$

Indeed $G(-t)=12$ excludes simultaneous zeros of $G$ and $F$
at every prime in question. No root of $G$ is zero there.

**Zero frequency.** Apply Poisson summation in $j$. With
$e(u)=\exp(2\pi i u)$ and the negative sign for the Fourier transform,
the inner sum on the allowed rows is

$$
 \frac Jd\sum_{m\in\mathbb Z}\widehat\psi(mJ/d)e(m f(r)/d),
 \tag{3}
$$

where $f(r)$ in an additive character means its modular value.
The term $m=0$ gives the main term in (2). Here are details
allowing for primes that divide $G(r)$. Expand
$\mathbf1_{(G(r),d)=1}=\sum_{v\mid d,\ v\mid G(r)}\mu(v)$.
For each $v$ the expected prime weight with $v\mid G(r)$ is

$$
 \frac{R\int\phi}{\varphi(288)}\,\frac{\rho(v)}{\varphi(v)}.
$$

This gives $g(d)$ by multiplication. For $v\le R^{1/4}$ apply
Bombieri–Vinogradov to the $\rho(v)\le4^{\omega(v)}$ reduced
classes modulo $288v$, using partial summation for the smooth weight.
Indeed $\sum_{v\mid d,\ d\le D}\mu^2(d) K^{\omega(d)}/d$
(with $v$ fixed) is at most
$O_K((1+K)^{\omega(v)}(\log R)^{O_K(1)}/v)$ by a product over
the other primes. The divisor weights are harmless by
Cauchy–Schwarz and the trivial progression error
$O(R\log R/v)$, as in the
[fixed progression argument](delay-kao.md#2-checking-the-progression-in-the-two-sieves).
For $v>R^{1/4}$ the actual contribution uses
$\sum_{v\mid G(r),\ v>R^{1/4}}1/v\le R^{-1/4+o(1)}$.
The corresponding expected contribution uses
$\sum_{R^{1/4}<v\le D}\mu^2(v)\rho(v)/(v\varphi(v))
 \ll R^{-1/4+o(1)}$. Both bounds absorb the extra divisor weights.
This proves (2) for the zero frequency.

## 2. The prime trace estimate

For $m\ne0$ put $u=(d,m)$, $b=d/u$, $m=uh$. Thus $(h,b)=1$
and $(u,b)=1$. Write $e_b(v)=e(v/b)$ and take

$$
 K_b(n)=\mathbf1_{(G(n),b)=1}\,e_b(h f(n)).
$$

For $b>1$, any real $\xi$ and any fixed $\tau<1/24$ sufficiently
close to $1/24$, we use

$$
 \sum_{r\ {\rm prime}}(\log r)\phi(r/R)e(\xi r)K_b(r)
 \ll R(1+R/b)(1+b/R)^{1/6} b^{-\tau}+R^{1/2+o(1)}.           \tag{4}
$$

To see this, choose an integer $l$ nearest to $b\xi$ and absorb
$e_b(ln)$ into $K_b(n)$. In Löffel's
[Definition 2.5.1 and Theorem 2.6.3, printed p. 28](https://www.research-collection.ethz.ch/server/api/core/bitstreams/6232ec23-2fbd-40ad-9248-40dc1c4c8b4b/content#page=29),
use the variable $y=n/b$, parameters $P=R/b$, $Q=1+R/b$, and

$$
 V(y)=\phi(y/P)e((b\xi-l)y).
$$

The support is contained in $[P,2P]$, and
$y^j|V^{(j)}(y)|\ll_j Q^j$ with uniform constants.
The theorem bounds the von Mangoldt sum by
$QP(1+1/P)^{1/6} b^{1-\tau}$. Removing proper prime powers
costs $O(R^{1/2+o(1)})$ since the trace is bounded by one.

We check both local hypotheses. Over each $\ell\mid b$, CRT gives
a nontrivial additive character applied to

$$
 h\left(\frac G{16}+\frac{T+t}{4}
             -\frac{3(T+t)^2}{4G}\right)+lT .
$$

The polynomial $G$ is nonconstant at every $\ell\ge5$, including
$\ell=13$. Every root over the algebraic closure is a pole because
$\ell\nmid h$ and $G(-t)=12$. All finite pole orders and the
possible pole order at infinity are at most four, strictly less
than $\ell$. The rank-one Artin–Schreier middle extension is
therefore geometrically irreducible with bounded conductor and
trace zero at the finite poles. In fact the Swan conductors there
are their positive pole orders. See
[Fouvry–Kowalski–Michel, §10, pp. 53–54](https://arxiv.org/pdf/1207.0617#page=53).
This finite wild ramification excludes both a linear additive
sheaf and the tensor product of one with a Kummer sheaf, by the
[exceptional case before Theorem 1.5](https://arxiv.org/pdf/1211.6043#page=3).
The trace is thus of Fourier type and nonexceptional.
Löffel's Theorems 2.3.2 and 2.3.5 yield goodness and
nonexceptionality for the squarefree product, uniformly in $h,l,b$.
This verifies (4) even after the linear twist.

The other factors in the prime sum are the class modulo $288$
and the restriction $(G(r),u)=1$. Their additive Fourier expansions
have combined absolute coefficient mass at most $5^{\omega(u)}$.
Indeed a single residue indicator has mass one and each local
coprimality indicator removes at most four classes. Thus the
fixed progression, even at the prime two, introduces no additional
factor depending polynomially on $R$ in (4).

## 3. Summing the nonzero frequencies

After multiplication by $J/d$ in (3), the sum of the absolute
Fourier weights for fixed $u,b$ with $h\ne0$ is

$$
 \frac{J}{ub}\sum_{h\ne0}|\widehat\psi(hJ/b)|
 \ll_A \frac1u\min(1,(b/J)^A).
$$

This also covers $b=1$ using the trivial bound $O(R\log R)$ for
the prime sum. Summation over $u\le D/b$ costs $R^{o(1)}$,
including all fixed divisor weights. By (4), the contribution
of nonzero frequencies to (2) is at most

$$
 R^{o(1)}\left(R^2 J^{-\tau}
       +R^{5/6}D^{7/6-\tau}+D R^{1/2}\right).                \tag{5}
$$

Indeed for $b\le R$ sum $R^2 b^{-1-\tau}\min(1,(b/J)^A)$
with $A>1$. For $b>R$ sum $R^{5/6}b^{1/6-\tau}$.
At $\tau=1/24$ the first two exponents are
$2-\eta/24$ and $5/6+9\theta/8$. Both are strictly below $1+\eta$
by (1). A fixed slightly smaller $\tau$ still works.
This proves (2). In particular $\eta=0.999,\ \theta=1.036$
are allowed. The second exponent at the limiting $\tau$ is
$1.998833\ldots$, against $1.999$.

## 4. A weight that covers repeated large factors

Now take $0.999\le\eta\le1,\ \theta=1.036$ and set

$$
 a=0.195,\qquad b=1.025,\qquad c=0.9989,\qquad
 z=R^a,\quad y=R^b,\quad S=\theta/a.
$$

Use the [linear sieve, Merikoski, Lemma 14](https://arxiv.org/pdf/1811.03008#page=14)
with level $D$ and $V(z)=\prod_{\ell<z}(1-g(\ell))$.
Its product condition follows from $0\le g(\ell)\le1/\ell$
and Mertens' theorem. Since $g(\ell)=1/\ell+O(1/\ell^2)$,
$V(z)\asymp1/\log R$. Let $T$ be the weight of values free of
factors below $z$ and $T_\ell$ the weight among them divisible
by $\ell$. With $f_1,F_1$ the lower and upper linear sieve functions,

$$
 T\ge(f_1(S)-o(1))X_0V(z),
\quad
 T_\ell\le(F_1((\theta-s)/a)+o(1))g(\ell)X_0V(z)+E_\ell,
\qquad s=\log\ell/\log R,\quad z\le\ell<y,
$$

where $\sum E_\ell=o(X_0 V(z))$. For the second estimate sieve
at level $D/\ell$ with cutoff $w=\min(z,D/\ell)$.
If $w<z$, Mertens gives $V(w)/V(z)\sim a/(\theta-s)$
uniformly since $w\ge R^{\theta-b}$. Thus $F_1(1)=2e^\gamma$
gives the continuation $F_1(v)=2e^\gamma/v$ below one.
For the sieve remainders one may push each weight to the product
of its distinct prime factors below $w$. Use density $g$ on primes
below $w$ and zero at all larger primes. Then only $d$ supported
below $w$ matter, $(d,\ell)=1$, and the remainder for $d$ in
this row is exactly $A_{\ell d}-X_0g(\ell d)$.
Equation (2) absorbs the divisor multiplicities. Taking prime
cutoffs immediately to one side of an endpoint has negligible
effect on the products.

For $z\le\ell<R^c$ discard the terms with $\ell^2\mid N$.
Their total weight is $O(R\log R\,(J/z+R^c))=o(X_0V(z))$
by the unique class of $j$ modulo $\ell^2$ when $\ell\nmid G(r)$.
For larger primes we charge a multiplicity of seven. Indeed,
in any list of nine factors of a remaining sifted number,
one prime $\ell\ge R^c$ can occur at most seven times since
$8c+a>8$ and $N\ll R^8$. Define

$$
 W=\sum_{z\le\ell<y}
  (1+6\mathbf1_{\ell\ge R^c})(1-\log\ell/\log y)\,T_\ell .
$$

Any remaining term with $\Omega(N)\ge9$ contributes at least
$9-\log N/\log y\ge9-8/b-o(1)$ times its weight. Choose nine
prime factors with multiplicities and observe that terms from
factors above $y$ would be nonpositive. On the other hand,
partial summation using Mertens' theorem shows

$$
 W\le(I+o(1))X_0V(z),\qquad
 I=\int_a^b(1+6\mathbf1_{s\ge c})
      (1/s-1/b)F_1((\theta-s)/a)\,ds .
$$

Hence $8/b-1+I/f_1(S)<8$ leaves $\gg X_0V(z)$ in weight with
$\Omega(N)\le8$. Dividing by the maximum individual weight
$O(\log R)$ proves the lower bound.

For the upper bound fix the prime row $r$. Its step
$d(r)=G(r)/3$ is coprime to every term by Section 1. In the
unweighted interval of $j$ the density at a prime $\ell$ is
$1/\ell$ for $\ell\nmid d(r)$ and zero otherwise. The counting
error at each squarefree modulus is $O(1)$. The same upper linear
sieve at level $R^{0.6}$ and cutoff $z$ gives

$$
 \ll \frac{J}{\log R}\frac{d(r)}{\varphi(d(r))}+R^{0.6}
$$

terms with $P^-(N)\ge z$, including all prime outputs. Sum over
the rows by [the average estimate (4)](unequal-rare.md#1-averaging-the-modulus)
to conclude. No lower bound for prime outputs follows.

## 5. Checking the strict inequality

Set $U=S-1$, $w(v)=\log(v-2)/(v-1)$ and

$$
 H(x,y)=\log(y/x)+(1-\theta/b)\log((\theta-x)/(\theta-y)).
$$

This last expression is the integral from $x$ to $y$ of
$\theta(1/s-1/b)/(\theta-s)$. Since $4<S<6$, the linear sieve
equations give

$$
 \begin{aligned}
 L_*&=\frac S{2e^\gamma} f_1(S)
       =\log U+\int_3^U w(v)\log(U/v)\,dv,\\
 I_*&=\frac S{2e^\gamma} I
       =H(a,b)+6H(c,b)+\int_3^U w(v)H(a,\theta-av)\,dv.
 \end{aligned}
$$

Indeed $uF_1(u)/(2e^\gamma)$ equals one for $u\le3$
and $1+\int_3^u w(v)\,dv$ up to $u=5$. Integrate this for the
lower function and exchange the order in both integrals.
The correction in $I_*$ has $s\le\theta-3a<c$.

The [checker](check_strip_cubic.py) takes 256 equal cells
$[u,v]$ and bounds $w$ between $\log(u-2)/(v-1)$ and
$\log(v-2)/(u-1)$. The other two integrands multiplying $w$
are decreasing and nonnegative. Logs are bounded with the positive
series for $2\operatorname{arctanh}((x-1)/(x+1))$ after extracting
powers of two. The tail uses a geometric majorant. Rounding each
rectangle outwards to a multiple of $10^{-10}$ gives the following
rational check from the repository root.

~~~sh
python -B -O paper/directional/pairs/check_strip_cubic.py
~~~

~~~text
scaled lower bound > 1.48998, scaled upper bound < 1.77631
8/b - 1 + upper/lower < 7.9971 < 8
~~~
