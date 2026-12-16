# A thinner strip at the two square-root coefficients

How far can one shrink the two parameters and still find squarefree
discriminants with at most three prime factors? Write

$$
 \eta_*=\frac25\left(3-\frac8{3-0.074267}\right)
 =0.1062569961\ldots,\quad C=\sqrt{64/(13\sqrt3)},\quad
 D_0=\frac4{13\sqrt3},\qquad D_1=\frac{29}8 D_0 .
$$

**Theorem.** Fix $0<\eta<\eta_*$ and $\epsilon\in\{0,1\}$.
For every sufficiently large prime $r$ there are
$\gg_\eta r^{4-3\eta}/\log r$ **distinct odd squarefree** integers
$N\sim169r^8/48$ with $\Omega(N)\le3$, all prime factors $>r^\kappa$
for some $\kappa>0$, and $N\equiv3-2\epsilon\bmod4$.
For each, two nonconjugate orders of reduced discriminant $N$ in
one definite rational quaternion algebra have Gross lattices
$X,Y$ with unequal minima. Their first strict excess in signed
primitive counts for $X$ occurs at $h_X$, with counts $(2,0)$, and

$$
 CN^{3/4}-h_X=D_\epsilon\sqrt N+O_\eta(\sqrt N\,r^{-\eta}).
 \tag{1}
$$

For example $\eta=1/10$ is admissible, with the exponents checked in [StripAlmost.lean](../../../lean/GrossCrossings/Directional/StripAlmost.lean). The earlier
[unrestricted](unequal-secondary-sieve.md) and
[parity-restricted](unequal-parity-almost.md#5-three-prime-factors-at-the-square-root-scale)
results give $\eta=1/200$ with the stronger explicit roughness
$P^-(N)>r^{0.74}$. At a composite $N$ we make no assertion of
maximality. We do not prove that any of these discriminants must
be prime or even have at most two prime factors.

One can prescribe any fixed reduced class $c\bmod4B$ with the stated
residue modulo four, restricting $r$ to a suitable fixed progression.
In every sufficiently large $(P,2P]$ this gives
$\gg_{\eta,B} R^{5-3\eta}/(\log R)^2$ such integers, $R=P^{1/8}$.
For $\epsilon=0$ this matches the order of the
[prime upper bound (1)](unequal-rare.md) with $A\asymp R^{1-\eta}$,
allowing a fixed constant in the error of (1).

## 1. The two boxes

Set $H=r^{2-\eta}$, $k=r^2$, $W=k-1$ and take

$$
 \begin{aligned}
 q&=(13k^2+(2-24\epsilon)k-3)/12,\qquad d=4q,\\
 39\epsilon k/32+4H&\le j<39\epsilon k/32+5H,\quad
 \left\|2j/r-(1-\epsilon)/2\right\|_{\mathbb R/\mathbb Z}
 \le r^{-\eta},\qquad H<l<2H,\\
 m&=4j+2\epsilon,\qquad D=4l+\epsilon,\qquad e=d-D,\\
 N&=3q^2+\epsilon q+4q(j-l)-(2j+\epsilon)^2 .
 \end{aligned} \tag{2}
$$

For the unrestricted construction put $B=1$. For a class modulo
$4B$ take $r\equiv1\bmod48B$. Then $q\equiv1-2\epsilon\bmod4B$.
Take $j\equiv0\bmod B$ and choose a single class of $l\bmod B$
giving $N\equiv c\bmod4B$. Such a class exists since $(q,B)=1$
and the output modulo four is automatic. In either construction
$q$ is odd and $(q,r)=1$.

We recall why changing the exponent preserves the geometry in
[the first box](unequal-secondary-sieve.md#3-a-large-box-respecting-the-rounding-condition)
and [the second box](unequal-parity-almost.md#geometry).
Both order constructions apply with the same labels as there.
The shift loss has $\delta\le r^{-\eta}+O(1/r)$, and the first
exterior norm satisfies
$L-ke\ge(64/3-8/3-13/3-o(1))kH>0$. Here $H=o(k)$ and
$r=o(H)$. The minimum in $X$ is $d$, that in $Y$ is $e$.
As there, primitivity is preserved below $ke$, and the $X$ shell
at $ke$ has just the two signs of the second basis vector.

A primitive representation in $Y$ at $ke$ would solve

$$
 d(a^2+ab+b^2-k)=2mab+D(b^2-k),\qquad a,b=O(r).
$$

Thus $a^2+ab+b^2=k+O(1)$ since $m=O(k)$, $D=o(k)$, $d\asymp k^2$.
For $b=\pm r$ one would have $a=0$ or $a=-b+2mb/d$, impossible
by primitivity or integrality. Each of the remaining $O(r)$
pairs rules out at most one $l$ at fixed $j$. Discarding $O(Hr)$
inputs gives $h_X=ke$, and (1) follows from the expansions at
$ke$ in the cited proofs since $m-39\epsilon k/8=O(H)$.
The sieve below is applied **before** this discard.

The $N$ are distinct at fixed $r$. The ratio $(2j+\epsilon)^2/q$
tends uniformly to zero or $351/64\in(5,6)$, respectively.
Thus $-N\bmod q$ determines the square, hence $j$ and then $l$.
Write $\mathcal J$ for the allowed indices $j$. Counting complete
periods of length $r$ along the prescribed progression gives

$$
 |\mathcal J|\asymp_B Hr^{-\eta},\qquad
 X=\#\{N\}\asymp_B H^2r^{-\eta}=r^{4-3\eta}.
$$

## 2. A Type I estimate with both intervals unsmoothed

Write $A_\nu=\#\{N:\nu\mid N\}$ and
$\rho(\nu)=\mathbf1_{(\nu,2B)=1}$. For $H<Y\le r^3$ we prove

$$
 \sum_{\nu\le Y}\mu^2(\nu)
 \left| A_\nu-X\rho(\nu)/\nu\right|
 \ll r^{o(1)}(Hr+Y\sqrt H).
 \tag{3}
$$

All constants can depend on the fixed parameters. For squarefree
$\nu$ coprime to $2B$ put $g=(\nu,q)$ and $f=\nu/g$.
We require $g\mid 2j+\epsilon$ and

$$
 l\equiv (3q+\epsilon)\overline4+j
             -\overline{4q}(2j+\epsilon)^2\bmod f .
$$

Write $j=j_0+Bg n$ and $l=l_0+Bz$. The class of $z$ modulo $f$
now has quadratic coefficient $-Bg^2\bar q$. By complete periods
in $n$, the number of eligible $j$ is $|\mathcal J|/g+O(r)$
since $(Bg,r)=1$. Thus the total discrepancy at frequency zero
is $\ll Hr\,\tau(q)\log(2Y)$.

Use $\mathrm e(u)=\exp(2\pi i u)$. For $U\le f<2U$ the nonzero
Fourier coefficients for the $z$ interval are $\ll1/|a|$ for
$0<|a|\le f/2$. Expanding the rounding condition modulo $r$
costs $O(\log r)$ in absolute coefficient sum, by the geometric
series on the allowed interval of $2j\bmod r$. It therefore
suffices to sum, with weights $1/a$ for $1\le a\le U$,

$$
 S_{a,f}=\sup_{\beta\in\mathbb R}\left|
 \sum_{n\in I_g}
 \mathrm e(aBg^2\bar q n^2/f+\beta n)\right|,
$$

where $I_g$ is an interval of at most $O(T)$ integers and
$T=1+H/g$. The negative frequencies obey the same bound.
We claim

$$
 \sum_{\substack{U\le f<2U\\ (f,q)=1}}
 \sum_{1\le a\le U}\frac{S_{a,f}^2}{a}
 \ll r^{o(1)}T(U+T).
 \tag{4}
$$

The sum may be enlarged to all such $f$. Squaring and grouping
by positive differences $h\ll T$ costs a diagonal
$O(UT\log(2U))$ and off-diagonal terms
$\ll\min(T,U/|w|)$ with the value $T$ at zero, where
$|w|\le f/2$ represents $2aBg^2 h\bar q\bmod f$. For fixed
$a,h,w$ we have

$$
 f\mid 2aBg^2h-qw .
$$

Unless this integer vanishes, the divisor bound gives $r^{o(1)}$
choices. Summing over $|w|\le U$ costs
$r^{o(1)}(T+U)$ for each $a,h$.

If $T\le 2$ then (4) is trivial. Otherwise a vanishing integer
requires $q\mid ag^2h$. For fixed $h$ the sum of $1/a$ over such
frequencies is at most $r^{o(1)}(g^2h,q)/q$. Giving each of them
all $O(U)$ moduli and cost $O(T)$ bounds the exceptional contribution
by

$$
 r^{o(1)}\frac{UT}{q}\sum_{h\ll T}(g^2 h,q)
 \ll r^{o(1)}UT^2g^2/q\ll r^{o(1)}U
$$

since $\sum_{h\ll T}(h,q)\ll T\tau(q)$ and $H^2=o(q)$.
This proves (4) even for nonsquarefree $q$.

By Cauchy–Schwarz the cost per dyadic range is
$\ll r^{o(1)}\sqrt{UT(U+T)}$. Since $U\le Y/g$, $H<Y$ and
$T\le 1+H$, this is $\ll r^{o(1)}Y\sqrt H$.
Summing over dyadic ranges and $g\mid q$ proves (3).

## 3. Large squares via the distance between two points

For each fixed $\kappa>0$ the number of candidates divisible by
$\ell^2$ for a prime $\ell>r^\kappa$ is $o(X/\log r)$.
Primes dividing $2B$ do not occur. If $\ell\mid q$, then
$\ell\mid 2j+\epsilon$, costing in total
$\ll \tau(q)(X/r^\kappa+Hr)$ by the periods in Section 2.
Henceforth $(\ell,2Bq)=1$.

**Above $r^{2.165}$.** Write $N=v\ell^2$, so $v\ll r^{3.67}$.
For fixed $v$ associate to each solution the root

$$
 u\equiv(2j+\epsilon)\bar\ell\bmod q,\qquad u^2\equiv-v\bmod q .
$$

There is **at most one solution per root**. For two solutions the
integer
$$
 (2\Delta j)^2+v(\Delta\ell)^2
$$
is divisible by $q$. But $|\Delta j|\le H$, and
$\sqrt v|\Delta\ell|=|\Delta\sqrt N|\ll H$, since the values in
(2) lie in an interval of length $O(qH)$ at height $\asymp q^2$.
Thus the integer is $O(H^2)=o(q)$, so both differences vanish
and then $l$ is the same as well.

For odd $q$ the root count is at most $2^{\omega(q)}\sqrt{(v,q)}$.
Indeed at each prime power $\ell_0^a\parallel q$ one either counts
roots of zero or divides out the even valuation $2b<a$ of $v$,
leaving at most two unit roots and $\ell_0^b$ choices of lift.
An odd valuation below $a$ gives no roots. Summing over $v\le V$
costs $\ll r^{o(1)}V$ by majorizing $\sqrt{(v,q)}$ by
$\sum_{s\mid(v,q)}\sqrt s$. This part is therefore
$\ll r^{3.67+o(1)}=o(X/\log r)$.

**Up to $r^{2.165}$.** Use the expansion from Section 2 with
$g=1$ and $f=\ell^2$, allowing nonsquarefree $f$. Zero frequencies
cost $O(X/r^\kappa)$. For $U\le\ell^2<2U$, $U\le r^{4.33}$,
and $Z\ge Z_0=r^{1.5}$ we have

$$
 \sum_{\ell}\ \sum_{\substack{1\le a\le U\\ S_{a,\ell^2}\ge Z}}
 \frac1a
 \ll r^{o(1)}\frac{H^2}{Z^2}
       \left(1+\frac U{Z^2}\right).
 \tag{5}
$$

Indeed, as in the [quadratic large-value argument](unequal-secondary-sieve.md#4-divisibility-on-average),
approximate $\alpha=aB\bar q/f$ by a reduced fraction $c/b$ with
$1\le b\le Q=\lfloor Z^2/(\log r)^3\rfloor$ and
$|b\alpha-c|\le1/Q$. Differencing gives
$Z^2\ll H^2/b+(H+b)\log(2b)$ and so $b\ll H^2/Z^2$.
Now $w=baB\bar q-cf$ satisfies $|w|\ll U(\log r)^3/Z^2$
and $f\mid baB-qw$. When the integer is nonzero we sum the
divisor bound over $b,w$ and the harmonic weights over $a$.
If the integer is zero we require $q\mid ba$, costing
$\ll r^{o(1)}(b,q)/q$ in harmonic weight per $b$. Allowing
$O(\sqrt U)$ moduli for each gives
$\ll r^{o(1)}\sqrt U H^2/(qZ^2)$ in total, absorbed by (5).

Dyadic summation of (5), with the trivial bound for the number
of square moduli below the cutoff in sum size, now costs

$$
 \ll r^{o(1)}
 \left(\sqrt U Z_0+\frac{H^2}{Z_0}+\frac{H^2 U}{Z_0^3}\right)
 \ll r^{o(1)}(r^{3.665}+r^{2.5-2\eta}+r^{3.83-2\eta}).
$$

Each exponent is strictly smaller than $4-3\eta$ for $\eta<\eta_*$.
This proves the square estimate.

## 4. Applying the weighted sieve

Choose $\theta$ with
$8/(3-0.074267)<\theta<3-5\eta/2$ and take $Y=r^\theta$.
Then (3) saves a fixed power over $X$ even after weighting the
remainders by $3^{\omega(\nu)}$, since $\theta+1-\eta/2<4-3\eta$.
Apply [Greaves' weighted sieve as stated by G. Martin, §3, (10)–(18)](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf#page=6)
with mass $X$, density $\rho(\nu)/\nu$ and level $Y$.
The dimension conditions follow from Mertens' estimates since
only primes dividing $2B$ are omitted. For three factors one may
take [Martin's $\delta_3=0.074267$](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf#page=2).
The maximum is at most $Y^{3-\delta_3}$ for large $r$, so a
bounded nondecreasing weight with positive main coefficient is
available. By (17) there the weight vanishes up to
$m_0=\max(V,(1-U)/2)>0$ in Martin's notation. Thus
$\gg X/\log r$ terms have no factor below $Y^{m_0}$ and at most
three prime factors under the counting convention of (18).
Take $0<\kappa<\theta m_0$. Section 3 removes all repeated
factors at cost $o(X/\log r)$, so the convention agrees with
$\Omega$ on the remaining terms. The $O(Hr)$ geometric exclusions
in Section 1 are negligible as well.

Finally take $r$ in $[c_1R,c_2R]$ with
$1<169c_1^8/48<169c_2^8/48<2$. The intervals
$N=(169/48)r^8+O(r^6)$ are disjoint for distinct such indices.
The prime number theorem in a fixed progression proves the dyadic
statement.

## 5. The remaining prime and two-factor problems

A support count explains a difficulty with unrestricted bilinear
comparison. At fixed $r$, the [Type II obstruction](unequal-prime-routes.md#a-support-obstruction-to-a-dense-type-ii-comparison)
applies with exponent $\sigma=(4-3\eta)/8<1/2$.
Even after pooling indices, the smaller factor in a comparison
with a dense model and arbitrary coefficients must have exponent
at least $(3+3\eta)/8$. This leaves open the use of special
coefficients. In the Type I direction, for a fixed $r$ even the
number of divisors of all our inputs together is $\le Xr^{o(1)}$.
A level $r^\theta$ with $\theta>4-3\eta$ cannot satisfy (3) with
a power saving over $X$. Indeed almost every prime modulus in
$(r^\theta/2,r^\theta]$ misses every candidate, so the absolute
discrepancy there alone is $\gg X/\log r$.
For comparison, the same three-to-two change in the weighted
sieve would ask for $\theta\ge8/(2-0.0044560)>4$.

The [quadratic-polynomial estimates of Grimmelt, Merikoski, Pandey
and Pascadi, Theorems 1.1–1.2](https://arxiv.org/pdf/2610.41356#page=2)
average over shifts in $n^2+h$ and use a positive quadratic term.
Here the square has the opposite sign and, at height $r^8$, only
$O(r^{2-\eta})$ shifts $3q^2+\epsilon q+4q(j-l)$ occur for a fixed
index. A bound for almost all unrestricted shifts would not control
this set. Further comparisons with modular-root and progression
estimates appear in [the prime routes](unequal-prime-routes.md#4-the-missing-scale).

There is a different sufficient condition for **two** prime factors
when $\epsilon=0$. Take an even integer $4H\le h<5H$ with
$\|h/r-1/2\|_{\mathbb R/\mathbb Z}\le r^{-\eta}$. Set
$m=2h$, $D=4h$ in the
[order construction](unequal-secondary-sieve.md#2-actual-orders).
Then

$$
 N=(q-h)(3q+h),\qquad 2u=e,\qquad h_X=ke .
$$

Indeed the first exterior norm obeys
$L-ke=(2k-b)m-bm^2/d-d\delta(1-\delta)
\ge(16/3-13/3-o(1))kH>0$ with $b=(4k-1)/3$.
The same transfer and $X$-shell argument as before applies.
In $Y$ a representation at $ke$ forces $a^2+ab+b^2=k$
since $Hk=o(d)$. Substitution in the equation of Section 1
gives $D a(a+b)=2mab$, hence $a=0$ and $b=\pm r$,
which is imprimitive. There are no collisions to remove.
The deficit satisfies (1) by the same expansion.

Consequently a Goldbach representation of $4q$ with first prime
$q-h$ in this strip would give a squarefree semiprime in (1).
The exceptional-set bound for quartic polynomial values in
[Althöfer, Chen, Perelli and Pintz, Theorem 1](https://arxiv.org/pdf/2611.09386#page=2)
does not impose this location of a summand or its restriction
modulo $r$. We do not know that there are infinitely many such
representations, and this particular subfamily cannot produce
prime $N$.
