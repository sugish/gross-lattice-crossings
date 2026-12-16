# A squarefree three-almost-prime result at the square-root scale

Use the [unequal-minimum upper curve](unequal-third.md). Thus
$C=\sqrt{64/(13\sqrt3)}$, $D_0=4/(13\sqrt3)$ and $U(p)$ is the
largest first primitive excess over ordered pairs of different
maximal-order types with unequal minima at the prime $p$.

**Question.** Can one prove
$\liminf_p(Cp^{3/4}-U(p))/\sqrt p=D_0$ without a prime-values
conjecture? We give an exact arithmetic reformulation and a partial
answer allowing up to three prime factors. We retain the primality
of the plane index $r$ throughout.

**Theorem.** For every sufficiently large prime $r$ there are
$\gg r^{3.985}/\log r$ distinct odd squarefree positive integers
$N\asymp r^8$, each with at most three prime factors, for which
two orders of reduced discriminant $N$ in the same definite rational
quaternion algebra have Gross lattices $X,Y$ with $d_X>d_Y$ and

$$
 C N^{3/4}-h_X
 = D_0\sqrt N+O(\sqrt N\,r^{-1/200}).
 \tag{1}
$$

Here $d$ denotes the least positive squared norm and $h_X$ the first
squared norm with more primitive representations in $X$ than in $Y$,
counting both signs. Every prime factor of $N$ exceeds $r^{0.74}$.
The proof gives $h_X=r^2d_Y$ exactly with counts two and zero.
For composite $N$ we make no maximality assertion and do not extend
the definition of $U$. If prime $N$ occur for unbounded $r$ in this
construction, the [square-root lower bound](unequal-sharp.md)
gives the desired equality. This last primality step remains open.

**Matching orders of magnitude.** Put $R=P^{1/8}$. In every
sufficiently large interval $(P,2P]$ we get
$\gg R^{4.985}/(\log R)^2$ distinct $N$ in (1), even in any fixed
reduced class $a\bmod 4B$ with $a\equiv3\bmod4$.
On restricting to primes, the number in the interval satisfying
$Cp^{3/4}-D_0\sqrt p-U(p)\le K R^{3.995}$ for any fixed $K>0$
is $O_K(R^{4.985}/(\log R)^2)$ by
[the rare-event upper bound](unequal-rare.md) with its parameter
$A\asymp_K R^{0.995}$. We prove no corresponding prime lower bound.

## 1. A criterion using two varying parameters

Let $r>3$ be prime and put

$$
 k=r^2,\quad W=k-1,\quad b=(4k-1)/3,\quad
 d=4kb-W^2=(13k^2+2k-3)/3,\quad q=d/4.
$$

We have $k\equiv1\bmod24$, $d\equiv4\bmod8$ and $q$ odd.
For $m,D$ positive integers put

$$
 e=d-D,\qquad u=d/2-m,\qquad N=3q^2+(m-D)q-(m/2)^2 .
 \tag{2}
$$

The equality in the question holds **if and only if** there is a
sequence $r\to\infty$ as above with

$$
 \begin{gathered}
 m,D=o(r^2),\quad 2\mid m,\quad D\equiv0,1\bmod4,\qquad
 N\ \text{prime},\\
 \operatorname{dist}\big(m/r,\ D-1+2\mathbb Z\big)\longrightarrow0 .
 \end{gathered}
 \tag{3}
$$

For necessity, take maximizing pairs approaching the liminf.
[Isolation](unequal-isolation.md) gives the stated $k,W,d,e,u$
and $m,D=o(k)$, with $4N=de-u^2$ and $N=p$. As in
[the final rounding](unequal-third.md#1-the-cost-of-the-final-rounding),
$m>0$ is even, $D$ is a square modulo four, and the distance
from the completing shift to a half integer is

$$
 \delta=\frac12\operatorname{dist}
       \big((m-mW/d)/r,\ D-1+2\mathbb Z\big).
 \tag{4}
$$

The argument for equations (5)–(10) there requires only
$E=Cp^{3/4}-D_0\sqrt p-h_X=o(\sqrt p)$ up to the point of
bounding $m,D$ more sharply. In particular

$$
 \begin{aligned}
 C N^{3/4}-D_0\sqrt N&=kd+k(m-D)+O(k),\\
 h_X&\le kd+b(m-D)-bm^2/d-d\delta(1-\delta).
 \end{aligned}
 \tag{5}
$$

The first is a Taylor expansion of (2) valid also for composite
$N$ under these size assumptions. Since $d\asymp k^2\asymp\sqrt p$,
the right sides force $\delta=o(1)$. Now $mW/d=o(1)$ gives (3).
We prove sufficiency below.

## 2. Actual orders

For clarity the order construction works at every positive $N$
used here. If a positive even integral matrix $M$ of size three
has determinant $2N$, let $G=\operatorname{adj}M$. Here even means
even diagonal. On the pure space with Gram matrix $G$, take the
quaternion product of pure vectors $v,w$ to have scalar part
$-v^tGw$ and vector part

$$
 \sqrt{\det G}\ G^{-1}(v\times w)=M(v\times w).
$$

In a positively oriented orthonormal real basis this is the usual
Hamilton multiplication, so with scalar $1$ adjoined it defines
a definite rational quaternion algebra. For cyclic $(i,j,l)$ put
$M_{ii}=2a_i$, $M_{jl}=s_i$, and $B_i=(s_i,\mathbf e_i)/2$ in
scalar-vector coordinates. Then

$$
 B_i^2=s_iB_i-a_j a_l,\quad
 B_iB_j=s_jB_i+s_iB_j+a_l B_l-s_i s_j,\quad
 B_jB_i=a_l(s_l-B_l).
$$

Hence $1,B_1,B_2,B_3$ span an order. Its trace pairing
$\operatorname{tr}(v\bar w)$ has determinant
$2\det(G/2)=N^2$ after projecting off the scalar, giving reduced
discriminant $N$. Its Gross lattice, the image of
$v\mapsto2v-\operatorname{tr}(v)$, has Gram matrix $G$.

For a positive plane Gram matrix $J$ with $\det J=4aN$ and label
$\mathbf c$ satisfying the [three congruences](fixed-planes.md#1-completion-labels),
the matrix and norm are

$$
 M=\begin{pmatrix}
 (\operatorname{adj} J+\mathbf c\mathbf c^t)/(2a)&\mathbf c\\
 \mathbf c^t&2a
 \end{pmatrix},\qquad
 G(v,z)=J[v-z\mathbf c/(2a)]+(N/a)z^2 .
$$

The Schur complement verifies the formula and determinant directly.
For (2) with $m$ even, $D\equiv0,1\bmod4$ and $m,D=o(k)$, use

| Lattice | Plane Gram entries $(11,12,22)$ | $a$ | $\mathbf c$ |
|---|---|---|---|
| $Y$ | $(d,u,e)$ | $1$ | $(D\bmod 2,0)$ |
| $X$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

Choose $A\equiv(r+1)/2+m\bmod r$ with $A\equiv D\bmod2$.
Then $A^2\equiv D\equiv-e\bmod4$, $W^2\equiv-d\bmod4k$ and
$AW\equiv u\bmod2r$ by reduction modulo $r$ and parity.
The two algebras agree. After the rational shifts of the plane
coordinates, multiply the second plane coordinate in $X$ by $r$
and divide the height coordinate by $r$ to obtain the form of $Y$.
This positive-determinant isometry preserves the product.

Write $v,w$ for the plane basis of $Y$, so $v,rw$ is that of $X$.
The minimum of $Y$ is $e$. Indeed $w,v$ are reduced if $2u\le e$.
Otherwise $w,v-w$ are reduced since $|u-e|<e/2$ eventually and
$\|v-w\|^2=e+2m$. Outside this plane the cost is at least $N$.
In the plane of $X$ the transverse cost $4kN/d$ exceeds $d$.
For last coordinate one and second coordinate zero the shift is
as in (4). The least rounded norm is

$$
 L=kd+b(m-D)-bm^2/d-d\delta(1-\delta).
 \tag{6}
$$

This is the second expression of (5) by completing the square.
Changing the second coordinate increases the transverse cost by
at least $4N/d>d/4$, more than any possible axial saving. Negation
handles last coordinate minus one, and $4N/k>L$ for large $r$
since $4N/(k^2d)\to13/4$. Hence $L$ is the first norm outside
the plane of $X$ and $d_X=d$.

Every primitive $iv+jrw$ of $X$ below $ke$ stays primitive in $Y$,
since loss of primitivity requires $r\mid i$ and then its norm is
at least $ke$. Thus no excess is possible below $\min(ke,L)$.
If $N=p$ is prime, the orders are maximal by the
[prime discriminant criterion](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
At $ke<p$, the vector $rw$ is primitive in $X$ and imprimitive
in $Y$, with no competing sign pair by short-norm uniqueness.
At $L<p$ the completing vector cannot occur in $Y$ by three-norm
rigidity using $d,ke,L$. Consequently $h_X=\min(ke,L)$ at a
prime. Under (3), $\delta=o(1)$, so both terms are $kd+o(k^2)$.
Equation (5) and the lower bound for the deficit of $U$ prove
sufficiency. In fact the pair is eventually the unique maximizer
by isolation.

## 3. A large box respecting the rounding condition

Take $\eta=1/200$, $H=r^{2-\eta}$. Choose integers

$$
 j\in\mathcal J=
 \{j\in\mathbb Z:4H\le j<5H,\ \|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le r^{-\eta}\},
 \qquad H<l<2H,\qquad m=4j,\quad D=4l .
$$

Then $\delta\le (1+o(1))r^{-\eta}$ by (4), and

$$
 N=N(j,l)=3q^2+4q(j-l)-4j^2 .
 \tag{7}
$$

All these integers are odd. For fixed $r$ they are distinct because
$4j^2<q$ eventually, so reducing (7) modulo $q$ recovers $j$
and then (7) recovers $l$. From (6),

$$
 L-ke=bm-(b-k)D-bm^2/d-d\delta(1-\delta)
 \ge (64/3-8/3-13/3-o(1))kH>0.
$$

We exclude possible primitive representations of $ke$ in $Y$
directly, without using prime discriminant rigidity. Such a
representation lies in the plane and would satisfy

$$
 d(i^2+is+s^2-k)=2mis+D(s^2-k)
$$

for integers $i,s$ with $|i|,|s|\ll r$, since the plane's least
Gram eigenvalue is $\gg d$. The right hand side is $O(Hk)=o(d)$.
Hence $i^2+is+s^2=k$. Primitivity excludes $i=0$ since then
$s=\pm r$. Thus $D(i+s)=2ms$ and $i+s\ne0$. For fixed $j$ this
excludes at most $O(r)$ choices of $l$ by counting $s$, with at
most two choices of $i$ per $s$. In total the discarded count
is $O(Hr)$.

In $X$ the only primitive vectors at $ke$ are $\pm rw$.
The coefficient on $rw$ must be $\pm1$ since twice its transverse
length already exceeds $\sqrt{ke}$ and the first line has primitive
norm $d$. The other possible first coordinate for coefficient one
is $-2ru/d=-r+2rm/d$, not an integer since $0<2rm/d=o(1)$.
Consequently every remaining candidate gives $h_X=ke$, with the
claimed counts, and (1) follows from the first line of (5).

## 4. Divisibility on average

Fix a smooth function $0\le\psi\le1$ supported in $(1,2)$ with
positive integral. Give (7) weight $\psi(l/H)$. Put
$\Psi=\sum_l\psi(l/H)$, and let $\mathcal W_\nu$ be the weight
of candidates divisible by $\nu$. We shall prove

$$
 \begin{gathered}
 \mathcal W=\mathcal W_1=|\mathcal J|\Psi\asymp r^{3.985},\qquad
 g(\nu)=\mathbf1_{2\nmid\nu}/\nu,\qquad D_*=r^{2.96},\\
 \sum_{\nu\le D_*,\ \nu\ {\rm squarefree}}
 |\mathcal W_\nu-g(\nu)\mathcal W|\le r^{3.97+o(1)} .
 \tag{8}
 \end{gathered}
$$

All powers written as terminating decimals are exact. The estimate
is for a fixed $r$. In particular $q$ can be composite and has no
smoothness restriction.

**Fourier expansion.** For an odd squarefree $\nu$ write
$g_0=(\nu,q)$ and $f=\nu/g_0$. Then $g_0\mid j$ is necessary
and sufficient at the primes of $g_0$, while modulo $f$ we need

$$
 l\equiv 3q\bar4+j-\bar q j^2\bmod f.
 \tag{9}
$$

Bars denote inverses. The same description works for any odd
$f$ coprime to $q$ when $g_0=1$. Put
$J_{g_0}=|\{j\in\mathcal J:g_0\mid j\}|$. As $r\nmid q$,
each full period of $r$ consecutive multiples of $g_0$ contains
$2r^{1-\eta}+O(1)$ admissible residues. Thus

$$
 |\mathcal J|\sim 2H r^{-\eta},\qquad
 J_{g_0}=|\mathcal J|/g_0+O(r)
$$

by comparing complete periods, using the exact same count per period.
The term at frequency zero of (9) is $J_{g_0}\Psi/f$.
Its total discrepancy from $\mathcal W/\nu$ is at most
$O(Hr\tau(q)\log D_*)=r^{3+o(1)}$. For $g_0>r^{0.55}$ the
remaining discrepancy per modulus is $O(H/g_0)$ by counting $l$
in a progression with bounded variation for each $j$.
Here $J_{g_0}\le 5H/g_0$. Thus this part costs at most
$O(HD_*\tau(q)r^{-1.1})$.

For $g_0\le r^{0.55}$ split $f$ into dyadic ranges
$U\le f<2U$. Let $\mathrm e(t)=\exp(2\pi i t)$.
For $0<|a|\le f/2$ the absolute value of the normalized Fourier
coefficient from $l$ is bounded by

$$
 \ll_B (H/U)(1+H|a|/U)^{-B}
$$

for every fixed $B$, by Poisson summation. We can truncate at
$|a|\le (U/H)r^{0.01}$ with total error $O(r^{-10})$ by taking
$B$ sufficiently large, also for the prime squares in Section 5.
Thus we can assume $U\ge H r^{-0.01}$, and the sum of the
coefficient bounds over $a$ is $O(1)$.

The indicator $\|2j/r-1/2\|\le r^{-\eta}$ has a Fourier expansion
modulo $r$ with coefficient absolute sum $O(\log r)$, by summing
a geometric progression on the interval of allowed $2j\bmod r$.
This remains true for $j=g_0 v$. Up to this loss, it suffices
for each fixed nonzero $a$ to sum over $f$ the quantities

$$
 S_f=\sup_{\beta\in\mathbb R}\left|
 \sum_{4H/g_0\le v<5H/g_0}
 \mathrm e\left(\frac{a\bar q g_0^2}{f}v^2+\beta v\right)
 \right|.
$$

All bounds include both signs of $a$. No coprimality between
$a$ and $f$ is required.

**Large values.** For $Z\ge r^{1.01}$ we claim

$$
 \#\{f\in[U,2U): (f,q)=1,\ S_f\ge Z\}
 \ \ll\ r^{o(1)}\frac{H^2}{Z^2}\left(1+\frac U{Z^2}\right)
 \tag{10}
$$

in the ranges just specified. The same estimate holds for
$g_0=1$, $U\le r^{4.2}$ and $Z\ge r^{1.75}$ with the same
frequency cutoff.

Here are details of the inverse estimate. If $\alpha$ is the
quadratic coefficient and $|\alpha-c/b|\le b^{-2}$ with $(c,b)=1$,
then differencing once gives

$$
 S_f^2\ll H^2/b+(H+b)\log(2b).
$$

Indeed the squared sum is bounded by $O(H)$ plus a constant times
$\sum_{1\le j\le 2H}\min(2H,1/\|2j\alpha\|)$, with the first
entry used at zero. In blocks of $\lfloor b/4\rfloor$ consecutive
indices the points are separated by at least $1/(2b)$ modulo one
by comparison with $2jc/b$. Summing the harmonic bound in each
block proves the estimate, with bounded $b$ trivial.

Apply Dirichlet approximation with denominator bound
$Q=\lfloor Z^2/(\log r)^3\rfloor$. Then $b\le Q$ and
$|b\alpha-c|\le1/Q$. Since $H\log r=o(Z^2)$ we must have
$b\ll H^2/Z^2$. Taking $\alpha=a\bar q g_0^2/f$, the integer

$$
 w=ba\bar q g_0^2-cf
$$

satisfies $|w|\ll U(\log r)^3/Z^2$ and
$f\mid abg_0^2-qw$. This last integer is nonzero. In the first
range, $U\le D_*/g_0$ gives

$$
 0<|abg_0^2|\ll D_*g_0 H r^{0.01}/Z^2
 \ll r^{3.5}<q
$$

for large $r$. In the second range the bound is
$O(r^{4.2}H r^{0.01}/Z^2)=O(r^{2.705})<q$.
These inequalities include $w=0$. Each possible pair $b,w$
therefore gives at most $r^{o(1)}$ divisors $f$, by the elementary
divisor bound since the integers have polynomial size. This proves
(10).

For the first range, use the trivial count below $Z_0=r^{1.01}$
and sum (10) over dyadic $Z\ge Z_0$ to get

$$
 \sum_f S_f\ll UZ_0+
 r^{o(1)}H^2(Z_0^{-1}+U Z_0^{-3})
 \ll U r^{1.01+o(1)}.
$$

The last estimate uses $U\ge H r^{-0.01}$. Multiplying by the
Fourier bounds above and summing over the dyadic ranges and
$g_0\mid q$ now costs at most $D_*r^{1.01+o(1)}$, proving (8).

## 5. Excluding square factors

Put $z=D_*^{1/4}=r^{0.74}$. The total weight with $\ell^2\mid N$
for some prime $\ell\ge z$ is $o(\mathcal W/\log r)$.

* For $\ell\mid q$, necessarily $\ell\mid j$. Summing these
  contributions costs $O(H^2\tau(q)/z)$. For the other primes
  $z\le\ell<r^{1.95}$ use the unique class of $l\bmod\ell^2$
  from (9). The cost is $O(H^2/z+H r^{1.95})$.
* For $r^{1.95}\le\ell\le r^{2.1}$ with $\ell\nmid q$, apply
  the Fourier estimate with $g_0=1$, $f=\ell^2$. The zero
  frequencies cost $O(\mathcal W/r^{1.95})$. For $U\le f<2U$
  there are at most $O(\sqrt U)$ such moduli. Use (10) at
  $Z_0=r^{1.75}$ and above. For each $a$ the total of the $S_f$
  over these moduli is
  $$
   \ll \sqrt U Z_0+
      r^{o(1)}H^2(Z_0^{-1}+U Z_0^{-3})
   \ll r^{3.85+o(1)} .
  $$
  Summing Fourier coefficients and dyadic ranges retains this bound.
* For $\ell>r^{2.1}$ write $N=v\ell^2$ with $v\ll r^{3.8}$.
  All the $N$ lie in a single interval of length $O(r^6)$
  at height $\asymp r^8$. For each $v$ there are at most
  $O(1+r^2/\sqrt v)$ integers $\ell$. Distinctness in Section 3
  gives total cost $O(r^{3.9})$.

All these exponents are smaller than $3.985$.

## 6. Weighted linear sieve

Use the [linear sieve, Merikoski, Lemma 14](https://arxiv.org/pdf/1811.03008#page=14)
with the density $g$ of (8). The weights are nonnegative and the
dimension-one product hypothesis follows from Mertens' theorem.
Write $V(z)=\prod_{\ell<z}(1-g(\ell))\gg1/\log r$ over primes.
Let $S$ be the weight with no prime factor below $z$.
The lower sieve at level $D_*$ gives

$$
 S\ge (2e^\gamma(\log3)/4-o(1))\mathcal W V(z)
$$

using (8) and $s=\log D_*/\log z=4$. Here $\gamma$ is Euler's
constant. Put $y=D_*^{0.995}$. For a prime $z\le\ell<y$ denote
by $S_\ell$ the weight in $S$ divisible by $\ell$ and put
$t=\log\ell/\log D_*$. Apply the upper sieve at level
$D_*/\ell$ and cutoff $w=\min(z,D_*/\ell)$ on the multiples
of $\ell$. Its parameter lies in $[1,3]$, with upper function
$2e^\gamma/s$. The estimate $V(w)/V(z)\le(1+o(1))\log z/\log w$
is uniform since $w\ge D_*^{0.005}$. Hence

$$
 S_\ell\le\left(\frac{2e^\gamma}{4(1-t)}+o(1)\right)
 \frac{\mathcal W V(z)}{\ell}
 +\sum_{\substack{d\le D_*/\ell\\d\mid\prod_{a<w,\ a\ {\rm prime}}a}}
 |\mathcal W_{\ell d}-\mathcal W g(\ell d)|.
$$

For precision, push the weight on each multiple of $\ell$ onto
the product of its distinct prime factors below $w$. The sieve
density for that sequence agrees with $g$ below $w$ and vanishes
above or at $w$, with mass parameter $\mathcal W/\ell$.
Thus the displayed remainder needs only $d$ supported below $w$.
Endpoint conventions for the sieve products cost relative $o(1)$.
In particular $\ell d$ is squarefree and the sum of the remainders
over $\ell$ costs at most $r^{3.97+o(1)}$ by (8), even allowing
divisor multiplicities.

Use the [logarithmic weights](https://arxiv.org/pdf/2012.11565#page=5)
as in [the arithmetic progression sieve](unequal-parity-almost.md#2-a-weighted-linear-sieve-for-the-free-parameter).
Since $1-\log\ell/\log y\le1-t$, Mertens' theorem gives

$$
 \sum_{z\le\ell<y}(1-\log\ell/\log y)S_\ell
 \le\left(\frac{\log4}{\log3}+o(1)\right)S .
$$

By Section 5 we lose $o(S)$ in restricting to squarefree values.
Each such value in $S$ with at least four prime factors contributes
a multiplier at least
$4-\log N/\log y=4-8/(2.96\cdot0.995)+o(1)>1.28$.
Indeed all factors at or above $y$ would give nonpositive terms.
Since $\log4/\log3<1.27$, a positive proportion of $S$ remains
squarefree with at most three prime factors. The exclusions of
Section 3 cost $O(Hr)=o(S)$. As individual weights are at most
one, this proves the count and (1).

## 7. Prescribing the residue and summing over the index

The restriction $N\equiv3\bmod4$ is forced in (3). Indeed
$q=kb-W^2/4\equiv1\bmod4$. From odd $N$ in (2) we get
$D\equiv m/2\bmod2$, so either $4\mid m,D$ or $m\equiv2$ and
$D\equiv1\bmod4$. Both give $N\equiv3\bmod4$.

Fix $B\ge1$ and a reduced class $a\bmod4B$ with this property.
Take $r\equiv1\bmod48B$, so $q\equiv1\bmod4B$ by the polynomial
for $12q$. Restrict

$$
 j=Bj',\qquad l=l_0+Bl',\qquad l_0\equiv(3-a)/4\bmod B.
$$

Equation (7) gives the desired residue. This leaves a fixed
proportion of the box by complete periods in $j'$ and a smooth
progression sum in $l'$. In (8) take
$g(\nu)=\mathbf1_{(\nu,2B)=1}/\nu$. Only $\nu$ coprime to $2B$
need be considered. Then $g_0\mid j'$ and (9) becomes

$$
 l'\equiv (3q\bar4-l_0)\bar B+j'-B\bar q(j')^2\bmod f .
$$

The only changes to the large-value argument are fixed factors in
the Fourier bounds, the replacement of $a$ there by $Ba$ in the
quadratic coefficient and a fixed scaling of the interval of
summation. In particular $|abg_0^2|=o(q)$ there still holds with
the extra factor. All primes dividing $2B$ are excluded by the
prescribed class, and the sieve product loses only fixed factors.
The square-factor and collision estimates still bound the discarded
counts. This proves the same lower bound at every sufficiently
large prime $r$ in the specified progression, with constants
allowed to depend on $B$.

Finally take $r$ in $[cR,c'R]$ with
$1<169c^8/48<169(c')^8/48<2$. Since $N=3q^2+O(R^6)$ and
$3q^2\sim169r^8/48$, all values lie in $(P,2P]$ for large $P$.
The derivative of the polynomial $3q^2$ in $r$ is $\gg R^7$ on
this interval, so the sets from different indices are disjoint.
The prime number theorem in a fixed progression supplies
$\gg_B R/\log R$ indices, proving the claimed count.

## 8. What remains for the prime problem

For comparison, [Iwaniec's theorem on binary quadratic
polynomials](https://doi.org/10.4064/aa-24-5-435-459)
counts primes represented by a fixed polynomial. In (7) the
coefficients vary with $r$ and both arguments are restricted.
Even for a fixed $r$, Dirichlet's theorem in the $l$ variable would
leave the required interval uncontrolled.

The step left open is to find prime values under the joint
restrictions (3). At a fixed $j$ in (7) the progression has
step $4q\asymp N^{1/2}$ and the available interval has length $O(qH)$.
The divisor estimates here control small factors on average.
They do not exclude the products of two or three large primes
that the final weights permit.
