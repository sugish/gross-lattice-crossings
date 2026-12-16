# Almost-prime inputs at the parity-restricted cubic endpoint

Use the [parity-restricted cubic theorem](unequal-parity-cubic.md),
including its constants $C,M,D_0$ and statistic $T(p)$. We give an
unconditional count on both sides of the remaining prime-values
problem. The upper bound concerns the original prime problem. The
matching lower bound allows up to nine prime factors of the parameter.
In the latter construction we still determine the first primitive
excess of **Gross lattices of two orders in the same definite
rational quaternion algebra**.

At the coarser square-root scale, [§5](#5-three-prime-factors-at-the-square-root-scale)
gives a criterion for the prime liminf and an unconditional construction
with **squarefree** reduced discriminant having at most **three** prime
factors. [Four examples](#6-exact-examples) include a prime and a
composite reduced discriminant for each construction.

Write $\Omega(N)$ for the number of prime factors counted with
multiplicity, $P^-(N)$ for the least prime factor and
$x_N=\sqrt{C/M}\,N^{1/8}$. Fix $B>0$ and

$$
 \eta_0=\frac{8}{10-\log 4/\log 3}=0.915526\ldots,\qquad
 \eta_0<\eta<1,\qquad R=P^{1/8}.
$$

**Prime upper bound.** As $P\to\infty$,

$$
 \#\{P<p\le2P:\ p\text{ prime},\ p\equiv1\bmod4,\
      T(p)\le 23/16+B x_p^{\eta-1}\}
 \ll_{B,\eta}\frac{R^{1+\eta}}{(\log R)^2}.                   \tag{1}
$$

**Almost-prime lower bound.** At least $\gg R^{1+\eta}/(\log R)^2$
distinct integers $P<N\le2P$ arise from the same formula for the
parameter, with the index $r$ still prime, and satisfy

$$
 \Omega(N)\le9,\qquad P^-(N)>r^{9/40}.
$$

For each there are two nonconjugate orders of reduced discriminant
$N$ with Gross lattices $X,Y$ as in §1, first excess $h_X$ and
primitive counts $(2,0)$ there, such that

$$
 \frac{CN^{3/4}-(29/8)D_0\sqrt N-h_X}{x_N^3}
 \le \frac{23}{16}+B x_N^{\eta-1}.                            \tag{2}
$$

One can prescribe any class $1,5,13,17\bmod24$ for $N$ and any
finite list of Legendre signs $(N/\ell)=\pm1$ at distinct primes
$\ell\ge5$. The implied lower constant can depend on these choices,
$B$ and $\eta$.

Even with no sign prescriptions, we do not know how to ensure
$\Omega(N)=1$ infinitely often. For composite $N$ we make no
claim of maximal orders at a prime or of a maximum $U(N)$. In
particular (2) does not show that the prime liminf is attained.

## 1. The lattices without a primality assumption on the parameter

For a large prime $r\equiv3\bmod32$ put

$$
 \begin{aligned}
 k&=r^2,\quad W=k-1,\quad b_0=(4k-7)/3,\quad
 d=4kb_0-W^2,\quad q=d/4,\\
 m&=(39r+11)r/8+2,\quad u=d/2-m,\quad
 e=d-D,\quad A=(3r+5)/2,\\
 N_D(r)&=(de-u^2)/4=3q^2+(m-D)q-(m/2)^2.
 \end{aligned}                                                \tag{3}
$$

Take $D\equiv1\bmod4$ with $1\le D\le H_0r$ and $H_0>0$ fixed.
Write $N=N_D(r)$. For either row of the table use the displayed
symmetric plane Gram matrix $J$, parameter $j$ and column $v$.

| Lattice | Gram entries $(11,12,22)$ | $j$ | $v^t$ |
|---|---|---|---|
| $Y$ | $(d,u,e)$ | $1$ | $(1,0)$ |
| $X$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

The matrix and its adjugate are

$$
 S=\begin{pmatrix}
   (\operatorname{adj}J+vv^t)/(2j)&v\\
   v^t&2j
 \end{pmatrix},\qquad G=\operatorname{adj}S.
$$

The [label verification](unequal-parity-cubic.md#2-constructing-the-pair)
uses only the congruences on $r,D$. Thus $S$ is even integral,
and the Schur complement gives positive definiteness,
$\det S=2N$ and
$G(a,z)=J(a-zv/(2j))+(N/j)z^2$. By the
[explicit order construction](unequal-secondary-sieve.md#2-actual-orders),
each adjugate is the Gram matrix of the Gross lattice of an order
of reduced discriminant $N$. In the shifted coordinates
$(a-zv/(2j),z)$, the map $\operatorname{diag}(1,r,1/r)$ from
$X$ to $Y$ is an orientation-preserving rational isometry, hence
identifies the two quaternion algebras by the same construction.
The different minima below exclude conjugacy.

The same size and rounding calculations there are independent of
primality. In particular $N\sim 169r^8/48$, the minima are $d,e$,
and the least norm outside the plane in $X$ occurs precisely at
$\pm((r+5)/4,0,1)$ and equals

$$
 L=ke-\frac{48r^3+2947r^2+1566r+8699+256(k-7)(D-1)}{768}
   =L_0(r)-b_0D.                                             \tag{4}
$$

Indeed $4kN/d>d$ in the plane, $4N/d>d/4$ excludes the other
second coordinates when $z=1$, and $4N/k>ke$ excludes $|z|\ge2$.
We have $d<L<ke<N$. Below $ke$ the plane map
$(a,b)\mapsto(a,rb)$ takes primitive vectors to primitive vectors.
A failure forces $r\mid a$ since $r$ is prime, and thus norm at least
$ke$ since the minimum in $Y$ is $e$. To conclude that $h_X=L$
it suffices to exclude any representation of $L$ in $Y$. The
three-norm rigidity theorem at prime discriminant is unavailable here.

**Collision bound.** For each $r$ at most $r^{o(1)}$ choices of $D$
in this entire range can give a representation of $L$ in $Y$.
Indeed the height cost in $Y$ is at least $N$, so we need

$$
 d(a^2+ab+b^2)-2mab-Db^2=L_0(r)-b_0D.                         \tag{5}
$$

Since $e-u\gg d$ and $L\ll kd$, both $a,b$ are $O(r)$. Now
$m=O(k)$ and $L-kd=O(r^3)$ give $a^2+ab+b^2=k+O(1)$.
Each pair determines at most one $D$ since $b_0\equiv7\bmod8$
and hence $b_0\ne b^2$. The [Lean lemmas](../../../lean/GrossCrossings/Directional/DelayParityAlmost.lean)
check the elementary congruence and uniqueness in (5).

For completeness, each positive integer $s=k+O(1)$ has $r^{o(1)}$
representations by this binary form. After dividing $a,b$ by their
gcd, the primitive norm is some $s'\mid s$. The second coordinate
is a unit modulo $s'$ and the first divided by the second is a
root of $t^2+t+1$ there. There are at most $2^{\omega(s')}$
roots by the Chinese remainder theorem, since the only repeated
prime-field root is at three and does not lift modulo nine.
For a fixed root the determinant with any one such vector is a
multiple of $s'$ of absolute value at most $2s'/\sqrt3$ by the
Gram determinant inequality. The three possible values give at
most six vectors by intersecting lines with an ellipse. This proves
the estimate by the divisor bound, including $s'=1$ directly.

For all remaining $D$, (5) fails. Hence no primitive plane vector
in $X$ has norm $L$ either. The first excess is $h_X=L$ with
counts $(2,0)$. The expansion in [the cubic proof](unequal-parity-cubic.md#2-constructing-the-pair)
is algebraic in (3)–(4) and gives, uniformly in these parameters,

$$
 \frac{CN^{3/4}-(29/8)D_0\sqrt N-h_X}{x_N^3}
 =\frac{23}{16}+\frac{D}{3r}+O_{H_0}(1/r).                    \tag{6}
$$

## 2. A weighted linear sieve for the free parameter

Here is the precise consequence of the linear sieve we need. Let
$H$ distinct positive integers form an arithmetic progression with
first term coprime to its step. Suppose their maximum is at most
$H^\xi$, with $j$ a fixed positive integer and

$$
 \xi<j+1-\frac{\log4}{\log3}.
$$

Then for any fixed $0<\sigma<1/4$, at least
$\gg_{\xi,j,\sigma}H/\log H$ terms $n$ have $\Omega(n)\le j$ and
no prime factor below $H^\sigma$. The step may vary.

Choose a sufficiently small fixed $\epsilon>0$ so that
$(1-\epsilon)/4>\sigma$ and
$j+1-\xi/(1-\epsilon)^2>\log4/\log3$. Put

$$
 D_*=H^{1-\epsilon},\qquad z=D_*^{1/4},\qquad y=D_*^{1-\epsilon}.
$$

For the absolute step $b$ put $g(d)=\mathbf1_{(d,b)=1}/d$ and
$V(z)=\prod_{\ell<z}(1-g(\ell))$ over primes. The number of
terms divisible by $d$ is $Hg(d)+O(1)$, including when $d$ shares a
factor with $b$. Mertens' estimate gives $V(z)\gg1/\log H$ and

$$
 V(w)/V(z)\le(\log z/\log w)(1+O(1/\log w)),\quad 2\le w\le z,
$$

uniformly, by discarding omitted factors in the upper bound.
Use [Merikoski, Lemma 14 and the preceding formulas](https://arxiv.org/pdf/1811.03008#page=14)
with level $D_*$. Including or excluding a prime exactly at a sieve
limit changes the product by a factor $1+O(1/z)$ at limit $z$.
The count $S$ of terms free of prime divisors below $z$ satisfies

$$
 S\ge \left(\frac{2e^\gamma}{4}\log3-o(1)\right)H V(z)
$$

since $D_*=o(HV(z))$. In applying the sieve one may take
$\epsilon$ irrational with $D_*$ nonintegral and $z$ nonintegral
for all integers $H\ge2$ by avoiding countably many choices.

For a prime $z\le\ell<y$ coprime to $b$, write
$t=\log\ell/\log D_*$. Apply the upper sieve to $n/\ell$ from
terms divisible by $\ell$, using level $D_*/\ell$ and sieve limit
$w=\min(z,D_*/\ell)$. Divisibility by $d$ in this sequence has
main term $(H/\ell)g(d)$ and error $O(1)$. Its sieve parameter
$\log(D_*/\ell)/\log w$ is between one and three. This bounds
the count $S_\ell$ among the $S$ terms divisible by $\ell$ by

$$
 S_\ell\le
 \left(\frac{2e^\gamma}{4(1-t)}+o(1)\right)\frac{HV(z)}{\ell}
       +O(D_*/\ell).
$$

Here $w\ge D_*^\epsilon$ and the product ratio above handles
$w<z$. If $\ell\mid b$, then $S_\ell=0$.
Weight these estimates by $1-\log\ell/\log y\le1-t$. Mertens'
theorem and $\sum_{z\le\ell<y}1/\ell\le\log4+o(1)$ give

$$
 \sum_{z\le\ell<y}\left(1-\frac{\log\ell}{\log y}\right)S_\ell
 \le \left(\frac{\log4}{\log3}+o(1)\right) S.
$$

Remove terms divisible by $\ell^2$ for any prime in this range.
They number $O(H/z+y)=o(S)$. Each surviving term with at least
$j+1$ prime factors counted with multiplicity contributes at least
$j+1-\log n/\log y\ge j+1-\xi/(1-\epsilon)^2$ to this weighted
sum. Indeed factors at or above $y$ would have nonpositive weight
and the smaller ones occur just once. The strict margin leaves a
positive proportion of $S$ with the asserted properties.

## 3. Producing many distinct inputs

Fix a target class and signs as in the theorem. The two polynomials
$13r^4-22r^2-3$ and $39r^2+11r+16$ have nonzero resultant
$170570244$. Include all its prime divisors at least five among
the prescriptions, using either sign where none was required.
By [the local sign calculation](unequal-parity-cubic.md#3-prime-values-with-prescribed-signs)
we can choose a fixed reduced progression of $r$ satisfying the
required row modulo 576 and making $N_1(r)$ have all the desired
signs. This uses only the local calculation. The prime number
theorem in a fixed progression supplies primes $r$.

Let $b$ be 24 times the product of all the prescribed primes.
Take $D\equiv1\bmod b$, so $N_D(r)$ has the same class and signs.
We have $(N_1(r),bq)=1$. Indeed a prime dividing $q$ and $N_1(r)$
would divide $m/2$ by (3), and hence the resultant. Every such
prime was already excluded, including two and three by the class
modulo 24. Thus varying $D$ gives a primitive progression of step
$bq$ in absolute value.

In **any** interval of length $\kappa r^\eta$ inside $[1,H_0r]$,
with fixed $\kappa>0$, we have $H\asymp r^\eta$ terms. Their
maximum is $O(r^8)$, so take $8/\eta<\xi<10-\log4/\log3$ and
$9/(40\eta)<\sigma<1/4$ in §2 with $j=9$. This leaves
$\gg r^\eta/\log r$ terms with the two factor bounds, even after
the $r^{o(1)}$ exclusions in §1. In particular we can force
$D/r$ to tend to any prescribed nonnegative constant by choosing
$H_0$ larger and placing the interval accordingly.

To get (2) choose $1\le D\le1+B r^\eta$. Then (6) suffices since
$x_N/r\to1$. Restrict $r$ to an interval
$[aR,a'R]$ with $1<169a^8/48<169(a')^8/48<2$. All constructed
$N$ then lie in $(P,2P]$ eventually. Different $r$ give disjoint
sets since $N_1'(r)\gg R^7$ on this interval and
$N_D(r)-N_1(r)=O(R^5)$. There are $\gg R/\log R$ primes $r$ in
the fixed progression there, proving the lower bound.

## 4. The original prime problem

For any $p$ counted in (1), the gap after the discrete minimum in
[equation (6) of the cubic proof](unequal-parity-cubic.md#1-the-two-bounds-at-the-cubic-scale)
forces $(w,t)=(11,2)$ for all sufficiently large $P$. Thus $r\asymp R$
and $D\ll_{B,\eta}R^\eta$, since
$T(p)\ge23/16+D/(3r)-O(1/r)$. For each $r$ the possible primes
lie in one residue class modulo $q$ in an interval of length
$O(qR^\eta)$. The class must be reduced because $p>q$. The
[Brun–Titchmarsh argument](unequal-rare.md#2-the-third-term-and-a-moving-fourth-term)
therefore gives $O((q/\varphi(q)) R^\eta/\log R)$ primes at this $r$.

Finally $\sum_{r\asymp R,\ r\ {\rm prime}}q/\varphi(q)\ll R/\log R$
by [the modulus average](unequal-rare.md#1-averaging-the-modulus)
with $13r^4-22r^2-3$ in place of its quartic. Indeed the factors
two and three cost only a constant. At each remaining prime the
polynomial is nonzero of degree at most four with nonzero constant
term. Thus the same reduced-root count and tail bound apply.
This proves (1).

## 5. Three prime factors at the square-root scale

To approach $D_1=(29/8)D_0$ in the deficit divided by $\sqrt N$
we can let $m$ vary as well. The extra freedom gives a stronger
factor bound.

**Prime criterion.** The equality
$\liminf_{p\equiv1\bmod4}\big(Cp^{3/4}-U(p)\big)/\sqrt p=D_1$
over primes is equivalent to the existence of primes $r\to\infty$
and positive integers $m,D$ with

$$
 \begin{gathered}
 m\equiv2\bmod4,\qquad D\equiv1\bmod4,\qquad
 m/k\to39/8,\quad D=o(k),\quad
 \operatorname{dist}(m/r,2\mathbb Z)\to0,\\
 N=3q^2+(m-D)q-(m/2)^2\quad\text{prime}.
 \end{gathered}                                                 \tag{7}
$$

Here $k,W,b_0,d,q$ are as in (3), without the restriction
$r\equiv3\bmod32$. In particular $q\equiv3\bmod4$ from
$k\equiv1\bmod24$. We now set $e=d-D$, $u=d/2-m$ and choose $A$
odd with $A\equiv(r+1)/2+m\bmod r$. As $AW\equiv u\bmod2r$,
the same labels as in §1 work.

For necessity use the equality regime of
[the parity bound](unequal-parity.md#2-uniqueness-in-the-equality-regime).
This already gives all of (7) except the distance condition.
The [shift calculation](unequal-parity-cubic.md#1-the-two-bounds-at-the-cubic-scale)
uses only the parameters of that regime, even when $T(p)$ is unbounded.
It gives the first exterior norm and its rounding loss

$$
 \begin{aligned}
 L&=kd-\tfrac32d+b_0(m-D)-b_0m^2/d-d\delta(1-\delta),\\
 \delta&=\tfrac12\operatorname{dist}((m-mW/d)/r,2\mathbb Z),\\
 CN^{3/4}-D_1\sqrt N-ke&=k(m-39k/8)+O(k).
 \end{aligned}                                                 \tag{8}
$$

Indeed $0<2u<e<d$ eventually and the competing exterior coordinates
are excluded as in §1. At a prime the upper bound $h_X\le L$
from three-norm rigidity gives $\delta=o(1)$, since
$-\tfrac32d+b_0m=o(k^2)$ and $h_X=ke+o(k^2)$.
Now $mW/d=O(1)$ gives (7). Conversely $N\equiv1\bmod4$, and
(7) yields $\delta=o(1)$, $L=ke+o(k^2)$. At a prime these orders
are maximal by the [prime criterion](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
The primitive transfer gives $U(N)\ge h_X\ge\min(ke,L)$, which
suffices by (8) and the parity lower bound.

**Unconditional construction.** For every sufficiently large prime
$r$ there are $\gg r^{3.985}/\log r$ distinct odd squarefree integers
$N\equiv1\bmod4$ of size $\sim169r^8/48$, with $\Omega(N)\le3$ and
$P^-(N)>r^{0.74}$, such that two nonconjugate orders of reduced
discriminant $N$ in the same definite rational quaternion algebra
have Gross lattices $X,Y$ satisfying

$$
 CN^{3/4}-h_X=D_1\sqrt N+O(\sqrt N\,r^{-1/200}).
 \tag{9}
$$

Again $d_X>d_Y$ and the counts at $h_X$ are $(2,0)$. With $r$
restricted to primes in a suitable fixed reduced progression one can
also prescribe the class and signs as in (2). For composite $N$ the
same limitations as in §1 apply.

### Geometry

Write $\epsilon=1/200$, $H=r^{2-\epsilon}$ and take

$$
 \begin{gathered}
 39k/32+4H\le j<39k/32+5H,\qquad
 \|2j/r\|_{\mathbb R/\mathbb Z}\le r^{-\epsilon},\qquad H<l<2H,\\
 m=4j+2,\qquad D=4l+1,\qquad
 N=3q^2+q+4q(j-l)-(2j+1)^2.
 \end{gathered}                                                 \tag{10}
$$

The parameters satisfy (7) apart from primality. The values $N$
are distinct for fixed $r$ since $(2j+1)^2/q\to351/64\in(5,6)$
uniformly. Reducing $-N$ modulo $q$ and adding $5q$ recovers
$(2j+1)^2$, then (10) recovers $l$. Moreover
$\delta\le r^{-\epsilon}+O(1/r)$. By (8),

$$
 L-ke\ \ge\
 \big(64/3-8/3-13/3-o(1)\big)kH>0.
$$

Here $-\tfrac32d+(39k/8)b_0=O(k)$, and the three displayed
contributions come from the displacement of $m$, from $D$ and
from rounding. Thus it is the plane obstruction that matters.

At $ke$ the only primitive vectors in $X$ are the two signs of the
second basis vector. Indeed absolute second coordinate at least two
costs at least $16kN/d>ke$, while for second coordinate one the
other possible first coordinate is $-2ru/d=-r+2rm/d$, nonintegral
since $0<2rm/d<1$ eventually. A primitive representation of $ke$
in $Y$ must lie in the plane and satisfy

$$
 d(a^2+ab+b^2-k)=2mab+D(b^2-k).
$$

As in §1 this gives $a^2+ab+b^2=k+O(1)$, hence $r^{o(1)}$
possible pairs. If $b=\pm r$, the equation gives $a=0$ or
$a=-2ub/d$, excluding primitivity or integrality. Otherwise each
pair excludes at most one $D$ at fixed $j$. Discarding
$O(H r^{o(1)})$ values therefore gives $h_X=ke$ with the
claimed counts. Equation (8) gives (9).

### Sieve with optional signs

We spell out the changes to the
[two-variable sieve](unequal-secondary-sieve.md#4-divisibility-on-average).
Without prescriptions take step $h=1$. With prescriptions set
$h=6\prod\ell$ over the specified primes and take
$r\equiv1\bmod 9\prod\ell$. Then $q\equiv-1\bmod\ell$ and
$q\equiv-1\bmod3$, so $q$ is a unit modulo $h$.
Restrict $j$ to zero modulo $h$. Choose one class for $l$ modulo
$h$ to impose the required nonzero residues at each odd prime
dividing $h$. This is possible by (10). Modulo eight one has
$N\equiv1+4(j-l)$ since $q\equiv7\bmod8$. Thus the parity of $l$
imposes the required class modulo eight. The Chinese remainder
theorem gives the classes simultaneously and the prime number theorem
in fixed progressions supplies $r$.

Use the weight $\psi(l/H)$ of the cited proof and denote its total
over the box by $\mathcal W$. The local density on squarefree moduli
is $g(\nu)=\mathbf1_{(\nu,2h)=1}/\nu$. We claim the same estimates

$$
 \mathcal W\asymp_h r^{3.985},\qquad
 \sum_{\substack{\nu\le r^{2.96}\\ \nu\ {\rm squarefree}}}
 |\mathcal W_\nu-g(\nu)\mathcal W|\le r^{3.97+o(1)}.
$$

For $(\nu,2h)=1$ write $g_0=(\nu,q)$ and $f=\nu/g_0$.
We require $2j+1\equiv0\bmod g_0$ and

$$
 l\equiv (3q+1)\bar4+j-\overline{4q}(2j+1)^2\bmod f .
$$

Thus $j=j_0+hg_0v$ and $l=l_0+hz$ for fixed residues, with a
single required class of $z$ modulo $f$. Since $hg_0$ is a unit
modulo $r$, the number of admissible $j$ is the count for $g_0=1$
divided by $g_0$, up to $O(r)$, by complete periods. The shift of
the long $j$ interval does not affect this argument. As in the
cited proof the zero-frequency error totals $O_h(Hr\tau(q)\log r)$.
For $g_0>r^{0.55}$ use $O_h(1+H/g_0)$ admissible $j$ and bounded
error in each progression of $l$. This costs at most
$r^{o(1)}r^{2.96}(r^{-0.55}+H r^{-1.10})$.

For $g_0\le r^{0.55}$ the Fourier decay and the $O(\log r)$
sum of absolute coefficients for the restriction modulo $r$ are
unchanged up to fixed factors. At nonzero frequency $a$ modulo $f$
the quadratic coefficient in $v$ is, up to sign,
$a h g_0^2\bar q/f$. Translating the interval changes only the
linear term, which is arbitrary in the
[large-value bound (10)](unequal-secondary-sieve.md#4-divisibility-on-average).
Its divisor argument now uses $abhg_0^2-qw$ in the notation there.
The additional fixed factor $h$ preserves both strict bounds
$|abhg_0^2|<q$, as the exponents there are at most $3.5$ and $2.705$.
Consequently the same sum over frequencies and moduli proves the
claimed error.

For [the square-factor removal](unequal-secondary-sieve.md#5-excluding-square-factors),
primes dividing $2h$ are absent. At primes $\ell\mid q$ the necessary
condition is $\ell\mid2j+1$, giving total weight
$O(H(1+H/r^{0.74})\tau(q))$. Elsewhere the unique class for $l$
modulo $\ell^2$ and the second range of the same large-value bound
apply. The final range $\ell>r^{2.1}$ uses distinctness and
$|N-3q^2|\ll r^6$, both verified above. Thus the loss stays
$o(\mathcal W/\log r)$. The [weighted sieve](unequal-secondary-sieve.md#6-weighted-linear-sieve)
applies unchanged since omitting the fixed primes of $h$ can only
improve the dimension-one product bound. It leaves
$\gg_h\mathcal W/\log r$ squarefree values with the asserted factor
bounds, more than enough for the exclusions in the geometry step.

## 6. Exact examples

At the same prime index $r=163$, both mechanisms occur for prime
reduced discriminants. In (3) an exterior vector gives the first
excess, while in (10) a plane vector loses primitivity in $Y$.
Changing only $D$ in each construction also gives a composite example.
In each row the smaller of the last two numbers is $h_X$, with
primitive counts $(2,0)$.

| Input and type of $N$ | $m$ | $D$ | $N$ | First exterior norm $L$ | Plane obstruction $ke$ |
|---|---:|---:|---:|---:|---:|
| (3), prime | 129750 | 25 | 1754347137470937733 | **81268090208868** | 81268090794331 |
| (3), composite | 129750 | 97 | 1754347082413327501 | **81268087658412** | 81268088881363 |
| (10), prime | 543982 | 104385 | 1754584023420013309 | 81278368684468 | **81265318053491** |
| (10), composite | 543982 | 104281 | 1754584102947672533 | 81278372368460 | **81265320816667** |

For either prime $p=N$ the corresponding orders are maximal in $B_{p,\infty}$.
Indeed, the algebra is definite, so some finite prime ramifies.
Its discriminant divides $p$ and must equal $p$, leaving index one
for each order in a maximal order. The different minima distinguish
the two types. We do not assert that these pairs maximize $h_X$.

In the two prime rows, respectively, use bases $a=5,6$ and

$$
\begin{aligned}
1754347137470937733-1&=2^2\cdot3\cdot1637\cdot3137\cdot28468926319,\\
1754584023420013309-1&=2^2\cdot3\cdot83\cdot101\cdot107\cdot241
                         \cdot15661\cdot43189 .
\end{aligned}
$$

The checker proves the factors prime by trial division, verifies
$a^{p-1}\equiv1\bmod p$ and tests $\gcd(a^{(p-1)/f}-1,p)=1$ for
every distinct prime factor $f$ of $p-1$. Thus $a$ has order $p-1$
modulo every prime divisor of $p$, forcing $p$ to be prime.

From this directory run [the checker](check_parity_almost.py) with
[its shared helpers](check_unequal_parity.py).

~~~sh
python -B -O check_parity_almost.py
~~~

It verifies the resultant, the factorization and factor-size bounds,
the labels and both primitive plane shells at the first excess.
These are finite checks. The uniform collision estimate, the sieve
and the asymptotic formulas are proved on paper.
