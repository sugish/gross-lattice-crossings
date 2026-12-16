# Primes in short windows around eighth powers

We count primes in a quadratic coset of smooth modulus, averaged
over arbitrary sufficiently numerous subsets of the prime centers.
The application to two lattice statistics is in
[the joint windows](joint-windows.md). The threshold may be ineffective.
The main point is to apply the explicit formula only on a set of
small measure in the frequency variable. This avoids a density
estimate away from one for a family of large conductor.

## Extensions beyond eighth powers

Below we use relative width $b=P^{-u}$ with $u<1/4$. Two extensions
retain the smooth modulus, the quadratic coset and the possible
exceptional-zero term. The conclusions are averages over centers.

| Centers in a fixed multiple of $[P,2P]$ | Sufficient absolute length | Proof |
|---|---|---|
| $(r/\lambda)^d$ for fixed $d>0$, $r$ in a sufficiently large subset of the integers near $P^{1/d}$ | $P^{17/30+\epsilon}$ | [Moments of the centers](general-windows.md#2-which-powers-and-how-many-centers) and [interpolation](general-windows.md#9-interpolation-for-all-fixed-powers) |
| The same with $0<d\le8$, including eighth powers of prime indices | $P^{11/21+\epsilon}$ | [Eighth moment](general-windows.md#7-a-gain-from-an-eighth-moment) |
| $K$ real centers, at most $bK P^{o(1)}$ per interval of length $bP$ | $P^{1/5+\epsilon}$ | [Weighted second moment and large values](spaced-centers.md#6-lengths-above-the-one-fifth-power) |

Here $\epsilon>0$ is fixed and the length is less than $P$ by a fixed
power. The first two rows allow **every** subset of size at least
$P^{1/d-\delta}$ for some sufficiently small fixed $\delta>0$ depending
on the parameters. For example the third row cannot justify the same
length at eighth powers, since $K\ll P^{1/8}$ there. The error in the
last row is uniform over the scaled endpoints after averaging. No row
requires a conjecture on prime gaps.

## 1. The prime estimate

Fix $a,c,\lambda>0$, $0<u_-\le u_+<1/4$ and an interval $J$ of positive
length with compact closure in $(0,\infty)$. Allow $u$ to vary with
$P$ in $[u_-,u_+]$, using the same width parameter for all centers.
Choose $u_+<\tau<1/4$ and put $T=P^\tau$. Let
$Q=P^{a+o(1)}$ be eight times an odd squarefree integer with
$P^+(Q)\ll\log Q$. Let $E$ be a coset of a subgroup of index $h$
in the units modulo $Q$, with quotient of exponent dividing two.
Write

$$
 h\mathbf 1_E(n)=\sum_\chi s_\chi\chi(n).
$$

These are the $h=P^{o(1)}$ characters of the quotient, all real,
with coefficients of modulus one and principal coefficient one.
Put $R=P^{1/8}$. Use **any** subset of the primes $r$ with
$r/R\in J$ of cardinality $K=RP^{-o(1)}$. In particular one may
restrict to any such subset with centers in $[P,2P]$. Put

$$
 x_r=(r/\lambda)^8,\quad D_r=x_r/P,\quad b=cP^{-u},\qquad
 g(y)=f((y-1)/b),                                            \tag{1}
$$

with $f$ any fixed smooth function of compact support on $\mathbb R$.
The support may lie on either side of zero or cross it.
Let $1-\delta_1$ be the possible exceptional
real zero in [the near-one estimate](near-one.md), and set
$\omega=\min(1,\delta_1\log Q)$, or one if absent. Write $s_E$
for the coefficient of its inducing character in the sum, taking
zero if absent. Omit every exceptional term when there is no such
zero. Then

$$
 \sum_r a_r\frac h{x_r}\sum_{p\bmod Q\in E}(\log p)g(p/x_r)
 = b\left(\int f\right)\sum_r a_r(1-s_E x_r^{-\delta_1})
       +o(bK\omega).                                          \tag{2}
$$

The inner sum is over primes and $a_r$ are arbitrary complex
coefficients of modulus at most one. Thus the sum of the **absolute**
errors at the individual centers is $o(bK\omega)$, by choosing
the phases to align them. For $a_r=1$ and $\int f>0$ the main
term is $\gg bK\omega$
since $\log x_r\asymp_a\log Q$. Siegel's bound gives
$\omega=P^{-o(1)}$. The estimate is uniform over the indicated
widths, cosets, coefficients and sets of centers. In fact it holds
for $K\ge RP^{-\epsilon_*}$ for a sufficiently small fixed
$\epsilon_*>0$, as made precise at the end of Section 3. The
proof also works for $a$ in any fixed compact subinterval of
$(0,\infty)$, taking a common height exponent $A$ with $4T\le Q^A$
and a common exceptional region as in [the repulsion estimate](twisted.md#2-repulsion-at-polynomial-heights).
Indeed along any sequence one may pass to a subsequence on which
$a$ converges and absorb the difference into the $o(1)$ exponent
in $Q$.

We use two inputs from
[the near-one argument](near-one.md), with the principal inducer
$\zeta$ included. For some fixed $s_0>0$,

$$
 \sum_\chi\sum_{\substack{\rho:\ |\Im\rho|\le 2T\\
                       \Re\rho>1-s_0}}^{\prime}
 P^{\Re\rho-1}=o(\omega),                                    \tag{3}
$$

where $\rho$ runs over nontrivial zeros of the primitive inducer
and the prime omits the exceptional zero. Also, for
$M(t)=\sum_r a_rD_r^{-1-it}$,

$$
 \int_{-T}^T|M(t)|^4\,dt\le R^4 P^{o(1)}.                     \tag{4}
$$

Indeed the square of $M$ has bounded coefficients on products of
two primes of size comparable to $R$. Integrating its absolute
square costs $O(TR^2+R^4\log P)$ by summing $O(R^2/|m-n|)$ off
the diagonal. We also have $|M(t)|\ll K$.

## 2. A small set of frequencies

Choose a fixed smooth $w$ compactly supported in $(0,\infty)$,
equal to one on a neighborhood of all $D_r\operatorname{supp} g$.
Let $\chi^*$ be the primitive inducer and set

$$
 A_\chi(t)=\frac1P\sum_n \Lambda(n)\chi^*(n)w(n/P)(n/P)^{it},
 \qquad G(t)=\int_0^\infty g(y)y^{-it}\frac{dy}{y}.
$$

The left side of (2) is, up to $O(KP^{-1/2+o(1)})$ from prime
powers and omitted Euler factors,

$$
 \frac1{2\pi}\sum_\chi s_\chi\int_{\mathbb R}
            G(t)M(t) A_\chi(t)\,dt.                          \tag{5}
$$

This is Mellin inversion. For every fixed $j$,
$G(t)\ll_j b(1+b|t|)^{-j}$. Thus the tail $|t|>T$ saves an
arbitrary power even for sums with coefficients $O(P^{o(1)})$
on the support of $w$.

For small fixed $\eta,\kappa>0$ to be specified, put

$$
 \mathcal E=\{t\in[-T,T]: |t|\le P^\eta
                         \ \text{or}\ |M(t)|>RP^{-\kappa}\}.
$$

By (4) its measure is at most $P^{\max(\eta,4\kappa)+o(1)}$.
Require $\max(\eta,4\kappa)<s_0$ and $\eta<\tau$.
Write $\widehat w(s)=\int_0^\infty w(y)y^{s-1}dy$.
On $\mathcal E$ use
[Helfgott, Lemma 4.1, (4.1)–(4.3)](https://arxiv.org/pdf/1305.2897#page=31)
with scale $P$, additive frequency zero and test $w(y)y^{it}$,
taking real and imaginary parts separately. The test vanishes near
zero and its first derivative has both norms $O(1+T)$. Thus

$$
 A_\chi(t)=\mathbf1_{\chi^*=1}\widehat w(1+it)
       -\sum_\rho P^{\rho-1}\widehat w(\rho+it)
       +O(P^{-1+\tau+o(1)}).
$$

Uniformly in the strip,
$|\widehat w(\rho+it)|\ll_j (1+|\Im\rho+t|)^{-j}$.
For $|\Im\rho|>2T$ this gives arbitrary power saving by the
unit-interval zero count $O(\log(Q(2+|\Im\rho|)))$ per character.
For $\Re\rho\le1-s_0$ the same count gives a pointwise total
$O(P^{-s_0+o(1)})$ over all characters. Integrating over
$\mathcal E$ still saves a fixed power. For each remaining
nonexceptional zero, the integral of the absolute transform over
$\mathcal E$ is $O(1)$, so (3) gives $o(bK\omega)$ in (5).

For the pole and possible exceptional zero only, extend the integral
back to the whole line. Their transforms decay rapidly outside
$|t|\le P^\eta$, so the error saves any fixed power. For real
$\beta=1$ or $1-\delta_1$, Mellin inversion gives

$$
 \frac{P^{\beta-1}}{2\pi}\int_{\mathbb R}
 G(t)M(t)\widehat w(\beta+it)\,dt
 =\sum_r a_r x_r^{\beta-1}\int_0^\infty g(y)y^{\beta-1}dy .
$$

Here $w(D_ry)=1$ on the support. The last integral is
$b\int f+O(b^2(1-\beta))$, and $b\delta_1=o(\omega)$.
This recovers exactly the main terms in (2) to the required accuracy.

## 3. The complementary frequencies

Write $\mathcal F=[-T,T]\setminus\mathcal E$. Use Vaughan's
identity with $V=P^{1/4}$, denoting truncations at $V$ by subscripts.
Here $1$ is the constant arithmetic function and $*$ is Dirichlet
convolution.

$$
 \Lambda=\mu_{\le V}*\log
  -\mu_{\le V}*1*\Lambda_{\le V}+\Lambda_{\le V}
  +(\mu_{>V}*1)*\Lambda_{>V}.
$$

This follows from $\mu*1$ being the convolution identity and
$1*\Lambda=\log$. The third term vanishes on the support.

**The last term.** Group its two factors into dyadic blocks of lengths
$H_1,H_2\gg P^{1/4}$ with $H_1H_2\asymp P$. Absorb the character
into their coefficients, bounded by $P^{o(1)}$. For coefficients
$a_n$ of this size supported in $[H,2H]$ and any real $v$,

$$
 \int_{-T}^T\left|\sum_n a_n n^{i(t+v)}\right|^2dt
 \le P^{o(1)}(T+H)H .
$$

This follows from the diagonal and the harmonic sum off it, as in
(4). Separate $w(n_1n_2/P)$ by its absolutely integrable Mellin
transform on the imaginary axis. For each shift $v$, Cauchy–Schwarz
and $T<P^{1/4}$ give an integral of the absolute product at most
$P^{1+o(1)}$. After division by $P$, the bound
$|M|\le RP^{-\kappa}$ on $\mathcal F$ gives a contribution to (5)
of at most $bRP^{-\kappa+o(1)}$, including all
characters and blocks.

**The first two terms.** Each has the form

$$
 \frac1P\sum_{m\le P^{1/2}} c_m\chi^*(m)
   \sum_n \chi^*(n) L(n)w(mn/P)(mn/P)^{it},                   \tag{6}
$$

where $|c_m|\le P^{o(1)}$ and $L(n)=1$ or $\log n$.
Put $N=P/m\ge P^{1/2}$. If $\chi^*=1$, compare the inner sum to
its integral by the first derivative bound for the summand. The
error is $O((1+T)\log P)$. The integral is
$O_j(N\log P\,(1+|t|)^{-j})$ by scaling and integration by parts.
On $\mathcal F$, $|t|>P^\eta$. Thus the integral part in (5) saves
arbitrary powers by choosing $j$ large. The summed rounding errors
cost at most $bK P^{-1/2+2\tau+o(1)}$, which suffices.

Suppose now that $\chi^*$ is nonprincipal. We bound (6) first over
the whole frequency line in (5), then subtract $\mathcal E$ and
the negligible tail. On the whole line Mellin inversion inserts
$g(mn/x_r)$ for each $r$. The inner sum without the phase is over
an interval of length $O(bN)$ and its weight has total variation
$O(\log P)$. Since $bN\gg P^{1/2-u_+}$, the interval character bound
below and partial summation give $O(bN P^{-c_1})$ for some
$c_1>0$, decreasing the saving to absorb logarithms. Thus this part
of (5) is $O(bK P^{-c_1+o(1)})$.

For the subtraction over $\mathcal E$, the inner sum in (6) is
$O(N P^{-c_2})$ uniformly for $|t|\le T$, for some fixed $c_2>0$.
Indeed the untwisted estimate on length $O(N)$ saves a power,
and partial summation costs $O((1+|t|)\log P)$. This suffices up to
$P^\xi$ for some sufficiently small fixed $\xi>0$. For
$P^\xi\le |t|\le T$ use the
[twisted estimate (2)](twisted.md#1-twisted-sums-at-polynomial-heights)
on boundedly many dyadic intervals, absorbing the frequency there.
Its parameters can be any fixed positive lower exponents less than
$\min(1,1/(2a))$ for the length and $\xi/a$ for the frequency, with upper
frequency exponent larger than $\tau/a$. Only the smooth weight
and $L(n)$ remain for partial summation. The saving $c_2$ is
independent of $\eta,\kappa$. Now take
$0<\eta<\tau$ and $\kappa>0$ with
$\max(\eta,4\kappa)<\min(c_2,s_0)$. The measure bound absorbs
the subtraction. The last Vaughan term is the only error estimated
with $R$ in place of $K$. Take $\epsilon_*=\kappa/2$ so that it
still saves a fixed power when $K\ge RP^{-\epsilon_*}$. All fixed
power savings dominate $h$ and $1/\omega$. This proves (2).

## 4. Uniformity in the interval origin

Here is a direct check of the untwisted estimate used in (6).
For fixed $\beta>0$, any interval of length at most $H$ with
$P^\beta\le H\ll P$ satisfies

$$
 \left|\sum_{n\in I}\chi^*(n)\right|\ll H P^{-c_3}
$$

for some $c_3=c_3(\beta,a)>0$ and every nonprincipal real primitive
inducer. If its conductor is at most $H^{1/2}$ use periodicity.
Otherwise select an odd divisor $q_0$ between $H^{1/4}$ and
$H^{1/3}$ by multiplying successive odd prime factors. Group the
remaining whole prime powers into $s=O_{a,\beta}(1)$ coprime factors
$d_i\le H^{1/2}$ as in the twisted estimate. The choices are possible
since each prime power is $O(\log P)$.

Apply the [periodic shift inequality (3)](twisted.md#1-twisted-sums-at-polynomial-heights)
with steps $d_i$ and lengths $\lfloor H/d_i\rfloor$ successively.
Only the character modulo $q_0$ remains, evaluated on the product of
the $2^s$ translates with shifts $\sum_{i\in S}h_i d_i$ over all
subsets $S$. The final interval is an intersection of translates.
Divide its sum by $H$ and bound it by the absolute normalized complete
sum modulo $q_0$ plus $O(q_0/H)$ by periodicity.

The shift averages of this nonnegative bound are dominated by
$O(1)$ times the uniform average modulo $q_0$, since each shift
range has length $\gg H^{1/2}$ and each $d_i$ is a unit there.
At each $\ell\mid q_0$ the chance of a collision of two translates
is $O_s(1/\ell)$ by their distinct linear expressions. Otherwise
the polynomial has simple roots, giving normalized absolute sum
$O_s(\ell^{-1/2})$ by
[Weil's bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).
By CRT the uniform average factors, giving $q_0^{-1/2+o(1)}$.
The diagonal shift terms cost $O(H^{-1/2})$ at each stage.
Successive Cauchy–Schwarz inequalities or Jensen's inequality
through the bounded number of square roots preserve a power saving.
This argument is independent of the position of $I$.

One can also use [Goldmakher, Theorem 3.1](https://arxiv.org/pdf/0712.1574#page=8).
Write $q$ for the conductor and choose $r=3$ in his Lemma 4,
so the small-prime part $q'$ is at most eight. For fixed $k\ge1$
the divisor function, powers of the largest prime factor and
logarithmic factors together cost $P^{o(1)}$. His interval bound is
thus at most
$H(q/H^{k+3})^{1/(8\cdot 2^k-2)}P^{o(1)}$
since the exponent of the interval length is positive.
Choose $(k+3)\beta>a$ to obtain a power saving.

## 5. Sharp endpoints

For a fixed bounded interval $I$ of positive length, any choice
of open or closed endpoints, and $a_r=1$, formula (2) also holds
with $f=\mathbf1_I$ and **relative** error $o(1)$ in the main
term. Indeed bound the indicator above and below by fixed smooth
compactly supported functions whose integrals differ by less than
an arbitrary $\epsilon>0$. Apply (2) before sending $\epsilon$ to
zero. This argument also permits nonnegative bounded coefficients
with $\sum_r a_r\gg K$. It gives no individual asymptotic at a
specified center.

[ShiftCore](../../../lean/GrossCrossings/Directional/ShiftCore.lean)
checks the measure and integral estimates on the small set given
the fourth moment and pointwise bound, the complementary power
comparison and the use of complex phases to sum absolute errors.
Mellin inversion, the moment bound, the prime estimates and the
zero-density argument are on paper.
