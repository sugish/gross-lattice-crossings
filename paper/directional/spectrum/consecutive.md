# Consecutive primes near the lower endpoint

Use the conventions for $Z_p=B(p)/p$ in the
[spectrum notes](README.md).
The inputs on the Gross side are the sign criterion and the moving-cutoff
comparison in [Section 1 of the windows note](windows.md).
The analytic argument below is on paper. Section 3 records the modifications to the sieve, including the 2-part of the modulus.

## Statement

Fix an integer $m\ge2$, and put $M=2000m^2$. There are constants $A>1$
and $D<\infty$ depending only on $m$, and an unbounded sequence of
scales $X$, with the following property. Given **any fixed list**
$c_1,\ldots,c_M>A/6$, there are $X^{1-o(1)}$ starting primes of
strings of $m$ consecutive primes

$$
 X/\log^2X < p_1<\cdots<p_m\le X,\qquad p_m-p_1\le D
$$

such that, for some $1\le i_1<\cdots<i_m\le M$,

$$
 (Z_{p_r}-1/6)\log p_r=c_{i_r}+o(1)\qquad(1\le r\le m). \tag{1}
$$

The error tends to zero uniformly over the strings for each fixed list.
The indices can depend on the string. A single choice works for
$X^{1-o(1)}$ starting primes along a further unbounded subsequence, by
finite pigeonholing. Here are three consequences.

* Take all $c_i=c$. Every specified $c>A/6$ is attainable simultaneously
  in all $m$ positions. For any fixed $C>A/6$, taking $A/6<c<C$ gives
  strings wholly inside $\mathcal A_C$ of the windows note.
* A strictly increasing list gives strictly increasing $Z_{p_r}$ for
  large $X$, since $\log p_r\sim\log X$ uniformly. A strictly decreasing
  list works in the other direction. The separations between the
  $Z_{p_r}$ in these examples are of order $1/\log X$.
* Fix $m$. Every infinite set of distinct constants in $(A/6,\infty)$
  contains an infinite subset such that **every** $m$ distinct members
  are attainable in both increasing and decreasing order in (1) along
  subsequences. Indeed color each $m$-element subset by the two truth
  values for attainability in these orders. Infinite Ramsey gives an
  infinite homogeneous subset. Applying (1) to any $M$ of its elements
  in each order shows that both truth values are positive.

There is no assertion about an arbitrary prescribed ordered $m$-tuple
of different constants. Nor is (1) an independence or relative-density
statement. The primes in (1) all have $Z_p\to1/6$. Their **scaled**
deviations are what can differ. Section 5 gives an all-scale version
for different **unscaled** cluster values, including the endpoint.

For comparison, [Shiu](https://doi.org/10.1112/S0024610799007863)
and [Maynard, Theorem 3.3](https://arxiv.org/pdf/1405.2593#page=3)
already give monochromatic strings for a fixed reduced class, the
latter with positive lower frequency for fixed length and modulus.
Thus a fixed neighborhood of any cluster value supports such strings
by selecting a fixed residue class from the spectrum proof.
[Lau, Theorem 1.5](https://arxiv.org/pdf/2409.12819v2#page=4)
gives an ordered selection result for a fixed squarefree modulus.
Here the parity condition uses 8, the quadratic restrictions grow
with $X$, and the shifts stay bounded. We give details for these
changes. The joint residue asymptotics in
[Lemke Oliver and Soundararajan](https://arxiv.org/abs/1603.03720)
are conjectural and are not used.

## 1. A scale where the necessary primes are available

All references to BFM below are to
[Banks, Freiberg and Maynard, arXiv:1404.5094v2, Section 4](https://arxiv.org/pdf/1404.5094v2#page=7).
Choose the fixed sieve dimension $k$ and then a sufficiently small fixed
$\epsilon>0$ as in Section 3 below. For large $X$ put

$$
 w=\epsilon\log X,\quad T=X^{4\epsilon},\quad
 P=T^{1/\log\log T},\quad Z=Z_T,\quad
 W=\prod_{\ell\le w,\ \ell\nmid Z}\ell,\quad U=4W ,
$$

where all products indexed by $\ell$ run over primes. In BFM Lemma 4.1
and (4.8), $Z$ is 1 or the largest prime factor of the conductor of a
primitive real character having a real zero
$\beta>1-c_{\rm BFM}/\log P$. We need

$$
 25j\le w,\qquad Z=1\quad\hbox{or}\quad Z>25j. \tag{2}
$$

The first inequality is always required. To arrange the second, use

$$
 D_j=8\prod_{3\le\ell\le25j}\ell,\qquad \log D_j\sim25j.
$$

Apply BFM Lemma 4.1 separately with $T_j=\exp(26j)$,
$P_j=T_j^{1/\log\log T_j}$. Every primitive conductor dividing $D_j$
is at most $T_j$ with largest prime factor at most $25j<P_j$ for large
$j$. Thus among these conductors there is at most one real zero in
$(1-u_j,1)$, with $u_j=c_{\rm BFM}/\log P_j$.
Infinitely many $j$ have no real zero in $(1-u_j/2,1)$. Otherwise
a zero in each late half-width would still belong to the next family
since $D_j\mid D_{j+1}$, and would lie in its full width since
$u_{j+1}/u_j\to1$. Uniqueness forces the same zero at every late
index, which is impossible as $u_j\to0$.

Take these $j$ and $X=\exp(Aj)$ with $A=27/\epsilon$. Then
$25j\le w$ and $(c_{\rm BFM}/\log P)/u_j\to26/(4\epsilon A)<1/2$.
A real primitive conductor with largest prime factor at most $25j$
divides $D_j$, since it is a fundamental discriminant in absolute value.
Its real zero in the BFM range would persist modulo $D_j$, a
contradiction. This proves (2) without using a new bound on exceptional
zeros.

## 2. Prescribing the quadratic signs at fixed shifts

Use $k$ a multiple of $M$. Take a fixed $L_0>k$, sufficiently large
in terms of $k$, and set

$$
 V=24\prod_{5\le\ell\le L_0}\ell,\qquad h_i=iV\ (1\le i\le k),
 \qquad D=h_k.
$$

Divide the shifts in their natural order into $M$ equal consecutive
blocks. For block $a$ choose a prime $r_a\equiv23\bmod24$ with

$$
 r_a\sim\frac{25\log X}{6c_a},\qquad v_a=r_a/25 .
$$

The fixed-modulus prime number theorem suffices, for instance by taking
the next such prime after the given real number. Thus $r_a\to\infty$
and $v_a<j$ eventually. Repeated entries may use the same prime.

For every shift $h_i$ in block $a$ and every $n\equiv b\bmod U$ we
require $p=n+h_i$ to satisfy

* $p\equiv1\bmod24$,
* $(-6p/\ell)=+1$ at $5,11,31,59,79$ and $(-6p/7)=-1$,
* $(-6p/\ell)=-1$ for $\ell\in A_j$ except at $r_a$, where it is $+1$.

Here the symbols are Legendre symbols and $A_j$ consists of primes
congruent to $13,17,19,23$ modulo 24 up to $3j,j,5j,25j$ respectively.
We also require every $b+h_i$ to be coprime to $U$. For the primes
at most $L_0$ all shifts agree and the required signs coincide once
$X$ is large. The congruence modulo 24 is available since $U=4W$.
At a larger prime the shifts are distinct modulo $\ell$. For any
prescription of $k$ Legendre symbols $\sigma_i\in\{-1,1\}$, the number
of $b\bmod\ell$ realizing them at $b+h_i$ is

$$
 \frac{\ell}{2^k}+O(k\sqrt{\ell}+k).
$$

Expand $2^{-k}\prod_i(1+\sigma_i((b+h_i)/\ell))$, remove the at most
$k$ roots and apply the multiplicative Weil bound to each nonempty
product of distinct linear factors (Lidl–Niederreiter, *Finite Fields*,
Theorem 5.41). The factor $(-6/\ell)$ just changes the prescribed signs.
Taking $L_0$ large gives at least $\ell/2^{k+1}$ choices, uniformly.

For each integer $t\in[h_1,h_k]$ outside the shifts, choose a distinct
fixed prime $\ell_t>h_k$, $\ell_t\equiv1\bmod24$. These primes never
occur among the prescribed sign tests and eventually divide $W$ by (2).
Set $b\equiv-t\bmod\ell_t$. Then every such $n+t$ is composite for
$n>X/\log^2 X$, and the shifts remain units there. At all unused
primes only avoid the at most $k$ forbidden residues.
The Chinese remainder theorem gives at least

$$
 c_k U\,2^{-(k+1)\pi(w)}=U X^{-o(1)} \tag{3}
$$

admissible $b\bmod U$ for a constant $c_k>0$ depending on the fixed
construction. The finitely many primes $\ell_t$ and the small primes
affect only this constant.

For a prime $p=n+h_i$ in block $a$ with $X/\log^2 X<p\le X$ the
inclusive test $E_p(v_a)$ fails at $r_a$, whereas
$E_p(v_a-1+\eta)$ holds for $0<\eta<1$ by the first branch.
Apply the moving comparison with integer cutoff $j$, lower size bound
$X/\log^2 X$ and its prescribed
$\eta=6j^2(36j)^2\log^2 X/(32X)=o(1)$. Since $v_a/j$ has a limit
strictly below one, both applications are valid. With $t_v=(1+1/v)/6$
we obtain

$$
 t_{v_a}\le Z_p<t_{v_a-1}.
$$

This gives the error in (1), independently of which shifts are prime.

## 3. A fixed-width version of the partition sieve

We use BFM's sieve integrals and weighted sums. We spell out the
modifications since their stated theorem uses a squarefree pre-sieve
modulus, and a single successful translate would not suffice for our
count. We also give a deliberately coarse two-prime upper bound to
avoid needing any prime-pair asymptotic.

### Choice of parameters

Use [BFM (4.22) and Lemmas 4.4–4.6](https://arxiv.org/pdf/1404.5094v2#page=11)
with support parameter $\delta=1/10$. Write $I,J,L$ for their integrals
$I_k(F),J_k(F),L_k(F)$ of a symmetric nonzero test. Thus $I=\int F^2$,
and $J,L$ are the integrals of the square after integrating out one,
respectively two, coordinates. The integrals are over positive orthants.
There is a sufficiently large fixed multiple $k$ of $M$ and a test with

$$
 kJ/I>2m,\qquad k^2L/I<9m^2. \tag{4}
$$

Here is a direct choice to justify the constants and support in (4).
Take $k$ even, $H=100m/\delta$, $g(t)=(1+t)^{-1}\mathbf1_{[0,e^H-1]}(t)$,
$I_0=\int g^2$ and $a=(5m/2)I_0/(kH^2)$. Start with
$\prod_i g(t_i/a)$. The uncut values of $kJ/I$ and $k^2L/I$ are
$5m/2$ and $(5m/2)^2$. Cut off at $\sum t_i\le\delta/2$.
Under the normalized squared product the expected sum is at most
$kaH/I_0=\delta/40$. For large $k$, $ae^H<\delta/4$.
Markov's inequality therefore preserves at least nine tenths of
both $I$ and $J$ (for $J$, apply it to the other $k-1$ coordinates
with threshold $\delta/4$). The integral $L$ can only decrease.
Both inequalities in (4) are strict. Approximate in $L^2$ on the
bounded simplex by finite sums of nonnegative smooth tensors supported
inside $\sum t_i<\delta$ and symmetrize. The partial integrals defining
$J,L$ are continuous there by Cauchy–Schwarz. Taking the integral of each
factor from its argument to infinity realizes the required mixed
derivative in (4.22), since $k$ is even. This choice avoids dependence
on a scaling convention for the test in BFM Lemma 4.6.

Take the exponent $A_0=100k^2$ in BFM Theorem 4.2 and the level
$\theta=1/3$. Choose $\epsilon<1/100$ small enough that the theorem
applies with its parameter $2\epsilon$. This completes the choices
needed for Section 1. In particular $W<X^{2\epsilon}$,
$P^+(W)\le\epsilon\log X<X^{2\epsilon/\log\log X}$ and
$U X^{2\delta}<X^\theta$ for large $X$.

### The three estimates

For each of the residues $b$ from Section 2 use the probability measure
proportional to

$$
 \omega(n)=\left(\sum_{d_i\mid n+h_i\ (1\le i\le k)}
                 \lambda_{d_1,\ldots,d_k}\right)^2
$$

on $X/\log^2 X<n\le X-h_k$, $n\equiv b\bmod U$. The coefficients
are (4.22) with $N=X$ and the above $Z$. In particular they are
bounded, supported on $\prod_i d_i\le X^\delta$ and vanish if any
$d_i$ shares a prime with $Z$. Write $B=\varphi(W)\log X/W$ and
$P_i=\mathbf1_{n+h_i\ {\rm prime}}$. We claim, uniformly in $b$,

$$
 \sum_n\omega(n)=(1+o(1))\frac{X}{U} B^{-k}I,\qquad
 \mathbb E P_i\ge J/I-o(1),\qquad
 \mathbb E P_iP_j\le100L/I+o(1)\quad(i\ne j). \tag{5}
$$

For the first estimate expand the square as in BFM Lemma 4.5(i).
All prime divisors of the fixed nonzero differences $h_i-h_j$ belong
to $W$ for large $X$. Thus in a contributing term the least common
multiples $[d_i,d'_i]$ are pairwise coprime and coprime to $WZ$.
If $r=\prod_i[d_i,d'_i]$, the inner count is the interval length
divided by $Ur$, up to $O(1)$. The number of pairs of divisor tuples
is at most $X^{2\delta+o(1)}$ by the divisor bound. BFM Lemma 4.4
gives the stated main term. Neither the coprimality restrictions
nor $B$ change on replacing $W$ by $U$ since $\varphi(U)/U=\varphi(W)/W$.
The same computation for a shorter interval of length $Y$ has main
term $(1+o(1))Y B^{-k} I/U$ with additive error
$O(X^{2\delta+o(1)})$.

For the second estimate count with $\Lambda(n+h_i)/\log X$ first
on $0<n\le X-h_i$. Prime powers of exponent at least two contribute
$O(X^{1/2+o(1)})$ since $\max_n\omega(n)\le X^{o(1)}$ by the divisor
bound. The same bound applies if $d_i=1$ is imposed in the weights.
We may therefore impose $d_i=1$, which is automatic at primes above
$X^\delta$ and costs $O(X^{\delta+o(1)})$ for the small primes.
The lower portion $n\le X/\log^2 X$ is negligible by the first
estimate with a shorter interval, applied to the original weights
and using $\Lambda(n+h_i)\le\log X$. The difference in upper endpoints
costs $X^{o(1)}$.

In the expanded sum, with $d_i=d'_i=1$, the progression for $n+h_i$
has modulus $Ur$ and is reduced, by the difference and unit conditions.
The main terms are $\psi(X)/(\varphi(U)\varphi(r))$ before division
by $\log X$. The fixed shift at the lower endpoint costs at most
$O_k(1)$ per divisor pair. Lemma 4.4 with totient denominators and
the prime number theorem now give
$(1+o(1))X B^{1-k}J/(\varphi(U)\log X)=(1+o(1))(X/U)B^{-k}J$ as in BFM Lemma 4.5(ii).

Here is the error check for the power of two. Write
$E(X;q)=\max_{(a,q)=1}|\psi(X;q,a)-\psi(X)/\varphi(q)|$.
By [BFM Theorem 4.2](https://arxiv.org/pdf/1404.5094v2#page=8) with
**squarefree** $q_0=W$, the sum of $E(X;Ur)$ over
$r\le X^{2\delta}$ coprime to $WZ$ is
$\ll X/(\varphi(W)(\log X)^{A_0})$.
Indeed every $Ur$ is a multiple of $W$ coprime to $Z$, and the theorem
places no squarefreeness condition on these multiples. The loss from
$\varphi(U)/\varphi(W)=4$ is constant.

One detail of the proof of that theorem merits care. The decomposition
of a primitive conductor $q'=ab$ just before BFM (4.13) cannot in general
require both $a\mid W$ and $(b,W)=1$ if a prime of $W$ occurs to higher
power in $q'$. For our restricted sum use $q'\mid Ur$, $(r,U)=1$ and set
$a=(q',U)$, $b=q'/a$. Then $a\mid U$, $b\mid r$, $(b,UZ)=1$, and
$\varphi([U,q'])=\varphi(U)\varphi(b)$. Thus the sum of the reciprocal
totients of the corresponding moduli is
$\ll\log X/(\varphi(U)\varphi(b))$. This gives exactly the majorant
in (4.13) with $U$ in the role of $q_0$. The decomposition is unique,
so the zero count in (4.14) still bounds the restricted family with no
multiplicity loss. The size bound $U<X^{2\epsilon}$, the bound on
$P^+(U)=P^+(W)$ and coprimality to $Z$ give the same remaining estimates,
including the use of Lemma 4.1 for the small complementary conductors.
This argument also covers the fixed-factor enlargement in Section 5.

Each squarefree $r$ has
multiplicity at most $(3k)^{\omega_0(r)}$, where $\omega_0(r)$ counts
its prime factors. Use Cauchy–Schwarz with the preceding estimate and
the trivial bound $E(X;Ur)\ll X\log X/(Ur)$. The latter sum with
squared multiplicities is

$$
 \ll_k (X/U)(\log X)^{1+9k^2}
$$

by the Euler product. The resulting error is $o((X/U)B^{-k})$ even
before division by $\log X$. At primes the normalized weight is at most
one, giving the claimed lower bound.

For the last estimate write the coefficient test in (4.22) as a finite
sum of tensor products $\prod_l G_l(t_l)$, where the mixed derivative
is $F$ and $t_l=\log d_l/\log X$. Choose a smooth function $g$ on
$[0,\infty)$ supported in $[0,1/8]$ with $g(0)=1$ and
$\int(g')^2<10$ by smoothing a linear ramp (the limiting integral
is 8). In each tensor replace $G_l(t_l)$ by $G_l(0)g(t_l)$ at
$l=i,j$. If both shifts are prime on our interval the new squared
weight agrees with the old one, since then $d_i=d_j=1$. Elsewhere
the new squared weight is nonnegative. Its support parameter is
at most $\delta+1/4$, so the first computation applies with a divisor
error $O(X^{2\delta+1/2+o(1)})=o((X/U)B^{-k})$. No symmetry is
needed for this integer sum. The two replaced derivatives give the
test

$$
 g'(t_i)g'(t_j)\int\!\!\int F\,dt_i\,dt_j
$$

by integration of the two old derivatives. Its squared integral is
$(\int(g')^2)^2 L<100L$ if $L>0$, with both sides zero if $L=0$.
This proves (5).

### Consecutiveness and the number of starts

Let $T'$ count prime shifts and $B_a$ count them in block $a$. Put
$V'=\sum_a\binom{B_a}{2}$. From (4) and (5),

$$
 \mathbb ET'\ge2m,\qquad
 \mathbb EV'\le \frac{k^2}{2M}(100L/I+o(1))
 <\frac14
$$

for large $X$. If no run of $m$ singleton blocks occurs after ignoring
empty blocks, the blocks of multiplicity at least two account for at
most $2V'$ primes and separate at most $V'+1$ runs of length at most
$m-1$. Thus $T'\le(m-1)+(m+1)V'$. The expectation of the difference
between the two sides is positive and bounded away from zero. Since
the difference is at most $k$, a fixed positive fraction of the weight
has such a run.

For each $b$ this gives at least $(X/U)X^{-o(1)}$ distinct translates
by the total weight and the divisor bound on its maximum. The residue
classes are disjoint, and (3) gives $X^{1-o(1)}$ translates in all.
All intervening noncandidate positions were made composite. Therefore
the run gives consecutive primes in the full sequence of primes.
The same starting prime can come from at most $k$ translates. This
proves (1).

## 4. What is uniform in the scale?

The subsequence in (1) avoids exceptional conductors using only the
classical inputs cited above. There are two useful variants.

* Assume the absolute gap $(1-\beta)\log d\ge c_*>0$ for real zeros
  of primitive real nonprincipal Dirichlet characters of conductor
  $d\ge3$. See [OpenAI, Theorem 1](https://github.com/openai/math/blob/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/build/paper.tex#L62-L68),
  [Banks, Theorem 1.1](https://arxiv.org/pdf/2610.15483#page=2)
  and [Kerr, Theorem 1](https://arxiv.org/pdf/2610.21099#page=1)
  for the recent preprints stating this result. Then there is a fixed
  $A'>1$ such that for **every** large $X$ one can take
  $j=\lfloor\log X/(A'\log\log X)\rfloor$ in (2).
  Indeed $Z\le25j$, $Z\ne1$ would give $\log d\le(25+o(1))j$
  and $1-\beta<c_{\rm BFM}/\log P$, contradicting the gap for large
  enough $A'$. For any fixed list $c_a>A'/6$, take
  $r_a\sim25\log X/(6c_a\log\log X)$. The same conclusion holds with
  the scale $\log p_r$ in (1) replaced by $\log p_r/\log\log p_r$.
* If one assumes a fixed-width zero-free interval below 1 for **all**
  real primitive Dirichlet functions, the exception in (2) disappears
  eventually. Then the original (1) holds at every sufficiently large
  scale by taking $j=\lfloor\log X/A\rfloor$. A constant positive
  lower bound on $(1-\beta)\log d$ alone does not justify this second
  deduction.

## 5. Fixed cluster values, in any candidate order

**Corollary.** Let $s_1,\ldots,s_M$ be any fixed list of cluster
values of $Z_p$, with repeats allowed. For every large $X$ there are
$X^{1-o(1)}$ starts of strings as in the statement, now with
$D$ allowed to depend on this list and

$$
 Z_{p_r}=s_{i_r}+o(1)\qquad(1\le i_1<\cdots<i_m\le M).
$$

Here only the classical inputs are needed. In particular, given any
infinite subset of cluster values and fixed $m$, an infinite subset
exists from which *every* $m$ distinct entries can be realized in both
monotone orders along subsequences. The same two-color-coordinate
Ramsey argument as for (1) applies. No uniform width is claimed across
the different finite lists.

For each $s_a>1/6$, choose a fixed reduced residue class with limiting
value $s_a$ using [the spectrum proof](proof.md).
Explicitly, take a fixed threshold strictly between $1/6$ and $s_a$.
The finite maximum in that proof equals $s_a$ in some unit class, the
contributions of the omitted axes are eventually below the threshold,
and the fixed-axis corrections are $O(1/p)$. Thus in the chosen class
$Z_p=s_a+O(1/p)$.

Take a fixed common multiple $d$ of those moduli, 24 and all primes
up to $L_0$ (enlarge $L_0$ to exceed 79). Lift each chosen class to a
unit modulo $d$. For an entry $s_a=1/6$ use instead a unit modulo $d$
meeting the first-branch prescriptions at every prime dividing $d$:
residue 1 modulo 24, the five positive signs, negative sign at 7 and
negative signs at all the outside primes in classes $13,17,19,23$
modulo 24 dividing $d$. These are compatible by CRT.

Use fixed increasing shifts $h_i=id+a_i$ where $1\le a_i<d$ is
the chosen lift for the block containing $i$, and put $U=[d,W]$,
the least common multiple. Set $b=0\bmod d$. By BFM (4.7), either
$Z=1$ or $Z\gg\log\log X$. Thus every fixed prime eventually lies in
$W$, and $U/W=d/\operatorname{rad}(d)$ eventually. The argument of
Section 3 only uses $\varphi(U)/U=\varphi(W)/W$ and $U/W$ fixed,
so it works without change. The same applies to the fixed prime
divisors of differences of shifts.

To handle endpoint entries take $j=\lfloor\sqrt{\log\log X}\rfloor$,
so (2) holds for every large $X$. At each $\ell\in A_j$ outside $d$
impose the same negative sign on *all* shifts. This does not affect the
fixed interior classes. If shifts coincide modulo $\ell$, collapse
them to their distinct residues before using the Weil estimate. There
are at most $k$ distinct residues, with identical requirements on
collisions. Every other prime is handled as in Section 2, choosing
the primes $\ell_t$ larger than both $d$ and $h_k$. Thus (3) holds
with a list-dependent constant. At an endpoint entry the first branch
gives $Z_p<t_j$ and the [common plane lower bound](../limits/README.md)
gives $Z_p\ge1/6$ eventually. This proves the corollary.

The block theorem is an application of the partition sieve coupled
with the local structure of the lower tail. No priority claim about
the sieve is intended. A direct check of the $4W$ modification, the
normalization of the three sieve integrals and the use of a single
endpoint in the distribution estimate would be valuable.
