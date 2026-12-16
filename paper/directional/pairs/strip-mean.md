# A Type I estimate for the thin quadratic strip

In the [local test](delay-smoothing.md#1-a-weighted-local-test) the
condition on a prime $p$ has the form $4p+v^2\equiv0\bmod d$.
This note handles $p$ replaced by a product $mn$ with arbitrary
coefficients on $m$ and a smooth cutoff on $mn$. The estimate
holds for **each** odd $d\asymp\sqrt P$, with no primality,
squarefreeness or factorization hypothesis on $d$.

## 1. Statement

Fix $1/6\le\theta<1/5$ and put

$$
 h=P^{-\theta},\quad T=h^{-1},\quad H=h\sqrt P,\quad Y=hP.
$$

Take $X\asymp P$, $v_0\in\mathbb R$ and fixed smooth compactly
supported functions $W,V$ on $\mathbb R$. Write
$V_0(v)=V((v-v_0)/H)$, $e(x)=\exp(2\pi i x)$.
For $1\le M\le P$, $m\sim M$ means $M\le m<2M$. Let
$|\alpha_m|\le P^{o(1)}$. Define

$$
 \mathcal S=
 \sum_{\substack{m\sim M\\(m,d)=1}}\alpha_m
 \sum_{\substack{n,v\in\mathbb Z\\(n,d)=1\\
                     4mn+v^2\equiv0\bmod d}}
   W\left(\frac{mn-X}{Y}\right)V_0(v).
$$

Then

$$
 \mathcal S=
 \frac{Y}{d}\int_{\mathbb R}W
 \sum_{\substack{m\sim M\\(m,d)=1}}\frac{\alpha_m}m
 \sum_{\substack{v\in\mathbb Z\\(v,d)=1}}V_0(v)
 + O\left(P^{o(1)}\frac{YH}{d}\,\mathcal E\right), \tag{1}
$$

where

$$
 \mathcal E=
 P^{-1/4}\left(T+\frac{MT}{\sqrt P}\right)
 \left(1+\frac{MT^3}{P}\right)^{1/2}. \tag{2}
$$

The same estimate holds on dropping $(n,d)=1$ on the left and
$(v,d)=1$ in the main term. Compact families of test functions
with uniform support and derivative bounds are allowed.
The factor $P^{o(1)}$ means that every fixed positive power can
be used, with the corresponding dependence of the implicit constant.

Thus there is a power saving on the scale $YH/d$ when

$$
 M\le P^\alpha,\qquad
 \alpha<\frac56-\frac{5\theta}3 . \tag{3}
$$

Indeed substitution in (2) at $\alpha=1/2$ gives the exponent
$5\theta/2-1/2<0$, and above $1/2$ the exponent is
$3\alpha/2+5\theta/2-5/4$. At $\theta=1/6$ the endpoint of
(3) is $5/9$. Even $\theta=17/100$ allows every $\alpha<11/20$.
The same conclusion holds with one factor $\log n$ by writing it
as $\log(X/m)+\log(1+(mn-X)/X)$.

## 2. Completing the two smooth variables

Since $(m,d)=1$, the congruence equates $(n,d)=1$ with $(v,d)=1$.
Apply Möbius inversion over squarefree $c\mid d$ with $c\mid v$.
For the unrestricted version take only $c=1$. Put

$$
 a=(c,d/c),\qquad b=c/a,\qquad D=d/(ca).
$$

Writing $v=c v'$ forces $a\mid n/c$ after first observing that
$c\mid n$. With $n=ca n'$ the new congruence is

$$
 4mn'+b{v'}^2\equiv0\bmod D,\qquad (b,D)=1.
$$

The coprimality follows prime by prime since $c$ is squarefree.
Poisson summation on the single allowed class of $n'$, followed
by replacing the frequency by its negative, gives the factor
$Y/(md)$ times

$$
 \sum_{k\in\mathbb Z}\widehat W(-kY/(md))\,
 e(kX/(md))\, e_D(kb\overline{4m}{v'}^2),
$$

where the hat uses the negative sign and $e_D(x)=e(x/D)$.
The zero mode summed over $v'$ and $c$ gives exactly the main
term of (1). Put

$$
 K=dM/Y,\qquad J=d/H\asymp T.
$$

In each nonzero mode write $g=(k,D)$, $f=D/g$, $k=g l$,
so $(l,f)=1$. Completing $v'$ modulo $f$ gives

$$
 \begin{aligned}
 &\sum_{v'} V_0(c v') e_f(lb\overline{4m}{v'}^2) \\
 &\qquad=
 \frac H{c\sqrt f}\,\epsilon_f
 \left(\frac{lb}{f}\right)\left(\frac m f\right)
 \sum_{s\in\mathbb Z}\widehat V(s/J_g)
 e\left(-\frac{s v_0}{cf}\right)e_f(-m\overline{lb}s^2),
 \qquad J_g=\frac{cf}{H}=\frac J{ag}.
 \end{aligned} \tag{4}
$$

Here the symbols are Jacobi symbols and $|\epsilon_f|=1$.
The identity follows by completing the square in the complete
quadratic Gauss sum. For odd prime powers the unit multiplier
contributes its Legendre symbol raised to the exponent, by reducing
the exponent by two at a time. CRT gives the displayed Jacobi
factor for general odd $f$. For $f=1$ the complete sum and symbols
are one.

By rapid decay it suffices to take $0<|l|\le P^\epsilon K/g$ and
$|s|\le P^\epsilon J_g$ for arbitrarily small fixed $\epsilon>0$,
with a negligible error of any prescribed power. This includes
$s=0$ even if $J_g<1$. Separate signs of $l$ and use dyadic
blocks $L\le |l|<2L$.

## 3. Rational frequencies and their multiplicities

By reciprocity the phase involving $m$ in a block is

$$
 m\xi_{l,s}-\frac{m s^2}{b l f}+\frac{g l X}{md},
 \qquad
 \xi_{l,s}=\frac{\bar f s^2}{b l}\pmod1, \tag{5}
$$

with the inverse taken modulo $b|l|$. This holds also for modulus
one, taking its sole residue. Distinct frequencies have circular
separation at least $1/(4bL^2)$ by multiplying the fractions by $b$.
If $A(\xi)$ is their multiplicity, then

$$
 \sum_\xi A(\xi)^2\ll P^{O(\epsilon)+o(1)}(L+J_g)^2. \tag{6}
$$

Indeed multiplication by $b$ can only increase this sum of squares.
For a fixed resulting reduced fraction of denominator $u$,
write $|l|=uw$ with $w=(s^2,|l|)$. Set
$w^\sharp=\prod_{\ell^e\parallel w}\ell^{\lceil e/2\rceil}$,
so $s=w^\sharp t$. If the reduced numerator is $v$, then

$$
 \frac{(w^\sharp)^2}w t^2
 \equiv \operatorname{sgn}(l)\,fv\bmod u.
$$

The right side is a unit. Hence either there is no solution or
$t^2$ is prescribed as a unit modulo $u$, giving at most
$4\cdot2^{\omega(u)}$ classes by the elementary bound for square
roots modulo prime powers. This includes $u=1$ and allows $s=0$.
The multiplicity is therefore at most

$$
 P^{O(\epsilon)+o(1)}
 \sum_{w\le2L/u}\left(1+\frac{J_g}{u w^\sharp}\right)
 \ll P^{O(\epsilon)+o(1)}\frac{L+J_g}{u}.
$$

Here $\sum_{w\le x}1/w^\sharp\ll\log^2(2x)$ by writing
$w=w_1 w_2^2$ with $w_1$ squarefree. Squaring and summing over
at most $u$ fractions for each $u\le2L$ proves (6).

## 4. The mean over the coefficient variable

For fixed $c,g,L$ absorb $(m/f)$ and $M/m$ into $\alpha_m$.
After Cauchy–Schwarz in $m$, majorize the square of the sum over
$(l,s)$ by summing over all positive integers $m$ against a smooth
nonnegative majorant of $[M,2M]$ supported on $[M/2,3M]$.
This extension uses (5), which is defined for all such $m$.
The factors independent of $m$ are bounded, and the $j$-th
derivative in $m$ of $\widehat W(-glY/(md))$ is $O_j(M^{-j})$.

For a pair of frequencies the resulting $m$ sum is $O(M)$ and
is negligible to every power of $P$ unless

$$
 \|\xi-\xi'\|\le
 P^{4\epsilon}\left(\frac T M+\frac{J_g^2}{bLf}\right).
$$

Indeed apply Poisson summation in $m$ and integrate by parts after
rescaling by $M$. The first derivative of the non-linear and
residual linear terms in (5) on that scale is at most a constant
times $P^{2\epsilon}(T+MJ_g^2/(bLf))$, and every higher derivative
obeys the same bound. The more distant integral translates are
summable by further integrations by parts.

The spacing bound gives at most

$$
 \ll P^{4\epsilon}
 \left(1+bL^2T/M+LJ_g^2/f\right)
 \ll P^{6\epsilon} b\left(1+MT^3/P\right)
$$

neighbors of each **distinct** frequency. This uses
$L\le P^\epsilon K/g$, $J_g=J/(ag)$ and $f=d/(cag)$.
Using $2A(\xi)A(\xi')\le A(\xi)^2+A(\xi')^2$ and (6), the
square mean summed over $m$ is at most

$$
 M P^{O(\epsilon)+o(1)} b(1+MT^3/P)(L+J_g)^2.
$$

After Cauchy–Schwarz the contribution to the error, divided by
$YH/d$, is consequently at most

$$
 P^{O(\epsilon)+o(1)}
 \frac{\sqrt b}{c\sqrt f}(L+J_g)\sqrt{1+MT^3/P}
 \ll P^{O(\epsilon)+o(1)}
 \frac{K+J}{\sqrt d}\sqrt{1+MT^3/P},
$$

since $\sqrt b/(c\sqrt f)=\sqrt{g/d}$. The number of divisor choices
and blocks is $P^{o(1)}$. Letting $\epsilon$ be arbitrarily small
proves (1)–(2).

The estimate uses one smooth factor. It does not supply the
bilinear estimate with independent coefficients on both $m$ and
$n$ needed to count primes in these strips.

## 5. Arbitrary intervals and divisor weights

Here take

$$
 1/6<t=\theta<0.1668,\quad \gamma=0.545,
 \quad x=2P,\quad R=P^{1/8}.
$$

Fix a sufficiently small $\kappa>0$, as in
[the supply of moduli](strip-primes.md#1-positive-weights-on-witnesses).
The exponent $t$ of the strip width is denoted by $\theta$ in
Sections 1–4. The Type II parameters in the notation of Ford and
Maynard below are $\theta_{\rm II}=0.04225$, $\nu=0.12415$,
and $\beta=\theta_{\rm II}+\nu=0.1664$.

For one label $(r,d)$ take nonnegative $W,V$ as above, with
$X=X_r\in[1.2P,1.8P]$, and assume that every prime factor of $d$
exceeds $P^\kappa$. Put

$$
 W_r(u)=W((u-X_r)/Y),\quad
 A_d(u)=\sum_{4u+v^2\equiv0\bmod d} V_0(v),\quad
 \mu_d=\frac1d\sum_v V_0(v)\ll H/d.
$$

Here $V_0$ may depend on the label, with uniform rescaled derivative
and support bounds. No unit restriction is imposed on $u$ or $v$.
For each fixed $B>0$ we have, with some $\delta>0$,

$$
 \sum_{m\le x^\gamma}\tau(m)^B
 \max_{I\ {\rm interval}}
 \left|\sum_{n\in I}W_r(mn)(A_d(mn)-\mu_d)\right|
 \ll \frac{YH}{d}\,P^{-\delta}. \tag{7}
$$

First restrict to $(m,d)=1$. For a fixed smooth cutoff and each
dyadic block the unrestricted form of (1) controls the difference
with coefficients of size $P^{o(1)}$. Indeed the main term agrees
with that of $\mu_d$ by ordinary Poisson summation in $n$,
since $Y/M\gg P^{1-\theta-\gamma}$. By (2) there is a fixed
power saving throughout this range.

To handle the maximum, allow the interval to depend on $m$, and
choose coefficients of modulus $\tau(m)^B$ removing the sign of
each inner sum. In the variable $z=(mn-X_r)/Y$ use a nonnegative
smooth partition of unity of bounded overlap from translates of
one bump on a mesh of width $P^{-\epsilon/2}$. There are
$O(P^{\epsilon/2})$ relevant cells. For each cell fully contained
in the chosen interval, absorb the selection of $m$ into its
coefficient. The proof of (1) still works for $W$ multiplied by
one cell, with a loss $P^{O(\epsilon)+o(1)}$. In detail, derivatives
of order $j$ of that cutoff cost $O_j(P^{j\epsilon/2})$, so the
truncation $|l|\le P^\epsilon K/g$ still has a negligible tail.
For the retained modes the $j$-th $m$ derivative of the transformed
weight costs $O_j(P^{j\epsilon}M^{-j})$, which is allowed by the
$P^{4\epsilon}$ margin in Section 4. The same truncation argument
applies to the comparison term.

For a cell meeting an endpoint, bound the absolute contribution by
the full smooth sum with $A_d+\mu_d$ in place of $A_d-\mu_d$ and
the absolute coefficient supported on the corresponding $m$.
Its error has the same bound. In the main term, each $m$ has only
$O(1)$ endpoint cells, each with integral $O(P^{-\epsilon/2})$.
This gives $O(P^{-\epsilon/2+o(1)}YH/d)$ in total. Choosing
$\epsilon>0$ sufficiently small absorbs every cell loss, including
the sum over the cells and the dyadic blocks. The argument also
allows half-open and singleton intervals.

For $(m,d)>1$ write $u=mn$. The total weight of the factorizations
of $u$ is at most $\tau(u)^{B+1}=P^{o(1)}$. Some prime $\ell\mid d$
divides $u$, hence also $v$ in the congruence. Before the
$P^{o(1)}$ factor, the total cost is at most

$$
 \ll\sum_{\ell\mid d}
 \left((1+H/\ell)(1+Y/d)+\mu_d(1+Y/\ell)\right)
 \ll \frac{YH}{d}P^{-\kappa+o(1)} .
$$

For each $v$ the allowed $u$ form one class modulo $d$, and
$d\asymp\sqrt P<Y$. This proves (7) also for the excluded factors.

For clarity, take prime centers $X_r=(r/\lambda)^8$ in the stated
range as in the [amplification proof](delay-amplified.md), with
sets $\mathcal D_r$ of the above moduli. Put $D=h^2\sqrt P$ and
assume $|\mathcal D_r|\le DP^{o(1)}$ and
$\mathcal N=\sum_r|\mathcal D_r|=RDP^{o(1)}$.
Write

$$
 (a_u,b_u)=\mathcal C\sum_r\sum_{d\in\mathcal D_r}
 W_r(u)(A_d(u),\mu_d),\qquad
 \mathcal C=\frac{P}{\mathcal N Y h},\qquad w_u=a_u-b_u ,
$$

where the double sum runs over eligible $r$ and then $d\in\mathcal D_r$.
The normalization is immaterial up to bounded factors. Summing
(7) proves the Type I estimate [(I) of Ford–Maynard](https://arxiv.org/pdf/2407.14368#page=2)
with arbitrary fixed divisor and logarithmic powers.

For every fixed $A\ge1$,

$$
 \sum_u |w_u|\tau(u)^A\ll_A P(\log P)^{O_A(1)}. \tag{8}
$$

Here is an elementary divisor truncation. For $u\le x$ remove a
prime factor above $\sqrt x$ if present. Greedily put the other
prime factors into consecutive groups of product at most $\sqrt x$,
starting a new group when necessary. There are at most three
groups since the products of any two consecutive groups multiply
to more than $\sqrt x$. By submultiplicativity,

$$
 \tau(u)^A\le 2^A\sum_{\substack{m\mid u\\m\le\sqrt x}}
                  \tau(m)^{3A}.
$$

Use $|w_u|\le a_u+b_u$ and (7) to replace $a_u$ by $b_u$ in
this positive majorant. This is permitted since $\gamma>1/2$.
Each label contributes at most
$O((Y/m+1)\mu_d)$ before normalization at divisor $m$, and
$Y\gg\sqrt x$. The sum $\sum_{m\le\sqrt x}\tau(m)^{3A}/m$ is
polylogarithmic by its Euler product upper bound. This proves (8).
Also the centers are separated by $\gg P^{7/8}\gg Y$, so

$$
 w_u\ge-b_u\ge-P^{t-1/8+o(1)}\ge-x^{0.042}
 \quad(P\ \text{sufficiently large}). \tag{9}
$$

## 6. The pointwise hypothesis in the polytope argument

The bound (9) is weaker than the pointwise part of
[(w) in Ford–Maynard](https://arxiv.org/pdf/2407.14368#page=3).
Here we give the modification for the use of their Lemmas 7.10–7.11
in removing [(7.20) from (7.21)](https://arxiv.org/pdf/2407.14368#page=58).
We keep the first part of (w), which follows from (8).
In this step one can use

$$
 w_n\ge-x^\rho,\qquad \rho<\min(\sigma,1/2),
$$

where $\sigma$ is the smoothness exponent in (7.20), provided the
inequalities have the form specified there. In particular one may
take $\rho=0.042$ when $\sigma>0.042$. Any other requirements on
$\sigma$ in the sieve still apply.

In [Lemma 7.10](https://arxiv.org/pdf/2407.14368#page=41) only
the term $S_4$ uses the size of the negative part. For each
monomial inequality, consider the tuples actually supported by
the coefficients. Suppose that on those tuples some group of
variables with equal nonzero exponent has product at least
$(x/2)^\zeta$, with $\zeta>\rho$. A bounded list of possible
groups suffices, with the qualifying group allowed to depend on
the tuple. Retain the support when majorizing $S_4$. For each
possible group, fixing all other variables determines its product
uniquely on the boundary strip of relative width $O(x^{-2})$.
Indeed its logarithm lies in an interval of length $O(x^{-2})$
since the exponent has absolute value at least one after rescaling.
All products are at most $x$. The complementary product is
$O(x^{1-\zeta})$, so the divisor bound for a fixed number of
variables gives

$$
 S_4\ll x^{1+\rho-\zeta+o(1)}.
$$

Only this positive error is split over the possible groups.
The Mellin sums $S_1,S_3$ retain their original supports and
separate twists. Iterating as in Lemma 7.11 therefore still costs
only a fixed power of $\log x$ and a power-saving error.

For the actual inequalities in (7.20) the following choices
work on the support of $I(u,v,\mathbf m)$, which persists in
both Mellin sums and under absolute values.

* A restriction $u_j\le n^\sigma$ or $v_j\le n^\sigma$ has two
  complementary groups, with exponents $1-\sigma,-\sigma$.
  The condition $u\prod_{h\in J}m_h\le n^\gamma$ likewise has
  exponents $1-\gamma,-\gamma$. One product is at least
  $\sqrt{x/2}$.
* For a [polytope inequality (7.22)](https://arxiv.org/pdf/2407.14368#page=59)
  with some $e_h\ne e_0$, all factors of $m_h$ have the same
  nonzero exponent $e_h-e_0$. The retained support explicitly
  gives $m_h>(x/2)^\sigma$ on
  [page 57](https://arxiv.org/pdf/2407.14368#page=57).
  If all $e_h=e_0$, the condition compares $\prod_h m_h$ with
  $n$. A constant true test imposes no restriction, and a
  constant false test makes the sum zero. The two other tests,
  $uv=1$ and $uv>1$, are encoded directly by a cutoff at $3/2$
  as in Lemma 7.9.

In the application $\sigma=\nu=0.12415$ and $\rho=0.042$.
Taking $\zeta=\sigma$ gives $S_4\ll x^{0.91785+o(1)}$,
smaller than the original error $x^{1-\nu/10}=x^{0.987585}$.
Thus this change does not enlarge the error in either lemma
when used here.

This argument is specific to those tests. It does not replace
the pointwise assumption for arbitrary polytopes on arbitrary
supports. It also leaves the Type II and comparison-sequence
conditions to be verified separately.
