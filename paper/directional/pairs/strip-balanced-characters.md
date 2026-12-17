# Removing quadratic and small-conductor terms in the balanced test

The row congruence $n\equiv-4j^2\bmod q$ biases every quadratic
character of $q$. We prove that the entire contribution of these
characters saves a fixed power after summing the moving rows, for
**arbitrary coefficients on both factors** throughout the range of
[(B)](strip-balanced.md#1-the-two-tests).
[Section 4](#4-the-conductor-of-the-square) further removes all
characters for which the conductor of the square is at most
$P^{0.312}$, with a larger cutoff near equal factors.
A [mean square over positions](strip-character-shift.md) then
reaches $P^{0.3745}$ over the full range of factor sizes.

One can [discard rows with a prime cube in the modulus](strip-cubefree.md)
before projecting. Even without that step one can [discard small
sets of characters of large conductor](strip-character-order.md).
[Section 5](#5-a-test-using-only-congruences) gives a real formula for
the one-sided problem after the conductor cutoff.

## 1. A projection identity

Use the [row weights](strip-balanced-model.md#1-rows-and-weights),
including any allowed set $\mathcal R$ of rows. Write $K=|\mathcal R|$,
$q=q(r)$, $s=(n-Z_r)/Y_r$, and
$$
 V_{r,j}(s)=C_r(j)W_1(j/H)W_2(j/H-s-j^2/(qH)).
$$
The original rounded input uses this weight exactly, since the forced
value of $l$ is $j-(n-Z_r+4j^2)/(4q)$. Define
$$
 w^{>2}_n=\frac P{\mathcal M}\mathbf1_{n\equiv3\bmod4}
 \sum_{r\in\mathcal R}\frac1{\varphi(q)}
 \sum_{\substack{\chi\bmod q\\ \chi^2\ne\chi_0}}
 \chi(n)\sum_j V_{r,j}(s)\overline{\chi(-4j^2)} .
$$
Here $\chi_0$ is principal modulo the current $q$, and all characters
are extended by zero on nonunits.

**Proposition.** Let $P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$.
For $|\xi_u|,|\kappa_v|\le P^{o(1)}$ one has, for some fixed
$\delta>0$,
$$
 \sum_{U\le u<2U}\sum_{v\ge1}
 \xi_u\kappa_v(w_{uv}-w^{>2}_{uv}) \ll P^{1-\delta}.        \tag{1}
$$
Subintervals in either factor can be imposed by zeroing coefficients.
All power savings may depend on the fixed roughness exponent
$\kappa>0$ in $P^-(q)>R^\kappa$, where $R=P^{1/8}$.
Thus it suffices in (B) to bound $w^{>2}$, allowing for the
power-saving error in (1). We make no cancellation claim for its
full sum.

**Reduction.** For $n\equiv3\bmod4$, the condition that the forced
$l$ be integral is exactly $n\equiv-4j^2\bmod q$. The contribution
to $a_n$ of $(j,q)>1$ saves a power by the
[progression estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors).
Indeed for each prime $\ell\mid q$ it costs
$O(H(c_r H/\ell+r))$ per row before normalization, and each product
has $P^{o(1)}$ factorizations. On the remaining terms use character
orthogonality. For $\chi^2=\chi_0$ the factor
$\overline{\chi(-4j^2)}$ equals $\chi(-1)$ on units. Uniformly in $s$,
$$
 \sum_{(j,q)=1} V_{r,j}(s)
   =\frac{M_r}{H}\left(W(s)+O(P^{-\delta_0})\right)
$$
for some $\delta_0>0$. Dropping the shift inside $W_2$ costs
$O(c_rH\cdot H/q)$ by smoothness, and summing the unshifted
weight by complete periods costs $O(r)$ in addition to its main
term $c_rH W(s)$. The omitted multiples of $\ell$ cost
$O(c_rH/\ell+r)$ each. Use $M_r=c_rH^2+O(rH)$ and
$c_r\asymp R^{-0.001}$. The error is supported on a fixed bounded
range of $s$.

Each odd prime power dividing $q$ contributes a choice between the
trivial and Legendre character, since its principal units have odd
order. The number of choices is $O_\kappa(1)$.
Replace $1/\varphi(q)$ by $1/q$ at relative cost $O_\kappa(R^{-\kappa})$
and replace each such character by its primitive inducing character.
For the latter change count $O(Y_r/\ell+1)$ multiples of each
$\ell\mid q$ in the window. Thus all errors save a power in (1) even
after taking absolute values. The principal term is precisely $b_n$.
Writing $b_{r,n}$ for its summand from row $r$, it remains to prove
(1) with the difference of weights replaced by
$$
 \sum_r b_{r,n}\sum_{\substack{f\mid\operatorname{rad}(q(r))\\f>1}}
       \chi_f(-n),\qquad \chi_f(m)=\left(\frac m f\right).             \tag{2}
$$

## 2. Short character sums averaged over position

Set
$$
 T=P^{0.251125},\qquad L=\lfloor V/T\rfloor,\qquad
 B=\lfloor P^{0.23}\rfloor .
$$
In particular $V\gg P^{1/2}$, $L\gg P^{0.248875}$ and
$VL\gg P^{0.748875}$. Let $M>1$ be odd squarefree,
$M\ll P$, with all prime divisors above $R^\kappa$.
For disjoint intervals $J$ of $L$ consecutive integers in
$[V/4,4V]$ we claim that, for some $c>0$,
$$
 \sum_J\left|\sum_{v\in J}\chi_M(v)\right|^2
       \ll VL P^{-c}.                                                \tag{3}
$$
If $M\le P^{0.45}$ each inner sum is
$O(\sqrt M\log(2M))$ by finite Fourier expansion. Indeed the
zero frequency vanishes, and the complete sums have modulus at
most $\sqrt M$ by the prime Gauss sum and CRT. This proves (3)
in this range.

For larger $M$ we first prove
$$
 \sum_{n\in [V/8,5V]}\left|\sum_{1\le t\le L}\chi_M(n+t)\right|^2
       \ll VL^2 P^{-c_0}                                             \tag{4}
$$
for some $c_0>0$. The diagonal costs $O(VL)$. For positive
differences $h$ of two shifts, translating $n$ back to the
same interval costs $O(L^3)$ in total. After division by $L$
the off-diagonal to estimate is
$$
 \sum_{1\le h<L}(1-h/L)\sum_{n\in [V/8,5V]}\chi_M(n(n+h)).
$$
Drop $(h,M)>1$ at cost $O_\kappa(VL R^{-\kappa})$.
Average the shifts $n\mapsto n+bh$ for $1\le b\le B$,
with relative endpoint cost $O(BL/V)=O(P^{-0.021125})$.
As $\chi_M(h^2)=1$, put $z=n\bar h\bmod M$. If $m_z$ counts
the pairs giving $z$, the resulting sum in absolute value is at most
$$
 \frac1B\sum_{z\bmod M}m_z |S(z)|,\qquad
 S(z)=\sum_{b=1}^B\chi_M((z+b)(z+b+1)).
$$
The bounds $\sum m_z\ll VL$ and
$$
 \sum m_z^2\ll P^{o(1)}VL(1+VL/M)
$$
follow by counting $nh'\equiv n'h\bmod M$. After fixing $n,h'$,
there are $O(1+VL/M)$ choices for the positive integer $n'h$,
each with $P^{o(1)}$ factorizations.

We use
$$
 \sum_{z\bmod M}|S(z)|^4\ll P^{o(1)}(M B^2+\sqrt M B^4).             \tag{5}
$$
In the expansion, tuples of four shifts formed from equal pairs cost
$O(MB^2)$. Every other tuple has a unique minimum or a unique maximum.
In the minimum case take the root $-b_{\min}$ of the product of the
four quadratics. In the maximum case take $-b_{\max}-1$. This root
stays simple modulo every prime except possibly those dividing
$$
 D=\prod_{i\ne i_*} d_i(d_i+1),\qquad d_i=|b_i-b_{i_*}|,
$$
where $i_*$ is the chosen extreme. At each good prime the polynomial
has degree eight and is not a constant times a square, so the
[Weil bound, e.g. Shin, Proposition 2.2](https://mathweb.ucsd.edu/~trshin/papers/polynomial_progressions_two_three.pdf#page=5)
gives at most seven times the square root of that prime. At bad primes
use the trivial bound. By CRT the cost is
$\ll P^{o(1)}\sqrt M\,(M,D)^{1/2}$. To sum it, bound the last factor
by the product of $\sqrt{(M,d_i)(M,d_i+1)}$. For fixed extreme,
each of the other three variables costs at most
$$
 \sum_{1\le d<B}\sqrt{(M,d)(M,d+1)}
 \le \sum_{1\le d\le B}(M,d)\le B\tau(M)
$$
by Cauchy and divisor summation. This proves (5).

Hölder with exponents $2,4,4$ on $m_z^{1/2},m_z^{1/2},|S(z)|$
bounds the fourth power of the error relative to $VL$ by
$$
 P^{o(1)}(M/B^2+\sqrt M)\big(1/(VL)+1/M\big).
$$
This saves a power since $P^{0.45}<M\ll P$ and $VL\gg P^{0.748875}$.
This proves (4). Finally average the starting point of each $J$
over $\lfloor LP^{-c_1}\rfloor$ forward shifts, with
$0<c_1<\min(c_0/2,0.1)$. The inner sum changes by at most
$2LP^{-c_1}$ and the sets of new starting points are disjoint.
Using (4) gives (3), with a possibly smaller exponent.

## 3. From short sums to the moving windows

Use indices $\lambda=(r,f)$ as in (2), at most $O_\kappa(K)$
indices in all. For the same family of intervals $J$ as in (3),
and $|\beta_v|\le P^{o(1)}$, we have for some $c'>0$
$$
 \sum_{J,\lambda}\left|\sum_{v\in J}\beta_v\chi_f(v)\right|^2
       \ll K V L P^{-c'}.                                           \tag{6}
$$
Indeed, for fixed $J$ let $G_J$ be the Gram matrix of the vectors
$(\chi_f(v))_{v\in J}$ indexed by $\lambda$. For each pair
$f\ne f'$ put $g=(f,f')$ and $M=ff'/g^2$. The product character
agrees with $\chi_M$ away from multiples of primes dividing $g$,
at a cost $O_\kappa(LR^{-\kappa}+1)$ per interval. Hence (3)
applies to the squared Gram entries summed over $J$, with a possible
decrease of $c$.

For a fixed $\lambda$, the number of indices with the same conductor
$f$ is $\ll R/\ell+1$ for any prime $\ell\mid f$. In fact $r'$ must
be a root of $13X^4+2X^2-3\bmod\ell$, with at most four residue
classes. Since $K\gg R/(\log P)^{A_0}$ and $\ell>R^\kappa$, this
is power small relative to $K$. The corresponding Gram entries cost
at most $L$ each. Thus
$$
 \sum_J\|G_J\|_{\rm Frob}^2\ll K^2 VL P^{-c_2}
$$
for some $c_2>0$. The left side of (6) is bounded by
$P^{o(1)}L\sum_J\|G_J\|_{\rm Frob}$ by the operator norm bound.
Cauchy over $O(V/L)$ boxes gives (6).

To apply this to (2), absorb the restriction $uv\equiv3\bmod4$
into two separate pairs of residue restrictions on the coefficients.
Partition $u\sim U$ into intervals of length $\lfloor U/T\rfloor$
and use a common partition of the relevant $v$ range by the $J$
above, padding end intervals by zeros. Indeed $V/2\le v\le2V$
on the support. For each $r$, every $u$ interval meets at most
$O(P^{0.001})$ partner intervals in the window, and conversely,
since $Y_r\asymp P^{0.749875}$. On each such box replace
$W((uv-Z_r)/Y_r)$ by a constant. Its variation is
$O(P/(TY_r))=O(P^{-0.001})$ and all these boxes together have
$O(Y_r)$ integer pairs per row. As
$4P M_r/(\mathcal M Y_r)\ll P/(K Y_r)$, the total replacement
cost saves a power.

Bound the $u$ sum on each box trivially. For every $J$ and row
the partner intervals together cost $\ll P^{o(1)}(U/T)P^{0.001}$.
By Cauchy and (6), the sum of absolute $v$ sums over $J,\lambda$
is $\ll K V P^{-c'/2}$. Including the weight bound, the remaining
total is at most
$$
 P^{o(1)}\frac{P}{K P^{0.749875}}\cdot
   \frac{U P^{0.001}}{T}\cdot K V P^{-c'/2}
 = P^{1-c'/2+o(1)}.
$$
This proves (1). The averaging uses the same coefficient sequence
in all rows. The quadratic bias of one fixed row is compatible with
this estimate.

## 4. The conductor of the square

In (1) one may further replace $w^{>2}$ by the same sum restricted to
$$
              g=\operatorname{cond}(\chi^2)>P^{0.312}.
$$
In fact on each block with $U=P^a$ one may restrict to
$$
 g>P^{\min(0.1246875+a/2,\,0.99925/3)-\epsilon}             \tag{7}
$$
for any sufficiently small fixed $\epsilon>0$, with the power saving
depending on $\epsilon$. Thus, for example, at $a=1/2$ a cutoff
$P^{0.333}$ is available. This is a bound on the conductor of the
**square**, even if $\chi$ itself has larger conductor.

Fix $r$. We only need $g>1$ here. At odd prime powers, squaring a
character preserves its conductor exponent whenever that exponent is
at least two, by the odd order of the last group of principal units.
At exponent one it loses a factor exactly for a quadratic character.
Thus on units modulo $q$, each $\chi$ with this $g$ is the product of
a character $\rho\bmod g$ with $\rho^2$ primitive and a choice of
quadratic twists at primes dividing $q$ but not $g$. There are
$O_\kappa(1)$ choices of $g$ and twists per row. Fix these choices.
In $\chi(uv)$ absorb the twists and the restrictions to units modulo
$q$ into the two coefficients. In the $j$ sum this leaves, up to a
constant of modulus one,
$$
 D_\rho(s)=
 \sum_{(j,q)=1}V_{r,j}(s)\overline{\rho^2(j)} .
$$
For every fixed derivative order $k$ we have
$$
 \sup_s |D_\rho^{(k)}(s)|
 \ll_k P^{o(1)}\min\{rg,\sqrt g+H/\sqrt g\}.                         \tag{8}
$$
Indeed remove the extra coprimality conditions by inclusion-exclusion
over primes outside $g$, writing $j=dm$ with $(d,g)=1$.
The indicator $C_r(dm)$ has an additive Fourier expansion of
coefficient $1$-norm $O(\log r)$, by the geometric sum for an interval
of allowed residues of $2dm\bmod r$. The smooth factors and their
$s$ derivatives have bounded total variation in $m$. For any real
$\beta$ and an interval of length $O(1+H/d)$, sum
$\overline{\rho^2(m)}\exp(2\pi i\beta m)$ by Fourier expansion modulo
$g$. Each Fourier coefficient of the primitive character has modulus
at most $1/\sqrt g$ by the Gauss sum formula. Separating the frequency
nearest to zero modulo one and using a geometric sum for the others
gives $O(\sqrt g\log(2g)+H/(d\sqrt g))$.
Alternatively use the period $rg$ of
$C_r(dm)\overline{\rho^2(m)}$. It has mean zero since $(r,g)=1$.
Partial summation in each argument proves (8).

Put $T_0=P^{0.250125}$ and tile as in Section 3, now with side lengths
$X=U/T_0$, $Y=V/T_0$. Each box has $O(1)$ partners and there are
$O(T_0)$ relevant pairs of boxes per row. Inside each box
$D_\rho((uv-Z_r)/Y_r)$ has a separated Fourier expansion in $u,v$
in coordinates scaled by $X,Y$. The frequencies are common to
all $\rho$, and the coefficients at $(i,j)\in\mathbb Z^2$ are bounded
by the bound in (8) times $O((1+|i|+|j|)^{-4})$. Indeed all positive
order derivatives of $(uv-Z_r)/Y_r$ in these coordinates are bounded.
Multiply by a fixed smooth cutoff equal to one on the box before
expanding on a doubled box. The improved small-$g$ bound works
in exactly the same way.

For a common frequency the separated sums take the form
$A_\rho=\sum_{u}\alpha_u\rho(u)$ and
$B_\rho=\sum_{v}\beta_v\rho(v)$ on the two short intervals, with
coefficients bounded by $P^{o(1)}$. Orthogonality over all characters
modulo $g$ gives
$$
 \sum_\rho |A_\rho|^2\ll P^{o(1)} X(X+g),\qquad
 \sum_\rho |B_\rho|^2\ll P^{o(1)} Y(Y+g),
$$
by counting congruent pairs. Cauchy and the summable Fourier bounds
therefore give a cost relative to $M_r\asymp c_rH^2$ of
$$
 P^{o(1)}\frac{\sqrt g+H/\sqrt g}{c_rH}
             \sqrt{(1+g/X)(1+g/Y)} ,                                \tag{9}
$$
before global normalization. Here $T_0XY\asymp Y_r\asymp qH$
and $1/\varphi(q)\ll1/q$.

For $g\le P^{0.1}$ the square root factor is bounded, and the
improved numerator $rg\ll P^{0.225}$ saves a power over
$c_r H\asymp P^{0.24975}$. For $P^{0.1}<g<H$ the term $H/\sqrt g$
in (9), after multiplication by the square root factor, costs
relative to $c_rH$ at most
$$
 P^{0.000125+o(1)}
   \left(g^{-1/2}+X^{-1/2}+Y^{-1/2}+\sqrt{g/(XY)}\right),
$$
which saves a power since $X\ge P^{0.125275}$,
$Y\gg P^{0.249875}$ and $XY=P^{0.49975}$.
For $g\ge H$ absorb $H/\sqrt g$ into $\sqrt g$.
Finally the $\sqrt g$ term in (9) costs at most
$$
 P^{-0.24975+o(1)}
       \left(\sqrt g+g/\sqrt X+g/\sqrt Y+g^{3/2}/\sqrt{XY}\right).
$$
Since $X\ll Y$, the two binding conditions for a power saving here
are exactly the two exponent cutoffs in (7). The smaller cutoff
before subtracting $\epsilon$ is at least $0.3123875$ in (1).
This proves the stated further removal. Uniform cancellation for
the remaining large conductors is open in this argument.

## 5. A test using only congruences

By [averaging the shorter factor](strip-character-shift.md) we
can further remove $P^{0.312}<g\le P^{0.3745}$, with any
selection of these characters in each row. The new estimate saves
$P^{-0.0001875+o(1)}$ relative to $P$ **on this range**.
For the full removal we claim only a fixed positive saving,
which may depend on the roughness parameter.

Here is an explicit form of the remaining sum that requires no
complex character evaluations. For $d\mid q$ and $t$ a unit modulo
$q$ put
$$
 C_d(t)=\varphi(d)\,\mathbf1_{t\equiv1\bmod d}
       \prod_{\substack{\ell\mid q,\ \ell\ {\rm prime}\\\ell\nmid d}}
             \left(1+\left(\frac t\ell\right)\right),\qquad
 G_q(t)=\frac1{\varphi(q)}
        \sum_{\substack{g\mid q\\g>P^{0.3745}}}\ \sum_{d\mid g}
                            \mu(g/d)C_d(t).
$$
In particular $C_1$ includes the quadratic restrictions at all primes.
If $q$ is prime and $q>P^{0.3745}$, this becomes
$G_q(t)=\mathbf1_{t=1\bmod q}-(1+(\frac tq))/(q-1)$.

In fact $C_d(t)$ is the sum of $\chi(t)$ over characters modulo $q$
for which $\operatorname{cond}(\chi^2)\mid d$. At $\ell^a\parallel q$
with $b=v_\ell(d)>0$, the reduction kernel modulo $\ell^b$ has odd
order. A character whose square is trivial there is itself trivial
there. Local orthogonality therefore gives
$\varphi(\ell^b)\mathbf1_{t=1\bmod\ell^b}$. At $b=0$ the two choices
are the principal and quadratic characters. This proves the product
by the Chinese remainder theorem. Möbius inversion gives $G_q$ as
the normalized sum over the retained characters. The formula applies
also when $q$ contains prime powers.

Define the real weights
$$
 W_n^{\rm high}=\frac{P}{\mathcal M}\mathbf1_{n\equiv3\bmod4}
    \sum_{\substack{r\in\mathcal R\\(n,q)=1}}
    \sum_{(j,q)=1}V_{r,j}((n-Z_r)/Y_r)
         G_q\big(n(-4j^2)^{-1}\bmod q\big).
$$
Keep the unit conditions and the separate congruence modulo four.
Use the [fixed rectangles](strip-least-boxes.md) at tolerance
$1/20000$ and define
$$
 F_{\rm high}=\sum_i\sigma_i\sum_{u\in U_i,\ v\in V_i} W^{\rm high}_{uv}.
$$
Then **unconditionally** $F=F_{\rm high}+o(B_P)$ for the $F$ in
[the one-sided test](strip-least.md#4-two-ways-to-isolate-the-remaining-estimate).
Indeed both indices exceed $P^{0.3759}$. Split at $u=\sqrt{2P}$.
Above that point $v\le\sqrt{2P}$ on the support, so interchange
the variables, keeping the restriction on $u$ in its coefficient.
In either part split the chosen index into $O(\log P)$ dyadic
intervals starting at $P^{0.3759}$. Apply (1), Section 4 and the
[interval average](strip-character-shift.md) with indicator
coefficients common to all rows. There are only a fixed
number of rectangles. This proves the replacement.

In particular, it would suffice to show
$F_{\rm high}\ge-0.925B_P$ on an unbounded sequence of scales.
This inequality is open.
A [lower bound for the remaining terms](strip-support.md#4-what-survives-in-the-large-conductors)
limits the savings obtainable uniformly in arbitrary coefficients.
The [finite checks](CHECKS.md#the-square-root-scale)
concern the projection itself.
