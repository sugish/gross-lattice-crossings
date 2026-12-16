# Two estimates for averaging the short windows

Let $P\to\infty$, $Q=P^{a+o(1)}$ with any fixed $a>0$. Assume that
$Q$ is eight times an odd squarefree number and that $P^+(Q)\ll\log Q$.
Write $L=\log Q$, $T=P^\tau$ with any fixed $\tau>0$. We allow $T\ge Q$.
Only the fourth moment in Section 2 requires $\tau<1/4$.

## 1. The density near one and the exceptional zero

For each fixed $0<d<1$ there exists $v_0>0$ such that, for $0\le v\le v_0$,

$$
 J(v)=\sum_{\substack{\chi\bmod Q\\\chi\ \mathrm{real}}}
 N_\chi(1-v,2T)\ll_{a,\tau,d} P^{dv}.                         \tag{1}
$$

Here $N_\chi(\sigma,Y)$ counts nontrivial zeros of the primitive
inducer with real part at least $\sigma$ and absolute ordinate at most
$Y$, with multiplicity. The principal character contributes the zeros
of $\zeta$. The implied constant can also depend on the smoothness bound.

We adapt [the density argument for smooth moduli](../spectrum/smooth.md#2-a-density-bound-near-one)
to polynomial height. Fix $A>0$ with $4T\le Q^A$ eventually. Choose
$0<\kappa<1/40$ so small that $23a\kappa<d$ and put
$W=Q^\kappa,\ U=W^5,\ V=W^6,\ X=W^{10}$.
For some sufficiently small fixed $0<\xi<\min(\kappa,A)$ and $c>0$,
we have

$$
 \sum_{n\in I}\chi(n)n^{it}\ll NQ^{-c}
 \qquad(I\subset[N,2N],\ N\ge Q^\kappa,\ |t|\le Q^A)             \tag{2}
$$

for every real character modulo $Q$, except the principal character
when $|t|<Q^\xi$. For $|t|\le Q^\xi$ and nonprincipal characters
use [the untwisted estimate (2)](../spectrum/smooth.md#1-character-sums)
and partial summation, choosing $\xi$ less than half that saving.
Above $Q^\xi$ use [twisted differencing](twisted.md#1-twisted-sums-at-polynomial-heights).
Its proof also works for imprimitive characters modulo $Q$ by factoring
the full modulus, since the periodic factors can include the
coprimality indicators.

Choose $\xi$ small enough that $4a\xi<d$. The principal zeros
with $|\Im\rho|<Q^\xi$ satisfy (1) by
[Pintz, Corollary 1, (2.10)](https://www.impan.pl/shop/en/publication/transaction/download/product/113108#page=3),
which gives $O(Q^{4\xi v})$ for $v\le1/8$. Even if counted first
without multiplicity, the local bound $O_A(1+vL)$ below costs
less than the slack $P^{dv}Q^{-4\xi v}$ up to a constant. We treat
the remaining list of pairs $(\chi,\rho)$ together, including the
principal zeros at greater heights.

### A common detector

Use the divisor sums $\Psi,\theta$ of
[the density argument](../spectrum/smooth.md#2-a-density-bound-near-one).
Its second-moment bounds give
$\sum_{U<n\le X}\Psi(n)^2/n\ll1$ and
$\sum_{1<n\le y}\theta(n)^2\ll y/\log W$.
For every listed pair and sufficiently small $v_0$,

$$
 \sum_{U<n\le X}\Psi(n)\theta(n)\chi(n)n^{-\rho}=-1+o(1).        \tag{3}
$$

Indeed expand both weights. Each term with least common multiple
$\ell\le W^7$ involves the partial series for $L(\rho,\chi)=0$
up to $X/\ell\ge W^3$, times $\chi(\ell)\ell^{-\rho}$. We work
with the induced character modulo $Q$, whose extra Euler factors
do not affect the vanishing. Fix $B>A+4$. From $X/\ell$ up to
$Y=Q^B$ the sum costs $O(LQ^{-c+Bv})$ before this factor, by (2)
on dyadic intervals and partial summation against the real power.
For the last step write $m_\chi$ for the mean of the periodic
character. Partial summation from
$\sum_{n\le y}\chi(n)=m_\chi y+O(Q)$, first to the right of one
and then by analytic continuation, gives

$$
 L(\rho,\chi)-\sum_{n\le Y}\chi(n)n^{-\rho}
 =m_\chi\frac{Y^{1-\rho}}{\rho-1}
 +O((1+|\rho|)QY^{-\Re\rho}).
$$

The mean vanishes unless $\chi$ is principal, and then our list
has $|\Im\rho|\ge Q^\xi$. These terms therefore cost at most
$O(Q^{Bv-\xi}+Q^{1+A-B+Bv})$.
Summation over the divisor weights
costs $O(L^3 W^{7v})$ since $\sum_{i,j\le V}1/[i,j]\ll L^3$ by
separating the gcd. All errors are $o(1)$ on reducing $v_0$.
The contribution of $n=1$ is one and $\Psi$ vanishes for $2\le n\le U$,
which proves (3).

### Inner products

Take a fixed real smooth function $g$ supported in $[4\kappa,11\kappa]$
and equal to one on $[5\kappa,10\kappa]$. Pair each vector

$$
 g(\log n/L)\theta(n)\chi(n)n^{1/2-\rho}
$$

with the common vector $\mathbf1_{U<n\le X}\Psi(n)/\sqrt n$.
For different characters the product character is nonprincipal.
For equal characters with ordinate difference at least $Q^\xi$
in absolute value it is principal at high frequency. In both cases
the inner product of the two listed vectors is $o(1)$ uniformly.
Indeed after expanding $\theta^2$ the shortest inner scale is
$W^4/W^2=W^2$. Absorb the oscillation into (2) and sum by parts
against the smooth weight times the real power, at a total cost
$O(L^4Q^{-c} W^{22v})$, decreasing $v_0$ as needed.

For equal characters at closer ordinates use the same calculation
as in the density argument with $Q^\xi$ in place of its bound for
the ordinate difference. The rounding error
$O(Q^{-2\kappa+\xi+8\kappa v+o(1)})$ is $o(1)$ and the main term is
$O_\kappa(W^{22v}/(1+L^2|\Im(\rho-\rho')|^2))$ by two integrations
by parts.
For a single character, each interval of length $1/L$ has
$O_A(1+vL)$ listed zeros, by the local count in the density argument
since $\log(Q(2+2T))\ll_A L$.
Thus if $J'$ is the size of the remaining list, each absolute row sum
is $O_{\kappa,A}((1+vL)W^{22v})+o(1)J'$.
Cauchy–Schwarz on the sum of the vectors, using (3) and the bounded
norm of the common vector, now gives

$$
 (J')^2/4\ll_{\kappa,A} J'(1+vL)W^{22v}+o(1)(J')^2.
$$

Absorb the last term and use $23a\kappa<d$ to prove (1).

### Relative saving

Use [the polynomial-height repulsion estimate](twisted.md#2-repulsion-at-polynomial-heights)
with $\nu>0$ so small that $\nu a<1-d$. Use the same exceptional
zero $1-\delta_1$, if present, and set $\omega=\min(1,\delta_1 L)$,
or $\omega=1$ without an exception. Reduce $v_0$ to the repulsion
range. Then

$$
 \sum_{\chi\bmod Q\ \mathrm{real}}
 \sum_{\substack{\Re\rho\ge1-v_0\\|\Im\rho|\le2T}}^{\prime}
    P^{\Re\rho-1}=o(\omega),                                     \tag{4}
$$

where the prime excludes the exceptional zero. If the list is nonempty,
let $z_*$ be the least $(1-\Re\rho)\log P$ on it. The zero-free region
gives $z_*\to\infty$. Applying (1) in unit intervals starting at $z_*$
gives $O(e^{-(1-d)z_*})$ for the sum, while repulsion gives
$\omega\gg\exp(-\nu z_*L/\log P)$. This proves (4).

## 2. Fourth moment of the prime centers

In this section take $0<\tau<1/4$. Let $R=P^{1/8}$ and let $r$ run over any subset of the primes
in a fixed interval $cR\le r\le CR$ with $0<c<C$. Put
$x_r=(r/\lambda)^8$ for fixed $\lambda>0$ and take complex coefficients
$|a_r|\le P^{o(1)}$. Uniformly for $\sigma$ in a fixed bounded interval,

$$
 \int_{-2T}^{2T}
 \left|R^{-1}\sum_r a_r(x_r/P)^{\sigma+it}\right|^4 dt
 \ll P^{o(1)}.                                                   \tag{5}
$$

Indeed the square of the unnormalized sum is, up to a common phase,
$\sum_{m\asymp R^2} b_m m^{8it}$ with $|b_m|\le P^{o(1)}$.
A product of two primes has at most two ordered factorizations.
On integrating the absolute square, the diagonal costs
$O(TR^2 P^{o(1)})$. For unequal indices $m,n$ the integral of the
phase is $O(R^2/|m-n|)$, giving $O(R^4 P^{o(1)})$ in total by the
harmonic sum. Now $T<R^2$, proving (5). Reversing the sign of $t$
or normalizing by the actual number of primes when it is $R^{1-o(1)}$
does not affect the bound.
