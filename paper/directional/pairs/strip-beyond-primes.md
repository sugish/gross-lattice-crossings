# Prime discriminants below the 23/40 threshold

For a prime $p$, let $U(p)$ be the largest first strict primitive
excess over ordered pairs of Gross lattice types with unequal minima.
Write $C=\sqrt{64/(13\sqrt3)}$, $\Delta(p)=Cp^{3/4}-U(p)$.

**Theorem.** Fix a reduced class $a\bmod Q$, a constant $c>0$ and
$0.57499\le\alpha<7/12$. For all sufficiently large real $P$, with
$L=\log P$,

$$
 \frac{P^{4\alpha-11/8}}{L^3}
 \ll_{\alpha,c,Q}
 \#\{P<p\le2P:\ p\ {\rm prime},\quad p\equiv a\bmod Q,\quad
                        \Delta(p)\le cP^\alpha\}
 \ll_{\alpha,c}\frac{P^{4\alpha-11/8}}{L^2}.            \tag{1}
$$

At $\alpha=0.57499$ the exponent of the count is $0.92496$.
The multiplier can be arbitrarily small and fixed. In particular
one can take $\Delta(p)=o(p^{0.57499})$ along a sequence in each
class, by taking $c=1/j$ in successively larger blocks. See also
[simultaneous realization of a slope](strip-slope.md).
The second parameter choice below extends (1) down to $0.5749875$.

## 1. Two bilinear estimates and a change of weight

Put $t=3/4-\alpha$. In the [previous argument](strip-edge.md)
the Type II interval $[\theta,\theta+\nu]$ had $\theta=\nu$.
Requiring $\theta\le\nu$ forces $t<7/40$. We allow $\theta>\nu$
and change the convolution on vectors that contain a coordinate
in $[\nu,\theta)$. All decimals in the table are exact.
Use the first row for the stated range or the second for the extension.

| $\delta$ | $t_{\max}$ | $\theta$ | $\nu$ | $b=\theta+\nu$ | $\gamma$ | $I=[q_0,q_1]$ |
|---|---|---|---|---|---|---|
| $1/12500$ | $0.17501$ | $0.07508$ | $0.07484$ | $0.14992$ | $0.57508$ | $[0.35016,0.37492]$ |
| $1/10000$ | $0.1750125$ | $0.0751$ | $0.0748$ | $0.1499$ | $0.5751$ | $[0.3502,0.3749]$ |

Take $1/6<t\le t_{\max}=7/40+\delta/8$. Use the
[positive weights on witnesses](strip-primes.md#1-positive-weights-on-witnesses)
with $h=\xi P^{-t}$, for a fixed $\xi>0$, $Y=hP$,
$R=P^{1/8}$, $D=h^2\sqrt P$ and $x=2P$. The prime indices
$r\asymp R$ give disjoint windows. The supply of rough moduli is
$\mathcal N\gg RD/L^2$ since $J=hP^{1/4}\gg P^{1/14}$.
Use the weights $(a_n,b_n)=P(A_n,B_n)/(\mathcal N Yh)$ restricted
to the given class, and $w_n=a_n-b_n$.

The strict inequalities

$$
 \gamma<1-2t,\qquad 4t-5/8<\theta<b<1/2-2t,\qquad
 2t<q_0<q_1<(2-5t)/3
$$

hold even at $t_{\max}$. They give [maximal Type I](strip-mean-sharp.md),
[Type II on the first interval](strip-small.md) and
[Type II on $I$](strip-bdh.md), with power savings on slightly
enlarged intervals. For the last estimate use its Section 7,
including the removal of exceptional moduli using $J\gg P^{0.06}$.
Roughness ensures $(d,Q)=1$ for every modulus $d$ eventually.
For Type II split each product into the finitely many compatible
factor classes, as in [the fixed-class proof](strip-primes.md#4-a-fixed-arithmetic-progression).

The [remaining inputs](strip-beyond-inputs.md) include the comparison
law for up to thirteen factors, $\sum_p b_p\sim P/(\varphi(Q)L)$,
divisor moments, a localized boundary estimate and the negligible
mass (S) of repeated large prime factors. The proofs there apply
throughout $1/6<t\le t_{\max}$ since each bound on $t$ used there
is an upper bound, apart from disjointness which needs $t>1/8$.
In particular the second-moment shortcut at $\theta=\nu$ is no
longer needed.

## 2. Transfer and positivity

Use [Ford–Maynard, Section 7](https://arxiv.org/pdf/2407.14368v1#page=51)
(FM). The parameters satisfy (6.1) and $\nu<1-\gamma$.
Write $\mathbf v(n)$ for the increasing list of prime-factor
logarithms divided by $\log n$, with multiplicities. The region
$\mathcal H$ of (7.1) consists of those coagulations of fundamental
vectors whose resulting lists have at least two entries, each at least $\nu$.
Use [the modified weight](strip-beyond.md) with $\epsilon=\delta$,
and set $F=\mathbf1\star g$. That calculation verifies Definition 7.2,
including the support condition when there is a middle coordinate.

As in [the transfer argument](strip-transfer.md),
use the proof of FM Proposition 7.19 with $\sigma=\nu$ in Proposition
7.22, replacing its boundary estimate by
[Section 2 here](strip-beyond-inputs.md#2-divisor-moments-and-the-boundary-error).
The sum over divisors truncated at $n^\gamma$ has negligible
signed sum outside the primes and the coagulations. On a coagulation
the support condition makes the truncation redundant and the small
part contributes the sum of the Möbius function over its divisors.
This vanishes unless that part is one. On primes the weight is one.
On $\mathcal H$ we may sum over subsets of positions by (S).
Consequently

$$
 \sum_p w_p=\sum_{\mathbf v(n)\in\mathcal H}
                        w_n(-F(\mathbf v(n)))+o(P/L).
$$

With $m$ coordinates in $[\nu,\theta)$ and remaining list $T$,
the new convolution is $(1-m)F_0(T)-26\binom m2$, where $F_0$ is
the all-large convolution. This kills every term with $m=1$.
For $m\ge2$ keep the entire nonnegative loss. On $m=0$ the region
is the full union of the simplices with all coordinates above $b$.
Remove exactly the [individual three- and four-factor losses](strip-edge.md#2-removing-individual-terms-from-the-loss)
with $17/40$ replaced by $(1-b)/2$ and interval $I$ from the table.
The complementary tests are disjoint since $1-2b<2q_0$.
The proof by separation into two ordered lists applies unchanged.
All cuts are rational, including the all-large condition, and the
second Type II estimate covers $P^{q_0}\le m'\le x^{q_1}$ for the
selected prime or prime pair $m'$.

The remaining loss $G$ is nonnegative pointwise. Thus
$\sum_p a_p\ge\sum_p b_p-\sum_{\mathbf v(n)\in\mathcal H}
 b_nG(\mathbf v(n))+o(P/L)$.
Apply (b.2) on the finite polytope partition, with the
[explicit integral bounds](strip-beyond.md#two-explicit-choices).
The margin exceeds $0.0106$ or $0.0092$ respectively, so in either
case $\sum_p a_p\ge0.009\sum_p b_p$ for large $P$.

## 3. Counting distinct primes

Undoing the normalization gives
$\sum_{p\equiv a\bmod Q} A_p\gg_Q\mathcal N Y h/L\gg_Q YRDh/L^3$.
By the [collision bound](strip-small.md#5-forgetting-multiplicities)
the cost of discarding primes with multiple witnesses is at most
$P^{o(1)}YRDh(Dh+h)=o(YRDh/L^3)$ since $1/2-3t<0$.
Each remaining witness has bounded weight. Use
$YRDh=\xi^4 P^{13/8-4t}=\xi^4 P^{4\alpha-11/8}$
and the geometric implication $\Delta(p)\ll hP^{3/4}$, choosing
$\xi$ small enough for the prescribed $c$. This proves the lower
bound. The upper bound is [the geometric count (3)](unequal-sharp.md)
even without the congruence.

**Scope.** [StripBeyond.lean](../../../lean/GrossCrossings/Directional/StripBeyond.lean)
checks finite convolution, the mixed sign, small-coordinate sums
and exponent arithmetic. Run `python -B -O check_strip_beyond.py`
in this directory for the rational bounds. The analytic estimates,
transfer and counting proof are on paper. The larger Type II range
shrinks to the empty interval at $t=2/11$. Reaching $t=1/4$ and
the [optimal square-root constant](unequal-secondary-sieve.md)
remains open. No prime-values conjecture is used in (1).
