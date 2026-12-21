# The leading constant in the uniform factorial-moment range

The [logarithmic-order bound](poisson-multiscale.md) can be made
sharp in its leading constant. There are two constants. On fixed
compact sets of shapes the obstruction comes from all the inputs
lying on a common circle. On the whole modular surface that circle
can be short enough to contain every label in the observation window.

## 1. Statement

Use [the torsion model and interval notation](poisson-multiscale.md#1-result).
Write $b=1$ for the full Haar average over shapes and $b=2$ for
uniformity on a fixed compact family of shapes. Let
$$
  0<a<b/\log 2,\qquad R=\lfloor a\log m\rfloor,\qquad M=2^{m-1}.
$$
Logarithms are natural. The input orders $N_i\ge3$ are pairwise
coprime. The common shift of order dividing two may be chosen given
the shape independently of the torsion inputs.

**Theorem.** For some $\kappa>0$ depending on $a,b$ and all
sufficiently large $m$, uniformly for $1\le r\le R$, intervals
$I_h\subset[0,R]$ and deterministic weights $|w|\le1$ on all
ordered label tuples,
$$
 \left|\mathbb E\sum_{\boldsymbol\sigma}^* w(\boldsymbol\sigma)
            \prod_{h=1}^r 1_{I_h}(Z_{\sigma^h})
   -M^{-r}\prod_{h=1}^r|I_h|\sum_{\boldsymbol\sigma}w(\boldsymbol\sigma)
 \right|\le e^{-\kappa m}.                                      \tag{1}
$$
The star requires distinct labels. The bound also applies to
half-open or degenerate intervals. In particular the factorial
moments of the count in $[0,1]$ converge uniformly to one through
order $R$.

For $a>b/\log 2$ the latter moment at order $\lceil a\log m\rceil$
can diverge by [the two obstructions](poisson-multiscale.md#8-why-the-logarithmic-order-is-necessary).
Thus each constant is sharp for a uniform theorem over the input
orders and shifts. For Haar averaging the
[refined threshold](poisson-threshold.md#1-statement) includes
equality in the leading coefficient. The compact endpoint remains
open here. The obstruction concerns
factorial moments and imposes no such restriction on distributional
convergence by itself.

The proof has two parts. A weighted count deals with tuples having
short congruence relations at the scale of the targets. A sieve deals
with the primitive inputs on the remaining tuples. We take
$\epsilon>0$ sufficiently small that
$$
 \epsilon<1/20,\qquad
 a\log 2\,(1+\epsilon)<b,\qquad
 a\log 2\,(1/2+4\epsilon)<1.                            \tag{2}
$$

## 2. The saving at each shape

Let $s$ be the shortest lattice length, $\rho=\sqrt{R/(\pi M)}$.
Use the sign columns $c_i\in\{\pm1\}^r$, with the first column all
positive, and put
$$
 \mathcal L=\{z\in\mathbb Z^r:N_i\mid z^tc_i\text{ for every }i\},
 \qquad V(h)=\operatorname{span}_{\mathbb R}(\mathcal L\cap[-h,h]^r).
$$
Let $H$ be the dyadic threshold of
[the successive-minima bound](poisson-multiscale.md#4-the-gain-from-the-successive-minima).
In detail, for $s'=\max(s,\rho)$ the two scalar frequency cutoffs
are $K_1=\max(1,\lfloor s'/(16\rho)\rfloor)$ and
$K_2=\lfloor1/(8\rho s')\rfloor$, and $K_2\le H<2K_2$.
There are $O(m)$ choices and
$$
  \log H\le ((\log 2)/b+o(1))m.
$$
Write $k=\dim V(H)$, $j=r-k$ and $P=\prod_{i\le k}\lambda_i$,
where $\lambda_i=\min\{h:\dim V(h)\ge i\}$. At any such shape
the probability of all the hits is bounded by
$$
 \exp(o(m)) M^{-j}P^{-b}.                                    \tag{3}
$$
For $b=1$ this is the cited bound before shape integration.
For $b=2$, both cutoffs are comparable to $H$, so both frequency
lists have at most $(4H)^k/P$ choices by the same subdivision
modulo successive powers of two. This gives (3) since each scalar
kernel contributes $O(1/K_i)$ per frequency. The implied
$C^r R^r$ factor costs $\exp(o(m))$ in both cases.

## 3. Prefix counts with few recorded positions

Use the [sequential count](poisson-multiscale.md#2-a-count-at-one-threshold)
at a threshold $h$. At every prefix let $d$ be the dimension of
its short span, **before** reading the next column. Mark the
step if the dimension drops, the index on an unchanged span
increases, or the input order is even. For an unmarked step
there are at most $2^{r-d}$ choices given the prefix. These
statements also hold when one designated column is omitted.

Put $q=m/(\log m)^4$ and $t=\lceil\sqrt{\log m}\rceil$. For the
set of marked positions $B(h)$ one has
$$
 |B(h)|\le q+r+1+\frac{r\log(h\sqrt r)}{\log q}.                \tag{4}
$$
Indeed the nontrivial indices are pairwise coprime, their product
is at most $(h\sqrt r)^r$, and at most $q$ can be at most $q$.

Call a step late at $h$ when $d<k(h)+t$, where $k(h)$ is the
final dimension at this threshold. The late steps form a suffix.
Let $P(h)$ be the product of its final successive minima through
$k(h)$, with empty product one. The late marks satisfy
$$
 |B_{\rm late}(h)|\le q+r+1+
 \frac{\log P(h)+\tfrac r2\log r+t\log(h\sqrt r)}{\log q}.       \tag{5}
$$
To see this, the covolume at the start of this suffix is at least
one because its lattice is integral. The final covolume is at most
$r^{k(h)/2}P(h)$, using independent rows of the successive
lengths. The total dimension drop on the suffix is at most $t$.
Multiplying the covolume inequalities from the sequential count
on this suffix gives (5).

### Combining thresholds

Fix $H$ and use
$$
 h_\ell=\min(H,\exp((1+\epsilon)^\ell)),\quad
 L=\left\lceil\log_{1+\epsilon}\log H\right\rceil,\quad
 0\le\ell\le L .
$$
Let $k_\ell=k(h_\ell)$, $k_{-1}=0$, and $l_\ell=k_\ell-k_{\ell-1}$.
Here all columns are used. Record the dimensions and only the
late marked positions at each threshold. Put
$$
 P_0=\prod_{\ell=1}^L h_{\ell-1}^{l_\ell}.
 \qquad
 \log P_0\le\log P\le(1+\epsilon)\log P_0+r .                  \tag{6}
$$
For fixed dimensions the number of such records is
$\exp(o(m+\log P_0))$, uniformly in the dimensions. Indeed
$L=O_\epsilon(\log m)$ and $\sum_\ell\log h_\ell=O_\epsilon(m)$.
Also
$$
 \sum_\ell\log P(h_\ell)
 \ll_\epsilon m+(\log\log m)\log P .
$$
The minima with $\log\lambda_i\le m/(\log m)^3$ cost
$O(r(L+1)m/(\log m)^3)$ here. Each larger minimum occurs in
only $O_\epsilon(\log\log m)$ products. By (5) the total number
of recorded positions across the levels is therefore at most
$O_\epsilon((m+\log P_0)/\sqrt{\log m})$. Choosing this many
positions among $(L+1)m$ costs $\exp(o(m+\log P_0))$ by the
binomial bound, since the ratio of the ambient size to this
budget is $O_\epsilon((\log m)^{3/2})$. The dimensions themselves
have only $(r+1)^{L+1}=\exp(o(m))$ possibilities.

### Paying for the unrecorded positions

At column $i$ assign the loss in bits
$$
  u_i=\sum_{\ell:\ i\in B(h_\ell)} l_\ell.
$$
The sum over the entire matrix satisfies
$$
 \sum_i u_i\le (a(1+\epsilon)+o(1))\log P_0+o(m).              \tag{7}
$$
Indeed sum (4) with weights $l_\ell$ and use
$r/\log q\le a+o(1)$ and
$\sum_\ell l_\ell\log h_\ell\le(1+\epsilon)\log P_0+r$.

For a fixed record and a given prefix, sum $2^{-u_i}$ over all
possible next columns admitting a continuation with this record.
The sum is at most
$$
                 2^j(1+(L+1)2^{-t}).                        \tag{8}
$$
To prove this, distinguish the largest unmarked level $\ell$,
using $-1$ if none exists. The loss is at least $k-k_\ell$.
If this largest level is late, its identity is known from the
prefix and the record, since it must be the largest late unmarked
level. The alternative $-1$ is possible only if there are no late
unmarked levels. Thus these alternatives together cost at most
$2^j$, by the unmarked branch bound $2^{r-k_\ell}$ or the trivial
$2^r$ bound at $-1$. If the largest unmarked level is early,
its prefix dimension is at least $k_\ell+t$, saving an additional
factor $2^{-t}$ for each of at most $L+1$ alternatives.
This argument does not require the marked sets to be nested.

Iterating (8) down the tree of prefixes and using (7) yields the
following count for each fixed list of dimensions, including
the choices of records:
$$
 2^{jm}\exp\!\left((a(1+\epsilon)\log 2+o(1))\log P_0+o(m)\right).
                                                               \tag{9}
$$
Here $(L+1)2^{-t}=o(1)$. In particular the cost multiplying
$2^{jm}$ in (9) is absorbed by the saving in (3) when
$\log P_0$ is at least a fixed positive multiple of $m$.

## 4. Tuples with a relation at the target scale

Assume $k\ge1$ and consider the actual sum over distinct labels.
From (2), (3), (6) and (9), the terms with $\log P_0\ge m/20$
total $O(e^{-c_1m})$ for some $c_1>0$. In the remaining case
$\log P\le(1+\epsilon)m/20+r$. Write $W=V(H)^\perp$.

If $W$ has two coordinates equal up to sign, the
[minor argument](poisson-multiscale.md#6-summation-and-the-cusp)
shows that hits are possible only when
$s\le2\rho r^{k/2}P$. The right side is exponentially small.
This excludes the tuples on compact families. In the Haar case
the corresponding shape mass is exponentially small, and (3)
and (9) still bound the sum of the contributions at any such
shape by $\exp(o(m))$.

Suppose instead that $W$ is separated. The
[pivot test](poisson-dual.md#the-other-columns) gains a factor
$3/4$ on each unmarked step at the top threshold $H$ apart
from $o(m)$ further positions. In detail, while the prefix
dimension exceeds $k$ one already gains $1/2$. When it first
equals $k$, choose independent integral rows of its relation
lattice with the prefix successive lengths. Their product of
lengths is at most $P$ since the prefix lattice contains the
final one. Every maximal minor has size at most $r^{k/2}P$.
The pivot test excludes primes dividing one nonzero integer of
size at most $2(r^{k/2}P)^3$. Splitting the primes at $q$ as
in (4) gives $O(q+(m+r\log r)/\log q)=o(m)$ extra positions.
These are fixed by the prefix once its dimension reaches $k$.
For a single nonzero coefficient in the pivot expression, the
extra prime divisors include those of the difference of the
squared numerator and denominator. This difference is nonzero
by separation, so no signs are then possible at the other primes.

To incorporate the gain in (8), multiply the weight $2^{-u_i}$
by $4/3$ whenever this improved top-level bound applies.
The new sum bound is $2^j(1+(4/3)(L+1)2^{-t})$. The top level is then
the largest unmarked one, and its number of choices drops by
at least the compensating factor relative to $2^{r-k}$.
If it is early, use its original bound $2^{r-d}$ and allow a
factor $4/3$ on the negligible term $(L+1)2^{-t}$ in (8).
There are at least
$$
 (1-a(\log 2)/b-o(1))m
$$
improved steps by (4) and the upper bound on $\log H$. This
is a positive proportion. The count (9) therefore gains an
exponentially small factor. Together with (3) this bounds
the total over all $k\ge1$ by $O(e^{-c_2m})$ for some $c_2>0$.
There are only $\exp(o(m))$ choices of dimensions and $O(m)$
dyadic $H$, already harmless in these estimates.

## 5. A tuple test allowing one deleted column

Set
$$
 H_*=M^{1/2+4\epsilon},\qquad K=\lfloor M^{1/2+2\epsilon}\rfloor .
$$
Call a tuple regular if after **any one** column is deleted there
is no nonzero integral relation of sup norm at most $H_*$ satisfying
the remaining congruences. We claim that the number failing this test
is at most
$$
  2^{(r-1)m}
   2^{(a(\log 2)(1/2+4\epsilon)+o(1))m}.                      \tag{10}
$$

Fix the column to delete. The final dimension for the remaining
columns at $H_*$ is at least one for a failure. Count as in §3
with the single target dimension one. At steps of prefix dimension
$d<1+t$ record each marked position. There are $o(m)$ such marks,
since at the start of this suffix $d\le t$ and the product of
subsequent nontrivial indices is at most $(H_*\sqrt r)^t$.
Thus the recording cost is $\exp(o(m))$. Weight a marked step by
$1/2$ and an unmarked step by one. At a recorded or otherwise
determined step their weighted branch sum is at most $2^{r-1}$.
At a step of dimension $d\ge1+t$ it is at most
$2^{r-1}(1+2^{-t})$, by summing the two possibilities.
The total marks satisfy (4) with $h=H_*$. Removing the weights,
including the arbitrary deleted column and summing over its position
gives (10). In particular these tuples are an exponentially small
fraction of all tuples by (2).

## 6. The sieve on a regular tuple

Assume first that $s\ge M^{-\epsilon/2}$ and the tuple is regular.
We show that the probability of its hits, for the actual primitive
inputs, equals
$$
 V_I+O(M^{-r}e^{-c_3m}),\qquad V_I=M^{-r}\prod_h|I_h|           \tag{11}
$$
for some $c_3>0$, uniformly in the shape in this range.

**Full grids.** Begin with independent full $N_i$-grids. For a
squarefree divisor $D$ of $\prod_i N_i$, let $E_D$ require that the
two numerator coordinates at input $i$ are divisible by every prime
of $D$ dividing $N_i$. Its probability is $D^{-2}$ and conditional
on $E_D$ the grids have orders $N_i/\gcd(D,N_i)$. If $D\le M^{2\epsilon}$,
every joint nonconstant Fourier coefficient in the box of scalar
radius $K$ vanishes exactly. Indeed a surviving frequency would give
a nonzero scalar relation $z$ on the reduced grids. Then $Dz$ is
a relation of norm at most $H_*$ on the original grids, contradicting
regularity. This conclusion also holds for $D$ consisting of a
single arbitrarily large prime, because one can discard its entire
input and still exclude the relation $z$.

Here is the needed uniform smoothing error in these cases.
On each of the $2r$ scalar circles use a probability kernel
proportional to
$$
 \left|\sum_{h=0}^{P'-1} e^{2\pi i h y}\right|^{2n},
 \qquad n=\lceil10R/\epsilon\rceil,\qquad P'=\lfloor K/n\rfloor.
$$
Its Fourier support lies in the box just considered. The smoothed
law is Haar on the product torus, independent of the translation.
For $\Delta=M^{-1/2-\epsilon}$ the probability of moving any
coordinate by more than $\Delta$ is at most
$4rP'(\pi/(4P'\Delta))^{2n}\le M^{-4R}$ by the
[sine bound](poisson-dual.md#2-fourier-estimates-for-a-list-of-rows).
The distance perturbation off this event is $O(\Delta/s)$.
Since $s\ge M^{-\epsilon/2}$, the target radii are below the
injectivity radius. Expanding or contracting the annuli gives area
errors $O(\rho\Delta/s+(\Delta/s)^2)$ per row. Telescoping the
product gives total error
$$
 O\left(r(CR/M)^{r-1}(\rho\Delta/s+(\Delta/s)^2)+M^{-4R}\right)
 \ll M^{-r}e^{-c_4m}
$$
for some $c_4>0$. Thus (11) holds on each of these conditional grids.

**Enforcing primitive inputs.** Write $B_I$ for the hit event.
The exact-order law conditions on none of the $E_p$ occurring,
over prime divisors $p$ of the orders. Its conditioning probability
is $\prod_p(1-p^{-2})\ge1/\zeta(2)$, with the product over these
primes. First sieve just $p\le M^\epsilon$. Expand
$\prod_p(1-1_{E_p})$ in increasing order of these primes, stopping
a branch when the product $D$ of its selected primes first exceeds
$M^\epsilon$. The stopped term, including any unexpanded factors,
has modulus at most $1_{E_D}$. Each stopped product is distinct,
since the last selected prime is its largest. All products considered
are at most $M^{2\epsilon}$.

Apply this expansion to the centered integrand $1_{B_I}-V_I$.
The unstopped terms cost at most
$O(M^{-r}e^{-c_4m}\sum_D D^{-2})$ by the conditional grid estimate.
The stopped terms cost at most
$$
 O\left(M^{-r}(R^r+1)\sum_{D>M^\epsilon}D^{-2}\right)
   \ll M^{-r}e^{-c_5m}
$$
for some $c_5>0$, using the sum of the two nonnegative terms
$1_{B_I}+V_I$ as a majorant. Imposing the rest of the primes
changes the centered integral by at most the same bound by a
union bound and the single-prime estimate, even if some orders
are arbitrarily large. Dividing by the conditioning probability
proves (11).

**Completion of (1).** The exceptional tuples of (10) contribute
exponentially little to the reference sum. This covers repeated
labels too. For a regular tuple in the shape range of (11) the
comparison follows by summing (11) over at most $M^r$ tuples.
In the remaining Haar cusp $s<M^{-\epsilon/2}$ the entire reference
sum is negligible by its $O(M^{-\epsilon})$ shape mass. The
actual terms still to bound are the exceptional tuples at all
shapes and any distinct tuples in this remaining cusp. For $k\ge1$
use §4, which counted **all** distinct tuples at that scale.
For $k=0$ the uniform bound in (3) is $\exp(o(m))M^{-r}$.
Use (10) for exceptional tuples and the shape mass for the
remaining cusp. All errors are exponentially small, as claimed.

## 7. Distributional consequences

For fixed $a<b/\log 2$, the [window and selection bounds](poisson-rates.md#1-results)
hold with $R=\lfloor a\log m\rfloor$ and $\xi+\eta<\kappa$
for positive bin parameters $\xi,\eta$. In fact summing (1)
over the lists of at most $\exp(\xi m/R)$ bins per coordinate
costs at most $\exp(\xi m)$, exactly as in the earlier proof.

For the first finitely many arrivals there is a useful refinement.
The $b=2$ proof applies uniformly on all shapes with $s\ge m^{-1}$.
Indeed $K_2/K_1=O(m^2)$ there, so charging the first frequency
list at $H$ in (3) costs only $\exp(O(r\log m))=\exp(o(m))$ extra.
The bound on $\log H$ for $b=2$ still holds and the small-$P$
nonseparated case remains impossible. These shapes satisfy the
cutoff of (11) eventually. Hence for bounded event probabilities
under Haar averaging we may first use the $b=2$ estimates here
and then allow $O(m^{-2})$ for the remaining shapes.

It follows that for any $\gamma<1$ and any fixed number of first
arrivals, the total variation error for their ordered labels is
$O_\gamma(m^{-\gamma})$, uniformly on compact families and under
Haar averaging. Choose $a<2/\log 2$ with $\gamma<a(\log 2)/2$
and use the selection error $O_d(R^{d+1}2^{-R/2})$ for $d$
arrivals. The conclusion includes their bins as in Theorem B
of the cited bounds with this $a$ and its admissible bin parameters.
The errors of the minimum law and the second-to-first ratio law
satisfy the same bound uniformly in the threshold.

## 8. Gross populations

Use the hypotheses of
[the whole-surface comparison](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
with $m=\omega(k)\to\infty$, $k\le p^\eta$, $\eta<1/3$ and
$\eta A<\delta$ in the **level** notation. For functions of named
labels use the independent uniform origin convention. The bounded
event conclusions in §7 for the first arrivals pass directly to
these populations, since the number of thresholds is $k^{o(1)}$
and the comparison saves a fixed power of $k$. Couple the binned
records as in [the selection proof](poisson-rates.md#6-selection-with-the-error-included)
to recover the minimum and ratio bounds.

For the factorial measures themselves, let $0<a<1/\log 2$
and strengthen the level condition to
$$
                      \eta(A+a\log 2)<\delta.                 \tag{12}
$$
Use the support-independent
[estimate (1) of the moving-level argument](poisson-level.md#1-result-and-external-input).
Then (1) holds on the arithmetic population as well, with possibly
a smaller $\kappa$. In particular $k=p^{o(1)}$ suffices for every
such fixed $a$.

Here are the transfer details. Take first $0\le w\le1$.
The factorial statistic has sup norm at most
$M^r\le k^{a\log 2+o(1)}$ since $k\ge m!$.
Smooth by the real kernel of the population comparison at radius
$\tau=M^{-1}$. Every squared distance changes by a factor between
$e^{-2\tau}$ and $e^{2\tau}$. Enlarge each interval to cover these
changes, or contract it to require membership for all such changes.
The new intervals have lengths differing by $O(R\tau)$ and lie
in $[0,2R]$. The proof of (1) applies to these intervals unchanged
up to absolute constants, by using $\rho=\sqrt{2R/(\pi M)}$.
The change in the reference expectation is bounded by
$O(r(2R)^r\tau)$, hence by $\exp(-(\log 2+o(1))m)$.

Let $h=s^{-2}$ be the height. For an upper bound on the unnormalized
retained integral first multiply the enlarged statistic by
$1_{h\le L}$ before smoothing. This majorizes the original statistic
on $h\le L e^{-2\tau}$ after smoothing. Compare to the Haar integral
and let $L\to\infty$, as in
[the all-label event](poisson-multiscale.md#9-all-labels-in-one-window).
The comparison error is
$$
 O(c_g p^{-\delta}k^A M^r\tau^{-j})
   \le k^{A+a\log 2-\delta/\eta+o(1)},
$$
where $j$ is the fixed derivative order in the level estimate.
This saves a fixed power of $k$ by (12). For the lower bound take
the contracted statistic with $L=M^2$. Its smoothing lies on
retained shapes by $\eta<1/3$ and $M=k^{o(1)}$. The loss from
$h>L$ on the Haar side is exponentially small by the cusp part
of the proof of (1), which bounded the actual positive statistic
there even with all weights one. The retained mass is
$1+O(M^{-2}+c_g p^{-\delta}k^A)$, so normalization preserves an
exponential saving because the integrals are bounded by
$\exp(o(m))$. Splitting the real and imaginary parts of the
weights into positive and negative parts gives the result.
Uniform divergence examples beyond
$1/\log 2$ are supplied by the [block of early arrivals](poisson-multiscale.md#10-divergence-under-the-original-level-condition).
