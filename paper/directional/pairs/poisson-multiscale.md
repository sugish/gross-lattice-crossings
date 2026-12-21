# Logarithmically many moments and polynomial error for the first labels

The [one-threshold count](poisson-dual.md) pays for every exceptional
column as if it released every relation. We keep track of the lengths
at which the relations appear. A simultaneous divisibility test at
several lengths pays for a column only in the dimensions it can release.
The price is absorbed by a factor in the small-ball probability.

## 1. Result

Use the notation and hypotheses of
[the rate estimates](poisson-rates.md#1-results), with $M=2^{m-1}$
sign labels from $m$ independent points of pairwise coprime exact
orders $N_i\ge3$. The independent common shift has order dividing
two. Take either a fixed compact family of shapes or the full Haar
average. All logarithms in estimates are natural.

**Theorem.** Theorems A and B of the rate estimates hold for
$$
 c=10^{-5},\qquad R=\lfloor c\log m\rfloor,\qquad
 \xi,\eta>0,\qquad \xi+\eta<1/6 .
$$
In particular, for fixed $b$, the first $b$ labels in order of
arrival are within $O_{b,\gamma}(m^{-\gamma})$ in total variation
of independent uniform labels for every $0<\gamma<c(\log 2)/2$.
The same bound holds jointly with their arrival bins as in Theorem B.
It holds for the errors of the minimum distribution and the
second-to-first ratio distribution uniformly in the threshold.
Constants can depend on the compact family and the bin parameters.
The choice of $c$ leaves slack in the estimates.

By [the reduction to interval tests](poisson-dual.md#1-result)
it suffices to prove, for $1\le r\le R$, $I_a\subset[0,R]$
intervals and $|w|\le1$ deterministic on all ordered $r$-tuples,
$$
 \left|
 \mathbb E\sum_{\boldsymbol\sigma}^* w(\boldsymbol\sigma)
    \prod_a1_{I_a}(Z_{\sigma^a})
   -M^{-r}\prod_a|I_a|\sum_{\boldsymbol\sigma}w(\boldsymbol\sigma)
 \right|\le e^{-m/6}.                                      \tag{1}
$$
The star requires distinct labels. The reduction uses only
$R\to\infty$, $R^2=o(m)$ and the stated inequality for $\xi,\eta$.
All bounds below are for sufficiently large $m$.

## 2. A count at one threshold

An ordered tuple has columns $c_i\in\{\pm1\}^r$. Put
$$
 \mathcal L=\{z\in\mathbb Z^r:N_i\mid z^t c_i\ (1\le i\le m)\},
 \qquad V(h)=\operatorname{span}_{\mathbb R}
        (\mathcal L\cap[-h,h]^r).
$$
We recall the [sequential count](poisson-dual.md#4-counting-without-listing-the-possible-relation-spaces)
for any $h\ge1$. Read the columns in order at this threshold.
One may also omit a prescribed set of positions throughout this
count, in which case the lattice and its final dimension use just
the retained columns. Let $k(h)$ be the final dimension of $V(h)$.

Mark each dimension drop, each step of unchanged dimension with
nontrivial index on the current short span, and the possible even
order. At most
$$
 a(h)=r+1+\sqrt m+\frac{2r\log(h\sqrt r)}{\log m}
                                                               \tag{2}
$$
positions are marked. Indeed the nontrivial indices are pairwise
coprime and their product is at most $(h\sqrt r)^r$. To recall why,
the covolume of the current relation lattice on its short span
multiplies by the index at a constant dimension step. At a dimension
drop by $d$ the old covolume is at most the new one times
$(h\sqrt r)^d$, by adjoining $d$ old short vectors. The final
covolume is at most $(h\sqrt r)^{k(h)}$. There are at most
$\sqrt m$ nontrivial indices at most $\sqrt m$, and the rest cost
at least $\tfrac12\log m$ each in the logarithm of the product.

On an unmarked step the number of choices given the prefix is at
most $2^{r-k(h)}$. In fact the sign column annihilates the saturated
integral lattice of the prefix span modulo an odd prime dividing
the current order, because the previous orders are invertible there.
The current rank over that field equals the prefix dimension by
saturation. The injection onto free coordinates gives the bound.

## 3. Isolating the tuples requiring a finer bound

Keep the [good-tuple test](poisson-dual.md#2-fourier-estimates-for-a-list-of-rows)
at $h_*=M^4$ with at most $h_0=\lceil10 Rm/\log m\rceil$
violations allowed for an exceptional relation. Thus an exceptional
tuple has some nonzero integral $z$ with $\|z\|_\infty\le h_*$
annihilating all but at most $h_0$ columns modulo their respective
orders. Good tuples contribute at most $2^{-m}\exp(o(m))$ to
the error in (1). The same smoothing proof works here since
$\log(h_0!)=(10+o(1))Rm$, $R\log R=o(m)$, and the Fourier
box estimate there uses only these bounds and $R\ll\log m$.

There are at most
$$
  2^{(r-1)m}\exp(0.01m)                                      \tag{3}
$$
exceptional tuples. Omit the at most $h_0$ violating positions
and use (2) at $h_*$. The final dimension is at least one.
At most $17cm$ positions are omitted or marked in total, since
$h_0=(10c+o(1))m$ and $a(h_*)\le(8c\log 2+o(1))m$.
Recording their locations and which were omitted, then allowing
one extra bit at each, costs at most
$\sum_{a\le17cm}\binom ma4^a<\exp(0.01m)$. Every other step
has at most $2^{r-1}$ options. This proves (3), which bounds
all the reference terms of the exceptional tuples in (1) by
$\exp(-0.68m)$ for large $m$, including any repeated labels.

From here on we use **all** columns, including the violations.
In the actual sum only tuples of distinct labels need be considered.

## 4. The gain from the successive minima

Let $s$ be the shortest length of the area-one lattice, with reduced
basis $(s,0),(us,1/s)$, $|u|\le1/2$. Write
$\rho=\sqrt{R/(\pi M)}$, $s'=\max(s,\rho)$.
A hit forces both basis coordinates modulo one to have absolute
values at most $2\rho/s'$ and $\rho s'$ respectively. For $s<\rho$
the first condition is vacuous. Put
$$
 K_1=\max(1,\lfloor s'/(16\rho)\rfloor),\qquad
 K_2=\lfloor1/(8\rho s')\rfloor .
$$
Here $K_1\le K_2$ since $s^2\le2/\sqrt3$, and $K_1K_2\asymp\rho^{-2}$.
Round $K_2$ up to the next power of two $H$ allowing equality.
There are $O(m)$ choices of $H$, each with $\log H\le m$.

Write $V=V(H)$, $k=\dim V$, $j=r-k$. Let $\lambda_a$ be the
least $h$ with $\dim V(h)\ge a$, $1\le a\le k$, and set
$P=\prod_{a\le k}\lambda_a$. The empty product is one.
Uniformly over shapes in this range of $H$ the probability of all
the hits for this tuple is at most
$$
 \exp(o(m)) M^{-j}/P.                                        \tag{4}
$$

To prove this replace the exact-order inputs by uniform full grids
for an upper bound at cost $\prod_i N_i^2/J_2(N_i)\le\zeta(2)$.
For each scalar coordinate use
$$
 \left|K^{-1}\sum_{a=0}^{K-1}e^{2\pi i a x}\right|^2
$$
with the respective $K$. It is bounded below by an absolute positive
constant on the required interval, including when $K=1$. Each
Fourier coefficient is at most $1/K$, and only frequencies in
$\mathcal L$ survive for each of the two coordinate lists. There
are at most $(2K_1+1)^k$ choices for the first list by injective
coordinate projection on $V$.

For the second list there are at most $(4H)^k/P$ choices.
Indeed subdivide $\mathcal L\cap[-H,H]^r$ by classes modulo
$2^a\mathcal L$, starting with $a=0$. Within one such class,
differences from a representative divided by $2^a$ lie in
$\mathcal L$ with norm at most $2H/2^a$. At the first subdivision
they span dimension at most $k$ since both original vectors are
in $V$. At each $a\ge1$ their span has dimension at most
$\#\{i:\lambda_i\le2H/2^a\}$. The subgroup they generate thus has
at most two choices per dimension after reduction modulo
$2\mathcal L$. Multiplication of these branching bounds gives
at most $2^k\prod_{i\le k}(2H/\lambda_i)$ leaves. The classes
eventually separate all elements. Inserting the frequency counts
bounds the probability by
$C^r(K_1K_2)^{-j}/P$, proving (4).
When $k=0$, (3) and (4) already suffice for the exceptional tuples.

## 5. Encoding at several lengths

Fix $H$ and $k\ge1$. Use the thresholds
$$
 h_\ell=\min(H,\exp(2^\ell)),\qquad 0\le\ell\le L,\qquad
 L=\lceil\log_2\log H\rceil .
$$
Record the final dimensions $k_\ell=\dim V(h_\ell)$, writing
$k_{-1}=0$, and the marked sets $B_\ell$ of (2) at each threshold.
Define
$$
 P_0=\prod_{\ell=1}^L h_{\ell-1}^{k_\ell-k_{\ell-1}}\le P.
$$
The bound (2) gives $|B_\ell|\le 2c\log h_\ell+2\sqrt m$.
Given the record, a column at step $i$ has at most
$2^{r-\max_{\ell:i\notin B_\ell}k_\ell}$ choices, using zero
for the empty maximum. Relative to $j$ free bits, the loss at
this step is at most
$\sum_{\ell:i\in B_\ell}(k_\ell-k_{\ell-1})$, since every increment
above the maximum must be marked. The total loss in bits is at most
$$
 \sum_\ell (k_\ell-k_{\ell-1})|B_\ell|
 \le 4c\log P_0+o(m).                                        \tag{5}
$$
Indeed $\log h_\ell\le2\log h_{\ell-1}$ for $\ell\ge1$ and
$r\sqrt m=o(m)$. Thus the count pays at most
$P_0^{4c\log 2}\exp(o(m))$ for all the released bits. The
probability estimate (4) saves at least $P_0$.

We also use the separated case of
[the pivot-minor count](poisson-dual.md#the-other-columns).
When no two coordinate functions agree up to sign on $V^\perp$,
one gains an extra factor $3/4$ at an unmarked step for $H$,
apart from at most $7cm$ additional positions. Indeed before
the prefix dimension reaches $k$ one already saves a factor
$1/2$. After reaching $k$ the relation space is final.
Choose $k$ independent rows of length at most $H$ in sup norm,
using the prefix lattice. They specify an equation for a pivot
coordinate by an invertible minor. Outside primes dividing a
nonzero integer of absolute value at most $2(H\sqrt r)^{3r}$,
either no sign choices are possible or two free coefficients
are nonzero modulo the prime. In the latter case, fixing the
remaining signs, the square of the pivot expression cannot equal
one on all four sign pairs, by its nonzero alternating sum.
The bound on the number of additional positions follows by
splitting the distinct prime divisors at $\sqrt m$ as in (2).
Record those positions as well.

Here are the record costs. There are only $\exp(o(m))$ choices
for the dimensions. For $f(u)=u\log(e/u)$ and $a\le m/2$,
$\sum_{b\le a}\binom mb\le\exp(mf(a/m))$ with $f(0)=0$.
Since $|B_\ell|/m\le 4c\,2^{-(L-\ell)}+2/\sqrt m$, the logarithm
of the total number of records divided by $m$ is at most
$$
  8c\big(\log(e/(4c))+\log 2\big)+f(7c)+o(1)<0.01 .
$$
This uses $f(u+v)\le f(u)+f(v)$ in the indicated range and
$L=O(\log m)$. The marked sets can depend on the completed tuple.
For a fixed record every bound on the branching at a step uses
only the prefix, recorded dimensions and marked positions. When
the separated estimate is used the pivot can be fixed from the
first prefix of dimension $k$ and kept thereafter.

## 6. Summation and the cusp

For each record the number of tuples under consideration is at
most
$$
  2^{jm}P_0^{4c\log 2}\exp(o(m)).
$$
In the separated case multiply this by $(3/4)^{(1-10c)m}$ by §5.
After (4) and summing records, the total of the separated terms
is at most
$\exp((0.01-(1-10c)\log(4/3)+o(1))m)$, using
$2^{jm}M^{-j}=2^j=\exp(o(m))$.

For the other tuples with $P\ge\exp(0.22m)$ we get at most
$\exp((0.01-0.22(1-4c\log 2)+o(1))m)$ directly from (4) and
(5). If $P<\exp(0.22m)$ and separation fails, $V$ contains
$a=e_l\pm e_n$ for two different indices. Choose independent rows
in $\mathcal L$ successively with lengths $\lambda_i$ in sup norm.
A nonzero maximal minor $\Delta$ of this row matrix satisfies
$|\Delta|\le r^{k/2}P$. Cramer's rule gives $\Delta a\in\mathcal L$.
The corresponding sum or difference of the two outputs is killed
by $\Delta$, since $2t=0$. It is nonzero because the two sign
rows are distinct up to sign, and a nonzero coefficient $\pm2$
survives at an input of exact order at least three, independently
of the other prime-to-it orders. Its distance from zero is at
least $s/|\Delta|$, whereas a hit requires distance at most
$2\rho$. Thus these tuples occur only for
$$
  s\le 2\rho\,r^{k/2}\exp(0.22m).
$$
Such shapes are eventually absent on every fixed compact family
and have Haar mass $\le\exp((0.44-\log 2+o(1))m)$.
The uniform bound (4) still applies there. After summing records
their contribution is at most
$\exp((0.01+0.44-\log 2+o(1))m)$.

The $O(m)$ possible $H$ and the dimension choices cost only
$\exp(o(m))$. All three exponents are strictly below $-1/6$.
Together with §3 and the case $k=0$ this proves (1), and hence
the theorem.

## 7. Application to a moving level

Assume the [whole-surface comparison](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
for the stated Gross population, including its external input,
with $m\to\infty$, $k\le p^\eta$, $\eta<1/3$ and $\eta A<\delta$
in the **level** notation. Choose an independent uniform reference
label for tests of named labels. For the binned window or the first
$b$ binned arrivals each event is a test bounded by one, using the
label order and at most $1+\exp(\xi m/R)=k^{o(1)}$ thresholds.
The comparison error is smaller than every fixed power of $M^{-1}$.
Consequently the polynomial error for the first labels and their
arrival bins holds also for these arithmetic populations. Coupling
the bins as in [the selection proof](poisson-rates.md#6-selection-with-the-error-included)
gives the unbinned minimum and ratio conclusions. This application
transfers bounded event probabilities and requires no bound at a
moving level for the growing factorial moments themselves.

## 8. Why the logarithmic order is necessary

**Proposition.** Let $N_i$ be the first $m$ odd primes, and let
$Y$ count labels with $Z_\sigma\le1$. For fixed $a>2/\log 2$
and $r=\lceil a\log m\rceil$, the factorial moment
$\mathbb E(Y)_r$ tends to infinity, although the Poisson value is
one. This holds on every fixed compact family and for the Haar
average, with any permitted common shift. Thus the order $\log m$
for the number of uniformly controlled factorial moments is sharp.
The constant in §1 is not asserted to be optimal.

Reduce first to a fixed compact set of shapes of positive Haar
measure when averaging. Given the shape and shift $t$, choose a
primitive vector $e$ of bounded length with $t$ on the circle
$\mathbb R e/\mathbb Z e$. In a reduced basis one can take either
basis vector or their sum. The event that **all** inputs lie on
that circle has probability
$$
 \prod_{i=1}^m\frac{N_i-1}{N_i^2-1}
 =\exp(-(1+o(1))m\log m).
$$
Indeed $i+1\le N_i\ll i\log(2i)$. The upper bound follows already
from $4^n/(2n+1)\le\binom{2n}n\le(2n)^{\pi(2n)}$, since the
exponent of any prime $p$ in the binomial is at most
$\lfloor\log_p(2n)\rfloor$.

Conditionally, every signed sum before translation is uniform on
the reduced residues with denominator $Q=\prod_i N_i$ on this
circle. The translated point hits the target whenever the circle
parameter is within $1/(\|e\|\sqrt{\pi M})$ of zero modulo one.
This has conditional probability $\gg M^{-1/2}$, because inclusion
and exclusion for a translated interval costs only
$O(2^m/\varphi(Q))$ in probability and $\varphi(Q)\ge m!$.
Consequently the conditional mean of $Y$ is $\gg\sqrt M$.
By $(Y)_r\ge(Y-r+1)_+^r$ and Jensen's inequality,
$$
 \mathbb E(Y)_r
 \ge \exp\left((a(\log 2)/2-1+o(1))m\log m\right),
$$
which proves the proposition.

This obstruction also holds in the [iterated Gross limit](poisson-planes.md#1-sample-and-result)
with $g=1$ and $k=Q$. For each fixed $m$ the statistic is bounded
and the limiting probability of any $Z_\sigma=1$ is zero. Indeed,
for each lift with rational nonzero coefficient pair $(u,v)$ the
level set $(u+vx)^2/y+v^2y=1/(\pi M)$ has area zero in modular
coordinates, and there are countably many lifts. Fixed-level weak
convergence therefore transfers the moment as $p\to\infty$. Taking
$m\to\infty$ gives divergence, also along a diagonal choice of
sufficiently large primes $p=p(m)$. The next section treats a
different mechanism that also gives a simultaneous limit.

## 9. All labels in one window

For Haar shapes there is an earlier obstruction. Continue to take
the first $m$ odd primes and $k=Q=\prod_i N_i$. Use either zero
shift and $N=k$, or an independent uniform nonzero point of order two
and $N=2k$. For fixed $x>0$ let $A_x$ denote the event that **every**
one of the $M$ labels has $Z_\sigma\le x$.

**Theorem.** For Haar shapes,
$$
 \Pr(A_x)\sim \frac{12x}{\pi^2 M}\frac{\varphi(N)}{J_2(N)}.
                                                               \tag{6}
$$
The same asymptotic holds for the moving Gross populations of §7,
using $N=2k$ for $g=1$ or $N=k$ for the available $g=4$ row, under
the strengthened level conditions
$$
  k\le p^\eta,\qquad \eta<1/3,\qquad \eta(A+1)<\delta             \tag{7}
$$
with the support-independent estimate
[(1) of the moving-level argument](poisson-level.md#1-result-and-external-input).
For each of these populations $\mathbb E(Y)_r$ diverges already for
$r=\lceil a\log m\rceil$ with fixed $a>1/\log 2$.

**Proof for Haar shapes.** Put $u=\sqrt{x/(\pi M)}$, and take the
reduced basis with first length $s$. Considering all sign vectors
gives the same event since $2t=0$. Changing one sign shows that
every $2U_i$ has distance at most $2u$ from zero. A nonzero second
basis coordinate modulo one for $2U_i$ would force distance at least
$1/(s N_i)>2u$ for large $m$, since $s$ is absolutely bounded and
$N_i\ll m\log(2m)$. Thus each $U_i$ is on the first coordinate
circle, by oddness. So is $t$, since otherwise all points have
distance at least $1/(2s)$. The probability of this alignment
conditional on shape is
$$
 \prod_i (N_i+1)^{-1}
 \times\begin{cases}1&N=k,\\1/3&N=2k,\end{cases}
 =\varphi(N)/J_2(N).
$$
Given alignment, the first coordinates of the $U_i$ are independent
uniform nonzero residues divided by their denominators.

For $s\le2u$ alignment suffices. For $s>6u$ the input of order
three makes $A_x$ impossible, since its double has distance $s/3$.
Fix $0<\epsilon<1$. On $(2+\epsilon)u<s\le6u$, every arrival
parameter along the circle must belong to an arc of length
$2u/s\le2/(2+\epsilon)$. In particular the points obtained from
the all-positive sum by changing one sign must belong to this arc.
After subtraction of the common sum the $m$ independent parameters
$-2U_i$ must therefore belong to **some** common arc of that length.
Cover this family by finitely many slightly longer arcs of length
strictly less than one, with the cover depending only on $\epsilon$.
For any such arc and all large $i$, the probability for its $i$th
parameter is bounded away from one by uniform grid counting.
The conditional probability is $O_\epsilon(e^{-c_\epsilon m})$.

Now $\Pr(s\le y)=3y^2/\pi$ for $0<y\le1$. The preceding bounds
sandwich the ratio of $\Pr(A_x)$ to the alignment probability between
$12u^2/\pi$ and
$3(2+\epsilon)^2u^2/\pi+O_\epsilon(u^2e^{-c_\epsilon m})$.
Letting $\epsilon$ decrease to zero proves (6).

**Transfer at this probability scale.** Use $\mu^*,\nu^*$ and the
smoothing $S_\epsilon$ of the
[population comparison](poisson-level.md#population-and-truncation),
before conditioning $\nu^*$ on retention. Write $h=s^{-2}$ for
height. For $0<\epsilon<0.1$ and $L>1$, the function
$S_\epsilon 1_{\{h\le L\}\cap A_{x e^{2\epsilon}}}$ majorizes
$1_{\{h\le L e^{-2\epsilon}\}\cap A_x}$.
The smoothing has compact support, unchanged finite invariance and
derivative cost $O_j(\epsilon^{-j})$ independently of $L$.
The real group changes all squared distances by factors between
$e^{-2\epsilon}$ and $e^{2\epsilon}$. Applying the cited estimate,
using real invariance of $\mu^*$ and then letting $L\to\infty$ gives
$$
 \nu^*(A_x)\le\mu^*(A_{x e^{2\epsilon}})
               +O_\epsilon(c_g p^{-\delta}k^A).
$$
For the retained lower bound take $L=M^2$ and smooth the indicator
of $\{h\le L\}\cap A_{x e^{-2\epsilon}}$. Its support lies in
$A_x$ and consists entirely of retained shapes since
$4e^{2\epsilon}L<\sqrt p/k^{3/2}$ eventually by (7) and
$M=k^{o(1)}$. Its Haar integral equals
$\mu^*(A_{x e^{-2\epsilon}})+O(\varphi(N)/(LJ_2(N)))$,
by the necessary alignment and the height tail.

The retention probability tends to one by the population comparison.
The main scale in (6) is $k^{-1+o(1)}$, since
$\log k=(1+o(1))m\log m$ and $J_2(N)/\varphi(N)$ is the product
of the factors $p'+1$ over prime divisors $p'$ of this squarefree
$N$. By (7) both comparison errors are negligible relative to
that scale. Take $m\to\infty$ first and then $\epsilon\downarrow0$.
This proves the arithmetic assertion. Finally on $A_1$ there are
$M$ hits, so
$$
 \mathbb E(Y)_r\ge(M)_r\Pr(A_1)
   =\exp((a\log 2-1+o(1))m\log m).
$$
This gives the claimed obstruction. It is consistent with convergence
in total variation of the first finitely many labels.

## 10. Divergence under the original level condition

Keep $k$ equal to the product of the first $m$ odd primes.
The divergence for $a>1/\log 2$ in §9 holds for both Gross rows
whenever available under just $\eta A<\delta$, $\eta<1/3$,
$k\le p^\eta$, with the same support-independent estimate. We
require only a block of early arrivals for this conclusion.

Put $n=\lfloor m/\sqrt{\log m}\rfloor$ and $u=1/\sqrt{\pi M}$.
Consider the function $F$ given by the product of the following
three factors.

* The indicator of $u/4\le s\le u/2$.
* The indicator that the first $n$ odd prime components of the mark
  lie on the shortest circle, unique on this support.
* The fraction of the $M$ labels at distance at most $u/16$ from zero.

The second factor is invariant under the sign choices. The third
averages over the possible reference labels. This function is
bounded by one and has the required finite invariance since the
mark and its components are determined at level $4k$.

Under $\mu^*$ the first factor has probability $\asymp u^2$, and
the second has conditional probability $\prod_{i\le n}(N_i+1)^{-1}$.
For any label, condition on the first $n$ components. The remaining
sum, including the two-torsion component if present, is uniform of
exact order $D=N/\prod_{i\le n}N_i=k^{1-o(1)}$. A disk of radius
$u/16$ lies below the injectivity radius. For any translate its
probability is $\gg u^2$. Indeed take a Lipschitz minorant supported
on that disk, equal to one on the concentric disk of half the radius.
The discrepancy estimate of [the cusp argument](poisson-rates.md#2-controlling-the-cusp)
costs $O((1+\log D)/(usD))=o(u^2)$. Consequently
$$
 \mu^*(F)\gg u^4\prod_{i\le n}(N_i+1)^{-1}
       =\exp(-(1+o(1))n\log m)=k^{-o(1)} .
$$

Smooth $F$ by $S_\epsilon$ for fixed $0<\epsilon<0.1$. Its support
is retained and the comparison error $O_\epsilon(c_g p^{-\delta}k^A)$
is negligible compared with the preceding bound. Whenever the
smoothed function is positive, a nearby configuration counted by
$F$ has at least one label in the small disk. Flipping any subset
of the first $n$ signs changes this point by at most $s/2$ there.
All $2^n$ labels are distinct modulo global sign because at least
one sign remains fixed. After undoing the deformation these points
are within $e^\epsilon(u/16+u/4)<u$ of zero. Since the smoothed
function is at most one, this proves
$$
 \mathbb E_{\rm arith}(Y)_r
 \ \ge\ (2^n)_r\,\exp(-(1+o(1))n\log m)
 \ =\ \exp((a\log 2-1+o(1))n\log m).
$$
This proves divergence throughout the stated range. The exact
probability (6) for all $M$ labels still uses (7).
