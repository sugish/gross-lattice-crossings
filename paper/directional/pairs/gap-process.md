# From several lattice deficits to counts of primes in several intervals

One observation gives the [law of an individual gap](gap-inversion.md)
when a limit exists. Several observations, at the separations below,
test whether a **union** of intervals is empty. This gives a criterion
for the joint Poisson prediction, including the dependence between
different windows.

## 1. A criterion using only the maxima

Let $p_n$ be the $n$th prime. Use the [unequal-minimum maximum](unequal.md)
$U(p)$ and put

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad \lambda=\sqrt{C/M},
 \quad \rho=7/19,\quad x_p=\lambda p^{1/8},\qquad
 V_p=\frac{26}7\frac{Cp^{3/4}-U(p)}{2M\lambda p^{5/8}\log x_p}.
$$

For each bounded interval $I=[l,r]$, $l\le r$, use

$$
 a_I=r-l,\qquad t_I=l+\frac7{26}(r-l),\qquad
 k_n(t)=n+\left\lfloor t(n\log n)^{7/8}/\lambda\right\rfloor.
$$

Ignore any undefined initial terms, which are finite in number for each
fixed list. Write $|A|$ for length, counting overlaps only once.

**Theorem.** The following two predictions are equivalent.

1. For a uniform real $u\in[2,X]$, and any finite list of disjoint
   bounded intervals $I_j$ in $\mathbb R$, the counts of primes in
   $u+I_j\log u$ converge jointly as $X\to\infty$ to independent
   Poisson variables of respective means $|I_j|$.
2. For $n$ uniform on $\{1,\ldots,N\}$ and every fixed finite list of
   bounded closed intervals $I_j$, possibly overlapping,

$$
 \lim_{N\to\infty}\Pr\bigl(V_{p_{k_n(t_{I_j})}}>a_{I_j}
                  \text{ for every }j\bigr)
   =\exp\!\left(-\left|\bigcup_j I_j\right|\right).
 \tag{1}
$$

For example the two tests for $[0,1]$ and $[1/2,3/2]$ both have
threshold one. Their predicted joint probability is $e^{-3/2}$.
The overlap matters. The equivalence does not prove either prediction.

For comparison, Leung, [Corollary 2.4](https://doi.org/10.1093/qmath/haae069)
([preprint, Corollary 2.1](https://arxiv.org/pdf/2407.05380#page=3))
gives the prime-count prediction for positive intervals, with integer
origins in $(X,2X]$ and scale $\log X$, under a uniform Hardy–Littlewood
hypothesis. A sufficient version for our application is uniformity
for each fixed tuple size and shifts up to $A\log X$ for every fixed $A$.
We specify this logarithmic range because the shifts in the
mixed moments grow on that scale. Section 4 explains the changes of sampling. The equivalence itself
uses no tuple hypothesis.

## 2. Moving the observation point

For a fixed real $t$, as $n\to\infty$ and $p=p_n$,

$$
 p_{k_n(t)}-p=(t/\lambda+o(1))p^{7/8}\log p,\qquad
 x_{p_{k_n(t)}}=x_p+(t+o(1))\log x_p .
 \tag{2}
$$

Indeed $n\log n\sim p$. For positive $t$ bracket $t/\lambda$ by
two fixed positive numbers and count primes in the corresponding
forward intervals of length a constant times $p^{7/8}\log p$.
[Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2)
applies uniformly, with exponent strictly between $17/30$ and $0.99$.
For negative $t$ use backward intervals and for zero there is no shift.
The second formula follows by differentiating $\lambda p^{1/8}$ and
using $\log x_p\sim(\log p)/8$.

The [additive error estimate in Section 5](delay-window.md#5-passing-from-windows-to-the-two-neighbors)
continues to hold at these shifted indices outside $o(N)$ initial
indices $n\le N$. For $t\ge0$ the map $n\mapsto k_n(t)$ is increasing
and injective, with endpoint $N+o(N)$. For $t<0$ the increments are
eventually zero or one, since the derivative of $(v\log v)^{7/8}$
tends to zero. The number of repetitions is $O_t(1+(N\log N)^{7/8})$.
Take the union of the exceptional sets for the finitely many shifts.

At a good shifted prime $p'=p_{k_n(t)}$,

$$
 V_{p'}=\frac{26}7\frac{D(x_{p'})}{\log x_{p'}}+o(1),\qquad
 D(y)=\min_{q\ {\rm prime}}\max(y-q,\rho(q-y)).
$$

The minimum is attained by a neighboring prime. The normalized
additive error is $O((p')^{-1/24}(\log p')^{1/2})$. Thus for $t=t_I$,
the test $V_{p'}>a_I$ asks whether the interval with the following
endpoints is free of primes,

$$
 x_{p'}-\frac7{26}a_I\log x_{p'},\qquad
 x_{p'}+\frac{19}{26}a_I\log x_{p'},
$$

with uncertainty of $o(\log x_p)$ at the ends. By (2) these endpoints
are $x_p+l\log x_p$ and $x_p+r\log x_p$ to that accuracy. More
precisely, outside the exceptional set the test agrees with emptiness
unless some prime lies within $\epsilon\log x_p$ of an endpoint, for
all sufficiently large $n$ at each fixed $\epsilon>0$. This includes
the case $a_I=0$.

## 3. Passing to a continuous origin and removing the weight

For $A$ a finite union of bounded intervals let $H_A(u)$ indicate that
$u+A\log u$ contains no primes. For $X=\lambda P^{1/8}$ we have

$$
 \frac1{\pi(P)}\sum_{p\le P}H_A(x_p)
 =\frac8{X^8}\int_2^X H_A(u)u^7\,du+o(1).
 \tag{3}
$$

Terms with $x_p<2$ may be omitted. To verify the formula use the
complement on $P/2<p\le P$. For each candidate prime $q\asymp X$
and each interval $[l,r]$ in $A$ the inequalities
$u+l\log u\le q\le u+r\log u$ select an interval of length
$O_A(\log X)$, since the endpoint maps have derivatives tending to one.
On the $p$ scale this length is $O_A(P^{7/8}\log P)$. Splitting
at every endpoint produces $O_A(X)$ disjoint pieces in the complement
of the void event. Each is inside a single original interval. Pieces
shorter than $P^{3/4}$ cost $O_A(XP^{3/4})=o(\pi(P))$ even counting
all integers. On the rest the short-interval theorem applies with
relative error $o(1)$ uniformly. Thus the prime count is given by
total length divided by $\log P$, up to $o(\pi(P))$.
Changing variable to $u$ and summing over any fixed number of dyadic
blocks gives (3) on those blocks. The relative contribution of the
remaining tail is $O(2^{-J})$ in the limit after $J$ blocks.

For a fixed interval $I$, write $N_I(u)$ for the number of primes
in $u+I\log u$. Then

$$
 X^{-1}\int_2^X N_I(u)\,du\longrightarrow |I|.
 \tag{4}
$$

Indeed the inverse of $u\mapsto u+s\log u$ at $q$ is
$q-s\log q+O_s((\log q)/q)$ for fixed $s$. Sum over $q$ and use
$\sum_{q\le X}\log q\sim X$. Truncation at the upper end affects
$O_I(\log X)$ summands of size $O_I(\log X)$ and the initial bounded
part is harmless. Equations (3) and (4) show that an endpoint strip of
width $2\epsilon$ in normalized coordinates costs $O(\epsilon)+o(1)$
under prime sampling, since $8u^7/X^8\le8/X$. Letting $\epsilon$
decrease to zero in Section 2 proves that the probability on the left
of (1), with $N=\pi(P)$, equals the right side of (3) for $A=\bigcup I_j$
up to $o(1)$.

For any bounded $H$ define $A_0(X)=\int_2^X H(u)\,du$ and
$B_0(X)=\int_2^X H(u)u^7\,du$. Integration by parts gives

$$
 B_0(X)=X^7 A_0(X)-7\int_2^X v^6 A_0(v)\,dv,\qquad
 A_0(X)=X^{-7} B_0(X)+7\int_2^X v^{-8} B_0(v)\,dv.
$$

Consequently $8B_0(X)/X^8$ has limit $b$ if and only if
$A_0(X)/X$ has limit $b$. All real cutoffs $X$ occur by allowing
real $P$, and every large integer $N$ occurs as $\pi(P)$.
This proves that (1) is equivalent to convergence of all the uniform
real-origin void probabilities to $e^{-|A|}$.

## 4. From empty sets to counts

The first prediction gives these void probabilities by partitioning
$A$ into disjoint intervals. Endpoints have probability zero for
large continuous origins. In the other direction divide each of the
disjoint intervals $I_j$ into $m$ equal cells, assigning endpoints
arbitrarily. For fixed $m$, inclusion and exclusion using the void
probabilities of unions gives convergence of all cell occupancies
to independent Bernoulli variables, with parameter
$1-e^{-|I_j|/m}$ for each cell of $I_j$.

Counting occupied cells misses multiple points. By (4) the limiting
expectation of the total number of missed points is

$$
 \sum_j\bigl(|I_j|-m(1-e^{-|I_j|/m})\bigr)=O(1/m).
$$

This bounds the limiting upper probability of any discrepancy.
As $m\to\infty$ the independent binomial sums tend to the asserted
independent Poisson variables. This finishes the proof.

For the comparison with Leung, on $X<u\le2X$ replace the origin by
$\lfloor u\rfloor$ and the scale by $\log X$. Rounding affects the uniform distribution of the origin only at
the two ends, by $O(1/X)$ in total variation relative to the integer
sample. Each endpoint moves by a bounded amount. Only $O(1)$ integer origins per prime can
notice the difference, hence a fraction $O(1/\log X)$ by the prime
number theorem. Translating all intervals by a common fixed constant
to put them in $(0,\infty)$ costs an integer translation of the origins
by $O(\log X)$ and another bounded endpoint adjustment. Finally a
limit over dyadic intervals gives the same initial-segment limit
by summing a fixed number of dyadic blocks and then sending their
number to infinity. The converse follows by subtraction.

[PrimeWindow.lean](../../../lean/GrossCrossings/Directional/PrimeWindow.lean)
checks the finite distance-to-interval equivalence, including the
shift $7/26$ and unions. A finite set containing both neighbors for
each observation suffices. The analytic transfer and the passage
from void probabilities to counts are paper arguments.
