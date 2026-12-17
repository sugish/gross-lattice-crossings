# A finite one-sided test on rough factors

Use the [quadratic row model](strip-balanced-model.md) and
[the signed sum (1)](strip-least.md#1-the-test), replacing its
cutoff throughout by $\theta'=0.3759$. Put $x=2P$, $L=\log P$,
$\alpha=0.376$ and $\delta=\alpha-\theta'$. We use the maximal
Type I estimate [(1) here](strip-least-small.md) at $x^\alpha$.
In particular $B_P\sim2P/L$.

**Proposition.** Given any tolerance $\xi>0$, one can choose two
fixed constants $\epsilon,h>0$ and a finite list of rectangles
$(U_i,V_i)$ with signs and weights $\sigma_i\in\{-1/2,-1,1\}$
as specified below, such that for all sufficiently large $P$,

$$
 S \ \ge\ \sum_i\sigma_i D_i-\xi B_P,\qquad
 D_i=\sum_{u\in U_i}\sum_{v\in V_i} w_{uv}.                        \tag{1}
$$

The number of tests and the logarithmic endpoints are independent
of $P$. Thus a bound $\sum_i(-\sigma_i D_i)_+\le\lambda B_P$
suffices for $S\ge-(\lambda+\xi)B_P$. The signed total in (1)
itself is enough. We prove the reduction only. Cancellation in
these rectangles remains a separate question.

## 1. The rectangles

First fix $0<\epsilon\le\delta/100$ so that
[the small least primes](strip-least-small.md) contribute in
absolute value at most $\xi B_P/2$. Write $z=P^\epsilon$ and
$t_y=(\log y)/L$. In what follows every factor $u,v$ exceeds one
and is **rough**, meaning all of its prime factors exceed $z$.
Indeed the retained part of $S$ has $p=p(u)>z$ and $q=p(v)\ge p$,
where $p(y)$ denotes the least prime factor of $y$.
Conversely these roughness conditions impose no additional
restriction on that part. Any $n\le2P$ composed of such primes
has at most $2/\epsilon$ factors with multiplicities, and hence
at most $2^{2/\epsilon}$ divisors.

Fix $0<h<\delta/100$, to be made sufficiently small after fixing
$\epsilon$. Partition $(0,2]$ into intervals of length at most $h$,
using the grid of multiples of $h$ and cutting the last interval
at $2$. Take the intervals open on the left and closed on the right.
For each coordinate put it in its own interval. Use the following
tests, required **everywhere on the closed box** in the indicated
coordinates.

* For two primes take coordinates $(t_u,t_v)$ and require
  $t_u,t_v\ge\theta'+h$. The two sets consist of rough primes
  in the respective intervals. Use $\sigma_i=-1/2$.
* For squarefree composite $u$ take coordinates
  $(t_u,t_p,t_v,t_q)$ and require
  $$
   t_u,t_v\ge\theta'+h,\qquad
   t_u-t_p\le\theta',\qquad t_p\le t_q .                         \tag{2}
  $$
  Split the $u$ set by the two signs of $\mu(u)$ and use that
  sign for $\sigma_i$. The $v$ set consists of all rough integers
  in the indicated intervals for $(t_v,t_q)$.

In the second case no comparison between $u$ and $v$ is made.
Every box is a Cartesian product in the two integer variables.
The support of $w$ enforces $P<uv\le2P$. For large $P$,
$0<\theta'(t_{uv}-1)<h$, so (2) implies all the original
cuts in the composite case, including $u\le n^{1-\theta'}$
by $v\ge n^{\theta'}$.

In the prime case the original sum has $u=p>n^{\theta'}$,
$p(v)\ge p$, so $v$ must be prime since $3\theta'>1$.
It counts each unordered pair of distinct primes both above
$n^{\theta'}$ once, with the smaller one in the first position.
Squares have zero weight since both model sequences are supported
on $3\bmod4$. Thus we can replace this part by the two ordered
orientations with weight $-1/2$. The prime rectangles form an
inner approximation to this symmetric sum.

## 2. An upper bound for rough multiples

For $c=a$ or $b$ and a set $\mathcal D$ of odd positive integers,
put

$$
 F_c(\mathcal D)=
 \sum_{m\in\mathcal D}\ \sum_{j:\,p(j)>z} c_{mj},
$$

where $p(1)=+\infty$. Uniformly in $\mathcal D$ we have

$$
 F_c(\mathcal D)\ll_\epsilon \frac P L
          \sum_{m\in\mathcal D}\frac1m+o(P/L)                       \tag{3}
$$

if $\max\mathcal D\le P^{\theta'+4h}$ for $c=a$ or
$\max\mathcal D\le P^{0.70}$ for $c=b$. Here and below one
can omit empty sets.

Apply [the sieve estimate (3)](strip-least-small.md#1-the-sieve-estimate-used-here)
in $j$ with level $D=P^{\delta/4}$ and the first prime above
$z$ as strict cutoff. That prime is at most $2z$ for large $P$,
so the sieve parameter exceeds $20$. Even $j$ already have zero
weight. For odd $e\le D$ the main term for $e\mid j$ is
$P/(me)$ by the comparison progression calculation there, now
on the full support. The upper main term after sieving is
$O_\epsilon(P/(mL))$ by Mertens' theorem.

The comparison errors, each $O(P^{0.250125})$, total
$O(P^{0.250125+0.70+\delta/4})=o(P/L)$ even in the larger range.
For $a$, the additional signed errors occur at moduli
$me\le P^{\theta'+4h+\delta/4}<x^\alpha$. There are at most
$\tau(me)$ decompositions per modulus, so Type I gives $o(P/L)$.
This proves (3).

Two families have small harmonic mass.

1. For rough $m$ with $|t_m-\theta'|\le 3h$,
   $\sum_m 1/m\ll_\epsilon h$ for large $P$. On each dyadic
   block $(Y,2Y]$ the elementary upper sieve on odd integers with
   level $Y^{1/2}$ gives $O_\epsilon(Y/L)$ such integers, as in
   [the small-prime argument](strip-least-small.md#3-summing-the-exponential-gain).
   There are $O(hL+1)$ blocks.
2. For $m=pq$ with primes $p,q>z$, $m\le P^{0.70}$ and
   $|t_p-t_q|\le 2h$, we also have $\sum_m 1/m\ll_\epsilon h$.
   For each $p$ the reciprocal sum over the allowed $q$ is
   $O_\epsilon(h+1/L)$ by the prime counting upper bound on
   $O(hL+1)$ dyadic intervals. The reciprocal sum over
   $z<p\le P^{0.70}$ is $O_\epsilon(1)$. This includes $p=q$.

## 3. What can be lost at a boundary

Start with the retained rough sum, symmetrized on pairs of primes.
If an admissible term is missing from our boxes, at least one of
the following holds for large $P$,

$$
 |t_m-\theta'|\le 3h \quad(m=u,\ v,\ \text{or }u/p),
       \qquad\text{or}\qquad |t_p-t_q|\le 2h.                       \tag{4}
$$

The second alternative and $m=u/p$ are only needed for composite
$u$. Indeed the oscillation of a coordinate on a closed cell is
at most $h$, and that of a difference at most $2h$. The original
threshold $\theta't_n$ is between $\theta'$ and $\theta'+h$.

In the first alternative $m$ is a rough divisor of $n$ and the
quotient is rough. By (3) and family 1, the total cost on **both**
sequences is $O_\epsilon(hP/L)+o(P/L)$. This includes the
negatively weighted pairs of primes. Multiplicities cost only a
constant depending on $\epsilon$, since each $n$ has a bounded
number of ordered factorizations $uv=n$.

In the second alternative $p\mid u$, $q\mid v$, so $pq\mid n$
even when the least prime is repeated. For $\mu(u)=-1$ we cannot
discard the $a$ part of the weight $-a_n+b_n$. Here $u$ is a
squarefree composite with at least three prime factors, hence
$p^2\le u/p\le n^{\theta'}$. Consequently
$t_{pq}\le 2t_p+2h\le\theta'+3h$. Use (3) for $a$ in its
smaller range and family 2, discarding the favorable $b$ part.

For $\mu(u)=1$ we only need to bound the $b$ part of $a_n-b_n$.
Since $u\ge p^2$ and $v\ge q\ge p$, we have $p^3\le n$ and
$t_{pq}\le 2t_p+2h<0.70$. Now (3) for $b$ in its larger range
and family 2 apply. In both cases the rough quotient and bounded
multiplicity arguments still hold. In particular no Type I bound
for $a$ at level $P^{0.70}$ has been assumed.

The total possible loss at the boundaries is therefore
$O_\epsilon(hP/L)+o(P/L)$. Choose $h$ sufficiently small for this
to be at most $\xi B_P/2$ for all large $P$. Together with the
initial removal of small least primes this proves (1).
