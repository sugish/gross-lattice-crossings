# Three dimensions at logarithmic order. A uniform bound at every shape

We use the [zero-shift experiment](poisson-fixed-fraction.md#1-statement)
in dimension three. Let the orders be the first $m$ odd primes,
$M=2^{m-1}$, and $\kappa_3 u^3=x/M$ with $x>0$ fixed. At a fixed
unimodular lattice $\Lambda$, choose the nonzero torsion inputs
independently and uniformly. Let $Y$ count the sign labels modulo
simultaneous reversal whose sum has distance at most $u$ from zero.
All logarithms are natural unless a base is indicated.

## 1. Bound and its use in the cusp

**Proposition.** Write $L=\log m$. Along any sequence on which the
integer order $r$ satisfies
$$
       \frac{2^r}{mL}\longrightarrow C=2\lambda\in(0,\infty),
$$
put
$$
 f(y)=(1+y)\log(1+y)-y\log y,\qquad
 J(C)=\begin{cases}C& C\le1,\\1+\log C& C\ge1,\end{cases}
 \qquad \Gamma(C)=\max\{J(C),f(C/2)\}.
$$
Uniformly in $\Lambda$,
$$
 \mathbb E[(Y)_r\mid\Lambda]\le \mathbb E[Y^r\mid\Lambda]
 \le \exp\big((\Gamma(C)+o(1))m\big).                           \tag{1}
$$
The bound on the right is for the unnormalized moment, allowing
repeated labels. Both terms in $\Gamma(C)$ are strictly below
$2\log 2$ if $\lambda<2/e$. Indeed $J(4/e)=2\log 2$,
$f(1)=2\log 2$ and $2/e<1$. For $\lambda\ge2/e$ the larger
term is $1+\log C$, since $f(2/e)<2\log 2$ and
$d f(C/2)/dC=\tfrac12\log(1+2/C)<1/C$.

In particular, if $0<\eta<2/3$, the integral of this moment over
shapes whose shortest dual vector has length
$\ll M^{-2/3+\eta}$ is at most
$$
 \exp\big((\Gamma(C)-(2-3\eta)\log2+o(1))m\big).                \tag{2}
$$
This follows from Siegel's first moment applied to the dual lattice,
as in the [shape average](poisson-high-moments.md#5-shape-averaging).
For $\lambda<2/e$ one can take $\eta>0$ small enough for exponential
decay. The contribution from the other shapes requires a separate
estimate to prove Poisson asymptotics. No assertion about the
subexponential scale at $\lambda=2/e$ follows from (1).

The proof adapts the [interval cut for the plane](poisson-threshold.md)
to arbitrary fixed $C>0$. We give the count explicitly because the
order of the prime costs matters when almost all successive minima
are visible.

## 2. Reduction to a scalar count

Choose a basis $b_1,b_2,b_3$ of $\Lambda^*$ as in the
[fixed-lattice estimate](poisson-high-moments.md#2-frequencies-at-a-fixed-lattice),
with $b_1$ shortest and $\prod_i|b_i|\ll1$. Take $K_i$ to be the
largest power of two at most $1/(4u|b_i|)$, using one if this is
less than one, and **cap each $K_i$ at $M$**. We still have
$U=\prod K_i\gg_x M$, since either no cap was used or at least
one factor is $M$. Put $H=\max K_i\le M$. This cap also keeps the
logarithms of all thresholds below $m$ even at arbitrarily deep shapes.

Represent a tuple by a sign matrix with $r$ rows and $m$ columns
$c_v\in\{\pm1\}^r$. We sum over all matrices, an upper bound because
each tuple of labels occurs $2^r$ times. Order the primes $p_v$
**decreasingly**, permuting the columns accordingly. Put
$$
 \mathcal L_v=\{z\in\mathbb Z^r:\ c_w\cdot z=0\bmod p_w
                     \text{ for every }w\le v\}.
$$
Let $\lambda_i(v)$ be its successive minima in the sup norm,
$k=\#\{i:\lambda_i(m)\le H\}$, $j=r-k$, and
$X=\sum_{i\le k}\log\lambda_i(m)$. The $\lambda_i(v)$ are unrelated
to the limiting ratio $\lambda$.

For each matrix the probability of all hits is at most
$$
      \exp(O_x(r)) M^{-j}e^{-X}.                              \tag{3}
$$
Indeed, allowing the zero grid points costs at most
$\prod_p(1-p^{-3})^{-1}$. For each dual coordinate the scalar test
is bounded above by a constant times the Fejér kernel of order $K_i$
divided by $K_i$, since a hit has coordinate distance at most
$1/(4K_i)$ if $K_i>1$. The cap preserves this inequality. Expanding
the kernels leaves just the frequencies of $\mathcal L_m$ in each
box of radius $K_i$. The subdivision bound in the fixed-lattice
estimate gives for each direction at most
$4^r\prod_{\ell\le r}\min(K_i,\lambda_\ell(m))^{-1}$ after
normalization. A minimum greater than $H$ thus saves $U^{-1}$,
and every smaller one, including equality, saves at least its
reciprocal from a direction with cutoff $H$.

Since $M^{-j}=2^j 2^{-jm}$ and $r=O(L)$, it suffices to show
uniformly for $k,H$ that
$$
      \sum_{\text{matrices with this }k} 2^{-jm}e^{-X}
             \le\exp((\Gamma(C)+o(1))m).                      \tag{4}
$$
For $k=0$ this is immediate. For the rest of the proof we may take
a subsequence with $k/r\to\theta\in[0,1]$. An excess over (4) by
any fixed amount in the exponent per column would persist on such a
subsequence.

## 3. The cost on one interval

Take consecutive positions $s<v\le t$. Throughout this interval use
the original $k$. For $1\le i\le k$ round $\lambda_i(t)$ **up** to
a power of two $h_i$, and put
$$
 W_v(h)=\operatorname{span}_{\mathbb R}
       \big(\mathcal L_v\cap[-h,h]^r\big),\quad
 D_i=\dim W_s(h_i),\quad
 Y_i=\sum_{\ell\le i}\log\frac{\lambda_\ell(t)}{\lambda_\ell(s)},
 \qquad Y_0=0.
$$
Here $Y_i$ records growth of lengths. The subspaces decrease with
$v$ and increase with $h$, and $D_i\ge i$. A position $v$ is marked
at level $i$ if its congruence fails to annihilate
$\mathcal L_{v-1}\cap W_{v-1}(h_i)$. The marked levels form a suffix
of length $u_v$. If level $i$ is unmarked, the number of choices for
$c_v$ given the prefix is at most $2^{r-\dim W_{v-1}(h_i)}$.
In fact the lattice tested contains
$(\prod_{w<v}p_w)(\mathbb Z^r\cap W_{v-1}(h_i))$.
The integral lattice of a rational subspace is primitive, and
$p_v$ is coprime to the preceding product. Reduction therefore has
full rank on the span. Pivot coordinates are fixed by the other
signs since $p_v$ is odd.

Write $z_v=\log p_v$ and let $Q_i$ sum $z_v$ over the marks at
level $i$ on this interval. Then
$$
     Q_i\le Y_i+(D_i-i)(Y_i-Y_{i-1})+O(rL).                   \tag{5}
$$
To check the initial covolume lower bound, apply the same subdivision
estimate to $\mathcal L_s\cap W_s(h_i)$ in its $D_i$-dimensional
span. Its successive minima are the first $D_i$ ambient ones.
The box of radius $Z$ has at most
$(4Z)^{D_i}/\prod_{\ell\le D_i}\lambda_\ell(s)$ points for $Z$ large.
It contains a Euclidean cube in the span of side $2Z/\sqrt{D_i}$.
Taking $Z\to\infty$ and counting fundamental cells gives covolume
at least $(2\sqrt r)^{-D_i}\prod_{\ell\le D_i}\lambda_\ell(s)$.
While dimension stays constant, a mark multiplies this covolume
by $p_v$. At a drop of $e$ dimensions the old covolume is at most
the new one times $(\sqrt r h_i)^e$, by adjoining $e$ independent
old short vectors modulo the new span. There are at most $r$ drop
positions and their prime costs total $O(rL)$. At the end, use the
first $i$ minima and $h_i$ for all extra dimensions. Consequently
$$
    Q_i\le Y_i+\sum_{\ell=i+1}^{D_i}\log(h_i/\lambda_\ell(s))
                +O(rL).
$$
Use $\lambda_\ell(s)\ge\lambda_i(s)$ and $h_i<2\lambda_i(t)$
to obtain (5).

Solving (5) successively for lower bounds on $Y_i$ gives
$$
 \sum_{s<v\le t} z_v g(u_v)\le Y_k+O(rL),\qquad
 g(u)=1-\prod_{i=k-u+1}^k\frac{D_i-i}{D_i-i+1}.                \tag{6}
$$
Indeed, the coefficients of $Y_{i-1}$ and $Q_i$ are respectively
$(D_i-i)/(D_i-i+1)$ and its complement. Their iteration gives the
displayed weight on a marked suffix. The cumulative error remains
$O(rL)$ by the same convex combinations. Summing across a bounded
number of successive intervals makes the $Y_k$ telescope to $X$.

## 4. Branch bounds with the actual prime weights

Record the interval endpoints, rounded terminal minima and $D_i$
for each interval. With a bounded number of intervals the records
cost $\exp(o(m))$, as $r=O(L)$ and each rounded length takes $O(m)$
values. Only extensions of the prefix compatible with the record
are counted. By (6) the contribution to (4) is bounded up to
$\exp(o(m))$ by iterating the sums of branch weights
$2^{-j}\exp(-z_v g(u_v))$.

Put $A_v=2^r/p_v$, $g_0(0)=0$ and $g_0(u)=u/(j+u)$ for $u>0$.
As $D_i\le r$, we have $g(u)\ge g_0(u)$. For a fixed cut $u$,
the largest unmarked level is $i=k-u$, with zero meaning all levels
are marked. Its normalized branch sum is at most
$$
  2^u p_v^{-g_0(u)}
    \le A_v^{g_0(u)}\,2^{-u(k-u)/r}.                         \tag{7}
$$
For $u>0$ the exact saving exponent in the power of two is
$r g_0(u)-u=u(k-u)/(j+u)$. When $i>0$ there is a further factor
$2^{i-\dim W_{v-1}(h_i)}$ available. When $i=0$ we simply used
all $2^r$ columns.

With $y=(m+1-v)/m$ the prime number theorem gives
$A_v=C/y+o(1)$ uniformly on $y\ge\xi$ for any fixed $\xi>0$.
The sum of $\log^+ A_v=\max(0,\log A_v)$ on $y<\xi$, divided by
$m$, is $O_C(\xi(1+|\log\xi|))+o(1)$. For the smallest $\sqrt m$
primes use $O(L)$ per position and for the others use
$p_v\gg ymL$. If $\theta>0$, (7) sums over all $u$ to at most
$O_\theta(\max(1,A_v))$ by geometric summation at both ends.
Indeed $u(k-u)/r\ge(k/(2r))\min(u,k-u)$. The part with
$\min(u,k-u)>T$ costs $o_{T\to\infty}(1)\max(1,A_v)$ uniformly
for large $m$. Thus we can first work on $y\ge\xi$, then let
$\xi\downarrow0$.

## 5. Few visible minima

For $\theta=0$ we prove (4) with rate zero. Use one interval, so
$D_i=r$ and $g=g_0$. Set $q=k/r$ and $a=\lceil8\log_2 L\rceil$.
Call a position late at level $i$ if
$\dim W_{v-1}(h_i)<\dim W_m(h_i)+a$. For a set $I$ of levels let
$B$ be the union of the positions marked and late at some $i\in I$.
Then
$$
       |B|\ll (X+|I|a m)/L+m/L^4+O(r).                        \tag{8}
$$
Indeed let $t_i$ be the first prefix at which this dimension is
below its target, using $m$ if necessary. The spaces
$$
      W_m(h_k)+\sum_{i\in I}W_{\max(v,t_i)}(h_i)
$$
decrease to $W_m(h_k)$, which has dimension $k$ since $h_k\le H$.
They lose at most $|I|a$ dimensions in total, since every summand
contains its final space inside $W_m(h_k)$. They are spanned by
vectors of $\mathcal L_v$ of length at most $H$ in the sup norm.
At positions in $B$ a mark on the corresponding span is forced.
The covolume argument of §3, starting with covolume at least one,
therefore bounds the product of primes at marks without dimension
drop by $r^{k/2}e^X(\sqrt r H)^{|I|a}$. Discard at most $r$ drop
positions and at most $m/L^4$ primes below $m/L^4$. This proves (8).

If $k\le L/(\log L)^3$, retain every level in $I$. Otherwise retain
the first and last $T=\lceil 8q^{-1}\log_2(1/q)\rceil$ levels.
In the latter case $T=O((\log L)^4)$. Record $B$ and at each of its
positions the first late marked level in $I$. The final dimension at a recorded threshold $h_i$ is the number of
rounded lengths at most $h_i$, since $h_i\le H$ and the thresholds
are dyadic. Thus lateness can be read from the prefix and record.
The suffix property now reveals the status of every late retained level given the prefix.
This costs only $\exp(o(m))$. In the first case $X\le km$ and (8)
give $|B|\ll m/(\log L)^2$, with $O(\log L)$ bits per level name.
In the second case $|B|\ll qm+m(\log L)^5/L$ and each name costs
$O(1+\log(1/q))$ bits. Both location costs are $o(m)$ in the
logarithm by the binomial bound.

There is at most one possible cut whose largest unmarked level is
late and retained, or whose levels are all marked. The first case
requires the largest late unmarked retained level and the second
requires none. For early retained alternatives the extra factor
in (7) saves at least $2^{-a}$, and omitted alternatives together
cost at most $O(q^{-1}2^{-Tq/2})\max(1,A_v)^q$ when present.
Since $g_0\le q$, the total branch bound is
$(1+o(1))\max(1,A_v)^q$. Now $\sum_v\log^+A_v=O_C(m)$ and $q\to0$,
as required.

## 6. Splitting intervals by dimension

Suppose $\theta>0$. Prescribe a fixed number $N$ of levels $i$
and target dimensions $b_i$ which may depend on $r,k$. On an
interval as in §3 call a level low if $D_i<b_i$. It stays low on
every subinterval because the initial time increases and the terminal
threshold decreases, both weakly.

Fix $0<\delta<1$. If a prescribed level is not low but has prefix
dimension below $b_i$ on at least a $\delta$ fraction of positions,
split at the start of this suffix. Recompute all thresholds in
each child. The suffix gains a permanently low level. The prefix
has length at most $1-\delta$ times the parent length. After depth
$D>N$ the total length of intervals still needing splits is at most
$$
        m(1-\delta)^{D-N}\sum_{h=0}^N\binom Dh .
$$
Indeed at most $N$ suffix choices occur on a path. Choose $D$
large enough to leave at most $\delta m$ such positions and
declare them exceptional. On the other leaves at most $N\delta m$
more positions are exceptional. At every remaining position each
prescribed level is low or has prefix dimension at least its target.
Record the first position below each target on each leaf, if present.
The extra records still cost $\exp(o(m))$. By §4 the effect on the
log bound per position can be made arbitrarily small by first
restricting to $y\ge\xi$ and then taking $\delta$ small at fixed
$N,\xi$. The number of leaves is fixed before taking $m\to\infty$.

## 7. An intermediate fraction of visible minima

Let $0<\theta<1$. For fixed $\xi$, retain the cuts with largest
unmarked level $i\in[0,T]\cup[k-T,k]$, losing arbitrarily little
by §4 for large fixed $T$. Prescribe these levels except zero in
§6 with $b_i=i+K$ for a large fixed integer $K$. A retained
positive level that is not low costs the extra $2^{-K}$ in (7)
off exceptional positions.

Let $i_0$ be the largest low prescribed level, or zero if absent.
For $i<i_0$ the mark at $i_0$ is present. Its factor in the
product for $1-g(u)$ is at most $1-1/K$, while the corresponding
factor for $1-g_0(u)$ tends to one as $r-k\to\infty$. All other
factors can only decrease. Since $1-g_0(u)\ge1-k/r$, this improves
$g(u)$ by a fixed positive amount at fixed $K,\theta$ for large $m$.
The resulting factor $p_v^{-(g(u)-g_0(u))}$ tends uniformly to zero
on $y\ge\xi$. This leaves only $i=i_0$, with contribution at most
$\max(1,A_v)^{k/r}$. Letting the successive errors tend to zero
gives a log rate at most
$$
         \theta\int_0^1\log^+(C/y)\,dy=\theta J(C).
$$
Keeping the positive part is important when $C<1$.

## 8. Almost all minima visible

Let $\theta=1$. When $j=0$, every top level is marked, because a
sign column cannot annihilate the full span modulo its prime.
Then $g(u)=1$ for $u>0$, so the branch bound for their union is
$A_v$ and the rate is at most $1+\log C$.

For $j\ge1$ prescribe only level $k$ in §6 with target $r$.
The suffix child is always low and needs no further split. Thus
apart from exceptional positions we have an initial interval with
full prefix dimension followed by low intervals. On the initial
interval $u=0$ is impossible, because the full span contains all
coordinate vectors multiplied by the product of previous primes.
On low intervals $u=0$ costs at most one.

For $1\le u\le T$ fixed, the sharper saving $u(k-u)/(j+u)$ from
§4 tends to infinity since $j=o(r)$. Middle cuts cost arbitrarily
little for large fixed $T$. For $k-T\le u\le k$ bound their union
by the total of $2^r$ columns. Write $a=0$ initially and $a=1$ on
low intervals. Since $D_i\le D_k\le r-a$,
$g(u)\ge g_a(u)=u/(j-a+u)$ for $u>0$, and
$$
 z_v\big(g_a(k)-g_a(k-i)\big)
  =z_v\frac{(j-a)i}{(r-a)(r-a-i)}=o(1)
       \qquad(0\le i\le T).
$$
Here $z_v=O(r)$ and $j=o(r)$. Thus this union costs at most
$(1+o(1))(A_v/2^a)^{k/(r-a)}$. The two consecutive envelopes on
$y\ge\xi$ are therefore $C/y$ and $1+C/(2y)$, both bounded away
from zero. The tail and exceptional errors tend to zero by §§4,6.

As $y$ **decreases** in time, the upper bound for a switching
location $w\in[0,1]$ is
$$
   \int_w^1\log(C/y)\,dy+\int_0^w\log(1+C/(2y))\,dy.
$$
The derivative $\log(w/C+1/2)$ is increasing, so the maximum is
at an endpoint. These endpoints give $1+\log C$ and $f(C/2)$.
This proves (4) and hence (1).
