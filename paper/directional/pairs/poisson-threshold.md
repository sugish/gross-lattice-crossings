# A constant threshold for whole-surface factorial moments

The transition involves an entropy integral. A cluster supported by
only some of the input circles gives the
[lower bound](poisson-second-order.md). We prove the matching strict
upper criterion by counting short congruence relations on consecutive
blocks of columns.

## 1. Statement

Use the [interval-test notation](poisson-subcritical.md#1-result),
including the full Haar average over shapes, $m$ pairwise coprime
input orders $N_v\ge3$, $M=2^{m-1}$, and an independent common shift
of order dividing two given the shape. Put
$$
 L=\log m,\qquad f(d)=(1+d)\log(1+d)-d\log d .
$$
Let $d_*$ be the unique positive solution of $f(d_*)=\log 2$.
Fix $0<d<d_*$, set $C=2d$, and put
$$
 R=\left\lfloor\frac{L+\log L+\log C}{\log 2}\right\rfloor .
$$

**Theorem.** For some $\kappa>0$ depending on $d$, uniformly for
$1\le r\le R$, intervals $I_h\subset[0,R]$ and deterministic
$|w|\le1$,
$$
 \left|\mathbb E\sum_{\boldsymbol\sigma}^* w(\boldsymbol\sigma)
           \prod_{h=1}^r 1_{I_h}(Z_{\sigma^h})
   -M^{-r}\prod_{h=1}^r|I_h|\sum_{\boldsymbol\sigma}w(\boldsymbol\sigma)
 \right|\le e^{-\kappa m}                                      \tag{1}
$$
for large $m$. The first sum uses distinct labels, the second
all ordered tuples including repetitions. Section 8 gives the
corresponding statement for Gross planes.

Thus for integer orders $r_m$ the unit-window factorial moment
converges uniformly to one when
$\limsup 2^{r_m-1}/(m\log m)<d_*$. When the liminf is greater
than $d_*$, the [partial alignment example](poisson-second-order.md#1-statement)
gives divergence for $r_m=O(\log m)$. This is a uniform threshold
over input orders and shifts. At the limiting ratio itself [both behaviors occur](#9-the-limiting-ratio-alone-does-not-determine-the-answer)
along subsequences. The ratio formulation keeps integer rounding visible.
The [critical-window law](poisson-fiber-law.md) determines the
unit-window factorial moment for every sequence at the limiting ratio.

For comparison, [Ma and Tang, §3.3](https://arxiv.org/pdf/2602.05768#page=8)
compare growing factorial moments of random subset sums in a prime field
with Poisson moments for one or two targets. Here the inputs have
distinct coprime orders, the tests involve signed labels, and averaging
over the cusp determines the threshold.

## 2. Reduction to the deepest part of the cusp

Use the [shape notation and bound](poisson-subcritical.md#2-reduction-to-a-uniform-upper-bound).
For a sign matrix let $\lambda_i$ be the sup norm successive minima
of the relation lattice $\mathcal L$, $H$ its upper frequency
cutoff, $k$ the number of $\lambda_i\le H$, $j=r-k$, and
$X=\sum_{i\le k}\log\lambda_i$. The probability of the hits at
this shape is at most
$$
                   M^{-j}\exp(-X+o(m)).                      \tag{2}
$$
We can take $r\ge R/2$, since the
[leading-order theorem](poisson-critical.md#1-statement) covers
smaller $r$ with $a=3/(4\log 2)$ and any fixed multiple of its
interval range. Three times that range suffices even after the
enlargement in §8, and the proof changes only by constant factors
in the radii and $\exp(o(m))$ factors in the error bounds.
We shall prove the following bound with some $\Gamma<\log 2$:
$$
 \sum_{\text{matrices of given }k} 2^{-jm} e^{-X}
            \le \exp((\Gamma+o(1))m).                        \tag{3}
$$
Here $H$ is fixed, repeated rows are allowed and even the first
column is unrestricted. The case $k=0$ follows immediately.

To see that (3) suffices, choose $0<\eta_0<1/8$ with
$\Gamma<(1-2\eta_0)\log 2$. Shapes with shortest length
$s<M^{-1/2+\eta_0}$ have Haar mass $O(M^{-1+2\eta_0})$.
Their entire contribution is exponentially small by (2), (3)
and $2^{jm}/M^j=2^j=\exp(o(m))$. The reference sum costs
at most $R^r=\exp(o(m))$ per shape.

On the remaining shapes the first frequency cutoff $K_1$ satisfies
$K_1\ge M^{\eta_0/2}$ and $H\le M^{1-\eta_0/2}$ eventually.
Hence $\min(\lambda_i,K_1)\ge\lambda_i^{\eta_0/2}$ for $i\le k$.
Exactly as in [the interpolation argument](poisson-subcritical.md#2-reduction-to-a-uniform-upper-bound),
one can use the [leading-order proof](poisson-critical.md) with
$b=1+\eta_0/2$ and $1/\log 2<a<b/\log 2$. Its two required
inputs hold, namely the gain $\exp(-bX)$ and
$\log H\le(\log 2)m/b$. The small-product nonseparated case
there still gives exponentially small Haar mass. As there, apply
the regular-tuple sieve only above its own cutoff
$s\ge M^{-\epsilon/2}$. Below that cutoff the terms with $k=0$
are bounded by (2) and the small Haar mass, and all terms with
$k\ge1$ have already been handled by its prefix count and
nonseparation argument. This proves the reduction.

## 3. A count on an arbitrary time interval

Permute the input columns into order of **decreasing** least prime
factor $p_v$ of $N_v$. The first-column convention was dropped
in (3), so this permutation is harmless. Set
$$
 z_v=\min(\log p_v,\log(mL)),\qquad A_v=CmL e^{-z_v}.
$$
Write $\mathcal L_v$ for the lattice of solutions to the first
$v$ congruences, and let $\lambda_i(v)$ be its successive minima.
Let $W_v(h)$ be the span of vectors in $\mathcal L_v$ of sup
norm at most $h$. These spans decrease with time $v$.

Consider an interval of steps $s_0<v\le t_0$ and keep the original
$k$ throughout. For $1\le i\le k$, take $h_i$ equal to
$\lambda_i(t_0)$ rounded up to a power of two and put
$$
 D_i=\dim W_{s_0}(h_i),\qquad
 Y_i=\sum_{\ell\le i}\log\frac{\lambda_\ell(t_0)}{\lambda_\ell(s_0)},
 \qquad Y_0=0 .
$$
In particular $i\le D_i\le r$. Mark a position at level $i$
by the rule of [the cut count](poisson-subcritical.md#3-the-cost-of-a-cut-in-the-list-of-lengths),
using these $h_i$. The new congruence must fail to annihilate
$\mathcal L_{v-1}\cap W_{v-1}(h_i)$, or the order must be even.
Marks at a given position form a suffix of the levels. Let $u_v$
be its length and $Q_i$ the sum of $z_v$ at the positions marked
at level $i$ in this interval. At any unmarked level the number
of possible columns given the prefix is at most
$2^{r-\dim W_{v-1}(h_i)}$.

**Interval inequality.** We have
$$
 Q_i\le Y_i+(D_i-i)(Y_i-Y_{i-1})+O(rL).                      \tag{4}
$$
For the initial covolume on the short span the lower bound is
$(2\sqrt r)^{-D_i}\prod_{\ell\le D_i}\lambda_\ell(s_0)$.
Indeed, subdivision modulo successive powers of two gives at
most $(4Z)^{D_i}/\prod_{\ell\le D_i}\lambda_\ell(s_0)$
points of that lattice in a box of radius $Z\to\infty$.
The inscribed Euclidean ball on the span contains a cube of
side $2Z/\sqrt{D_i}$, so counting fundamental cells gives the
bound. The successive lengths used in this span are the first
$D_i$ ambient ones, since the defining short vectors belong to it.

At the end, use the first $i$ successive lengths and bound any
further lengths in the span by $h_i$. Each dimension lost costs
a further $h_i\sqrt r$ in the covolume estimate. At unchanged
dimension each marked index is at least $p_v$, apart from the
possible even order. Dimension drops and that order cost $O(rL)$.
The resulting upper bound on $Q_i$ is
$$
 Y_i+\sum_{\ell=i+1}^{D_i}\log(h_i/\lambda_\ell(s_0))+O(rL).
$$
Since $\lambda_\ell(s_0)\ge\lambda_i(s_0)$ for $\ell>i$ this
implies (4).

Define the weight exponent for a cut of length $u$ by
$$
 g(u)=1-\prod_{i=k-u+1}^k\frac{D_i-i}{D_i-i+1}.
$$
Solving (4) successively for the lower bound on $Y_i$ shows
$$
              \sum_{s_0<v\le t_0}z_v g(u_v)\le Y_k+O(rL).      \tag{5}
$$
In fact at each step the coefficient retained from $Y_{i-1}$ is
$(D_i-i)/(D_i-i+1)$, with the complementary coefficient given
to $Q_i$. The sum of coefficients over a marked suffix is $g(u)$.
Consequently (5) telescopes over any bounded number of intervals,
with total right side $X+o(m)$ since $\lambda_i(0)=1$.

## 4. Weighted branches

Use weight $\exp(-z_v g(u_v))$ at step $v$ in each interval.
By (5) the product of these weights dominates $e^{-X-o(m)}$.
Record the interval endpoints, their rounded terminal minima
and the $D_i$ for each interval. For a bounded number of intervals
there are only $\exp(o(m))$ records, as each length takes $O(m)$
possible rounded values and $r=O(L)$. At a given prefix use
only next columns compatible with the record. Divide every
weighted branch sum by $2^j$. The product of upper bounds for
these normalized sums bounds the contribution to (3) for that
record up to $\exp(o(m))$.

If $u$ is the cut, $i=k-u$ is the largest unmarked level,
or zero if all are marked. Put
$$
 g_0(u)=\frac{u}{j+u}\ (u>0),\qquad g_0(0)=0 .
$$
Since $D_i\le r$, we have $g(u)\ge g_0(u)$. The branch sum
at cut $u$ after normalization is at most
$$
 2^u e^{-z_v g_0(u)}
 \le A_v^{g_0(u)}\,2^{-u(k-u)/r}.                            \tag{6}
$$
This uses $2^r\le CmL$ and the bound on columns at the largest
unmarked level. At $i=0$ allow all $2^r$ columns. For $i>0$ one
can also include a factor $2^{i-\dim W_{v-1}(h_i)}$.

We may pass to subsequences along which $k/r\to\theta\in[0,1]$.
If $\theta>0$, the sum of (6) over all cuts is
$O_\theta(\max(1,A_v))$, since the exponent in the power of two
is at most $-(k/(2r))\min(u,k-u)$. Also the portion with
$\min(u,k-u)>T$ is bounded by
$o_{T\to\infty}(1)\max(1,A_v)$ uniformly for large $m$.

Here and below we use the prime number theorem in the
[form used for the lower bound](poisson-second-order.md#3-summing-the-subsets).
With $x=(m+1-v)/m$ we have $A_v\le C/x+o(1)$ uniformly on
$x\ge\xi$ for any fixed $\xi>0$, since $p_v$ is at least the
$(m+1-v)$th prime. The contribution of $x<\xi$ to the sum
of $\log^+ A_v$ divided by $m$ is
$O(\xi(1+|\log\xi|))+o(1)$. Indeed for the first $\sqrt m$
prime indices use $O(L)$ per term and thereafter use
$p_v\gg xm L$. Thus one can first use bounded $A_v$ in pointwise
estimates and then let $\xi\downarrow0$. In particular
$\sum_v\log^+ A_v=O(m)$.

### The case $\theta=0$

In this case the rate in (3) can be taken to be $o(1)$.
Use a single interval, so $D_i=r$ and $g=g_0$. Write $q=k/r$.
Take $t=\lceil8\log_2 L\rceil$ and the
[late-cut records](poisson-subcritical.md#4-recording-only-a-few-late-cuts).
For $k\le L/(\log L)^3$ retain every level. Otherwise retain the
first and last $T=\lceil8q^{-1}\log_2(1/q)\rceil$ levels, so
$T=O((\log L)^4)$ as $r=O(L)$. Their records still cost
$\exp(o(m))$. Indeed the union bound (6) there gives
$O(m/(\log L)^2)$ locations in the first case, and
$O(qm+m(\log L)^5/L)$ in the second, using $X\le km$.
Only the first late marked level per such location is needed.
In the second case the name cost per location is
$O(1+\log(1/q))$, so its contribution is $o(m)$ as well.

Given these records the largest late unmarked retained level is
known. As in that count, there is at most one alternative consisting
of a largest unmarked level of this kind or the all-marked cut.
The early retained alternatives cost an extra $k2^{-t}$ and
the omitted alternatives cost $O(q^{-1}2^{-Tq/2})$ when present,
by geometric summation in (6). Since $g_0\le q$, the normalized
sum is at most $(1+o(1))\max(1,A_v)^q$. Multiplication proves
the asserted $o(1)$ rate.

## 5. Splitting the time intervals

Here is a device to control changes of rank. Prescribe a bounded
number $n$ of levels $i$, and a target integer $b_i$ for each.
The indices themselves may depend on $k$. On an interval
$(s_0,t_0]$ use its terminal rounded lengths as in §3.
Call a level low if $D_i<b_i$. A low level remains low on every
subinterval, since the initial time can only increase and the
terminal threshold can only decrease.

Fix $0<\delta_0<1$. If a prescribed level starts at dimension
at least $b_i$ but has $\dim W_{v-1}(h_i)<b_i$ on at least a
$\delta_0$ fraction of the positions, split at the beginning of
this suffix. In other words, split at the first prefix length
with dimension below $b_i$. Recompute **all** terminal thresholds
on both child intervals. The suffix gains a permanently low level
and the prefix has at most $(1-\delta_0)$ times the parent's length.

After depth $D>n$ the intervals still requiring a split have total
length at most
$$
 m(1-\delta_0)^{D-n}\sum_{h=0}^n\binom Dh .
$$
Indeed at most $n$ of the suffix choices can occur on a path.
Choose $D$ large so that this is at most $\delta_0 m$ and leave
these intervals exceptional. On the other leaves, except for at
most $n\delta_0 m$ positions in total, every prescribed level is
either low or still has prefix dimension at least $b_i$.
For counting, record also the first position below $b_i$ on each
leaf at each prescribed level, allowing none. This is essential
since the exceptional positions can depend on the tuple. There
are boundedly many leaves and the extra records cost $\exp(o(m))$.

For $\theta>0$ the unrestricted bound following (6) shows that
the exceptional positions affect the log upper bound divided by
$m$ by an arbitrarily small amount. One may first restrict to
$x\ge\xi$ using the tail bound of §4, then take $\delta_0$ small
for the fixed levels and $\xi$. All choices of the depth are
made before letting $m$ tend to infinity.

## 6. An intermediate proportion of relations

Suppose $0<\theta<1$. Take $T$ a large fixed integer. By (6) it
suffices up to an arbitrarily small error on $x\ge\xi$ to use
the cuts for which $i=k-u$ lies in $[0,T]$ or $[k-T,k]$.
In §5 prescribe these levels except zero, with $b_i=i+K$
for a large fixed integer $K$. Off the exceptional positions,
a largest unmarked level $i>0$ that is not low saves a further
$2^{-K}$ in (6). Take $K$ sufficiently large after $T$.

There remains at most **one** significant cut. To see this,
let $i_0$ be the largest low prescribed level, or zero if there
is none. If $i<i_0$, the mark at $i_0$ is present. In the product
defining $1-g(u)$ its factor is at most $1-1/K$, whereas the
corresponding factor for $1-g_0(u)$ is $1-o(1)$ because
$r-k\sim(1-\theta)r$. The other factors can only decrease.
Since $1-g_0(u)\ge1-k/r$, this increases $g(u)$ by at least a
fixed positive constant depending on $K,\theta$. As $z_v\to\infty$
uniformly on $x\ge\xi$, these cuts contribute $o(1)$ there.
For $i=i_0$, including $i_0=0$, (6) is at most
$\max(1,A_v)^{k/r}$.

The normalized log count per position is thus bounded in the
limit by
$$
 \int_0^1\theta\log^+(C/x)\,dx=C\theta.
$$
Here $C<1$. To justify the limiting bound, the middle cuts can
first be made arbitrarily small for fixed $\xi$ by choosing $T$,
then the other high-dimensional cuts by choosing $K$. Use §5
to make the exceptional fraction sufficiently small and let
$m\to\infty$. Finally the tail at $x<\xi$ tends to zero with
$\xi$. The displayed integrand comes from a bound at least one
before taking logarithms, so the small additive errors in the
branch sums cause only small additive errors in the logarithms.

## 7. Almost full rank

Suppose $k/r\to1$. If $j=0$ all columns are marked at the top
level, since an unmarked column would annihilate the whole space
modulo an odd prime. We have $g(u)=1$ for $u>0$. The normalized
branch sum is at most $A_v$ and the limiting log rate is at most
$1+\log C$.

For $j\ge1$ use §5 only at level $k$ with target $b_k=r$.
The low suffix need never be split again. Apart from exceptional
positions, the prefix dimension at this level is $r$ on an initial
interval, followed by low intervals. On the initial interval $u=0$
is impossible. Indeed the full span contains every coordinate
vector multiplied by $\prod_{w<v}N_w$, and these vectors belong
to $\mathcal L_{v-1}$. No sign column can annihilate them modulo
$N_v$, by coprimality. This argument applies also when $j=0$.

On $x\ge\xi$, cuts with $1\le u\le T$ cost $o(1)$ for any fixed
$T$, since $u(k-u)/(j+u)\to\infty$. This uses the sharper exponent
$u(k-u)/(j+u)=r g_0(u)-u$ in the calculation of (6). Middle cuts
again cost arbitrarily little for large $T$. For $k-T\le u\le k$
use **one bound for their union**. There are at most $2^r$ columns.

Put $a=0$ on the initial interval and $a=1$ on low intervals.
For $u>0$, since $D_i\le D_k\le r-a$, the product in §3 gives
$g(u)\ge g_a(u)=u/(j-a+u)$. We have
$$
 z_v\big(g_a(k)-g_a(k-i)\big)
 =z_v\,\frac{(j-a)i}{(r-a)(r-a-i)}=o(1)\qquad(0\le i\le T).
$$
Indeed $j=o(r)$ and $z_v=O(r)$. The normalized cost of the union
is at most
$$
 (1+o(1))2^k e^{-z_v k/(r-a)}
 \le (1+o(1))(A_v/2^a)^{k/(r-a)}
$$
by $2^r\le CmL$. On low intervals the cut $u=0$ costs at most one.
Consequently, with $x$ **decreasing** in time, the two successive
upper envelopes are
$$
           h(x)=C/x,\qquad l(x)=1+C/(2x).
$$
The estimates above and §5 allow an arbitrarily small error in
the limiting log upper bound. Both envelopes are bounded below
by a positive constant for $0<x\le1$. The transition position
can be arbitrary. For $0\le y\le1$ consider
$$
           \int_y^1\log h(x)\,dx+\int_0^y\log l(x)\,dx.
$$
The derivative is $\log(l(y)/h(y))$, increasing in $y$, so the
maximum is at an endpoint. This explains the chosen ordering
of the primes. The all-low integral is $f(C/2)=f(d)$. The
all-high integral is $1+\log C\le C$.

We can therefore take $\Gamma=f(d)<\log 2$ in (3). Indeed
$(f(d)/d)'=-\log(1+d)/d^2<0$ and
$f(d_*)/d_*=\log 2/d_*>2$ by $d_*<3/10$ from
[the lower bound](poisson-second-order.md#1-statement).
Hence $C=2d<f(d)$. The subsequence arguments give a uniform
bound, since any violation by a fixed positive amount would admit
a subsequence in one of the cases above. This proves (3), hence (1).

## 8. Moving Gross levels

For the [Gross populations](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
let $m=\omega(k)\to\infty$ with $k$ now the arithmetic level.
Assume the support-independent estimate (1) there, with
$k\le p^\eta$, $\eta<1/3$ and $\eta(A+1)<\delta$. Then (1) of
this note holds for these populations with possibly a smaller
$\kappa$. For weights depending on the choice of reference label,
take the reference independently and uniformly.

Indeed $M^r\le k^{1+o(1)}$, and the
[transfer for growing factorial statistics](poisson-critical.md#8-gross-populations)
applies. For $r<R/2$ use that transfer directly with the
leading-order estimate. For $r\ge R/2$ take height cutoff $M^4$. The omitted
Haar part is at most $O(M^{-4})\exp((\Gamma+o(1))m)$ by (2) and
(3). The proof permits twice the stated interval range for the
slight thickening in the upper bound, as the change only multiplies
target radii by an absolute constant. These conditions suffice
also for the [strict divergence examples](poisson-second-order.md#4-transfer-to-the-moving-gross-populations)
with $k$ the product of the first $m$ odd primes. In particular
the matching strict criteria apply with $k=p^{o(1)}$ along such
sequences.

## 9. The limiting ratio alone does not determine the answer

**Corollary.** Use the first $m$ odd primes, fix the shift to zero in
the Haar model and take $r(m)$ to be the nearest integer to
$\log_2(2d_*m\log m)$, breaking ties downwards. Along two increasing
subsequences of $m$ the ratio
$x_m=2^{r(m)-1}/(m\log m)$ tends to $d_*$. On one subsequence the
unit-window factorial moment tends to one. On the other it tends to
infinity. Both conclusions also hold for the same sequence of Gross
populations in §8, for example at content one and any choice of primes
$p_m>k_m^m$ with $k_m$ the product of those $m$ odd primes.

**Proof.** For fixed $d>0$, take an integer $h\to\infty$ and put
$$
 m_h(d)=\left\lfloor\frac{2^{h-1}}{d h\log 2}\right\rfloor .
$$
Since $\log m_h(d)\sim h\log 2$, the order-$h$ ratio tends to $d$.
For each sufficiently large integer $j$ first fix
$d_j^\pm=d_*\pm1/j$. Apply the strict estimates to the two sequences
$m_h(d_j^\pm)$ with $j$ fixed. At the smaller target the order-$h$
moment tends to one. At the larger target it diverges. Choose the same
$h=h_j$ so large that both indices exceed all previous ones, both
ratios are within $1/(2j)$ of their respective targets, and the
moments are within $1/j$ of one and above $j$, respectively.
One may impose the conditions for both models at once, since
$k_m=p_m^{o(1)}$. The two ratios now tend to $d_*$ on opposite sides.
The difference between $h_j$ and the real number being rounded in
$r(m)$ is $\log_2(x/d_*)$, where $x$ is the order-$h_j$ ratio,
hence tends to zero. Thus $r(m)=h_j$ eventually on both
subsequences.

A positive finite ratio limit along **all** consecutive $m$ would
force $2^{r(m+1)-r(m)}\to1$, hence eventual constancy of $r(m)$ and
ratio zero. The subsequences matter. No rate of approach is fixed
by this construction.

[Integer approximation](../../../lean/GrossCrossings/Directional/SignApproximation.lean)
and [abstract diagonal selection](../../../lean/GrossCrossings/Directional/SignDiagonal.lean)
are checked separately in Lean. The latter assumes arbitrarily late
witnesses near every strict target. The probabilistic estimates
providing these witnesses and the common rounding rule are paper
arguments.
