# The perfect-score term at the three-dimensional boundary

## 1. The two contributions

Use the [fixed-fraction model](poisson-fixed-fraction.md#1-statement)
in dimension three, with zero shift, the first $m$ odd primes,
$M=2^{m-1}$ and $\kappa_3 u^3=x/M$ for fixed $x>0$. Write
$$
 P_m=\prod_{i=1}^m p_i,\qquad
 A_m^{\rm plane}=u^6\prod_{i=1}^m\frac{p_i^2-1}{p_i^3-1},
 \qquad T_m=\frac{M^{r-2}}{P_m}.
$$
Here $p_i$ are initially in increasing order. The superscript distinguishes
the plane probability scale from a column weight below.

**Theorem.** Suppose along a sequence of integers $m,r$ that
$$
 \lambda_m=\frac{2^{r-1}}{m\log m}\longrightarrow
 \lambda\in[2/e,\infty),\qquad \lambda<\infty .
$$
For some $\kappa>0$,
$$
 \mathbb E(Y)_r=x^r+O(e^{-\kappa m})
       +(1+o(1))\,C_{1,3}(M)_r A_m^{\rm plane}.                 \tag{1}
$$
The constant $C_{1,3}$ is the covering-radius integral in the
[fixed-fraction theorem](poisson-fixed-fraction.md#1-statement).
In particular the second term with positive leading constant is
asymptotic to $D_x T_m$, where
$$
 D_x=C_{1,3}(x/\kappa_3)^2
      \prod_{p\ {\rm odd\ prime}}\frac{1-p^{-2}}{1-p^{-3}}>0 .
$$
Indeed $r=O(\log m)$, so $(M)_r\sim M^r$. The formula allows
approaches to $2/e$ from either side. It also applies when the
two contributions are comparable.

Use the dual basis and dyadic frequencies of
[the fixed-shape estimate](poisson-high-moments.md#2-frequencies-at-a-fixed-lattice).
Write $H_0=\max_i K_i$ for the **uncapped** cutoff, attained on a
shortest dual vector, and $H=\min(H_0,M)$. Fix a sufficiently small
constant $\eta>0$. The [ordinary-shape estimate](three-law.md)
gives the first two terms of (1) on $H\le M^{1-\eta}$.
We prove that on $H>M^{1-\eta}$ the contribution is
$(C_{1,3}+o(1))(M)_r A_m^{\rm plane}$. Only the latter claim is
needed from the argument below.

## 2. Removing a fixed positive fraction

Fix $0<a<1$, for example $a=1/2$. By
[the large-fraction formula (2)](poisson-fixed-fraction.md#1-statement),
the contribution of $Y>aM$ over all shapes is asymptotic to the
claimed plane term. It is concentrated on $H>M^{1-\eta}$.
Indeed, by the [short-difference lemma](poisson-fixed-fraction.md#2-short-differences-on-a-subcube),
all inputs lie in the subtorus spanned by lattice vectors of length
at most $R=3u p_m^{\lceil\log_2(1/a)\rceil}$. Rank below two costs
$o(A_m^{\rm plane})$ in probability. In rank two the primitive dual
normal has length at most $R^2$ by the area bound. Thus
$H_0\gg 1/(uR^2)\ge M^{1-o(1)}$ up to fixed factors.

It remains to bound
$$
 \mathbb E[(Y)_r\,;\ H>M^{1-\eta},\ Y\le aM]=o(T_m).             \tag{2}
$$
Here $T_m=\exp((1+\log\lambda-\log 2+o(1))m)$ by summing
$\log p_i=\log i+\log\log i+o(1)$ for $i\ge2$. In particular
$T_m\ge\exp(-o(m))$ in the range of the theorem.

## 3. Reducing the frequency by a factor of $r$

We can majorize $(Y)_r$ by $Y^r$. Expand this power by independent
uniform full sign rows, multiplying the resulting probability by $M^r$.
Reversal preserves the test and the restriction on $Y$. For the
relation lattice in the [frequency bound (3)](poisson-high-moments.md#2-frequencies-at-a-fixed-lattice)
let $\lambda_i'$ denote its successive minima in the sup norm. Define
$$
 h=2^{\lfloor\log_2(H/r)\rfloor},\qquad
 k=\#\{i:\lambda_i'\le h\},\qquad j=r-k,\qquad
 X=\sum_{i\le k}\log\lambda_i',\qquad D=\log(M/H).
$$
We always have $h\ge1$ on the shapes considered, for large $m$.
Put $\beta=1+(D-c)_+/\log H$ with a sufficiently large fixed
$c=c(x)>0$. For fixed rows, ignoring the restriction on $Y$, the
hit probability is at most
$$
       e^{O(r)}(2r)^{3j} M^{-j} e^{-\beta X}.                   \tag{3}
$$
In fact the frequency count gives a factor
$\prod_{a'=1}^3\min(y,K_{a'})^{-1}$ per minimum $y$. For $y\le H$
this is at most $y^{-\beta}$ by $\prod K_{a'}\gg_x M$ and
$\prod K_{a'}\ge H_0$ when $H_0=H$. When $H_0>H$, the one largest
cutoff gives the assertion with $\beta=1$. For $y>h$, comparison
with $H$ loses at most $(2r)^3$ and $H^{-\beta}\ll_x M^{-1}$.
This proves (3). By the [dual-vector mean bound](poisson-high-moments.md#5-shape-averaging),
the mass for each dyadic $H$ is
$$
                    O_x(M^{-2} e^{3D}),                       \tag{4}
$$
including all $H_0\ge M$ together at $H=M$. There are $O(m)$ choices.

## 4. Full rank forces a zero projection

First take $k=r$. The determinant of the relation lattice is $P_m$,
by surjectivity at each prime and the Chinese remainder theorem.
Independent vectors attaining the minima give
$$
              X\ge \log P_m-\tfrac r2\log r.                  \tag{5}
$$
For $H<M/r^{10}$ we have $D>10\log r$ and
$X/\log H\ge r/2$ for large $m$. By (3)–(5) the contribution for
each such $H$, divided by $T_m$, is at most
$$
       \exp\{O(r)+\tfrac r2\log r+3D-\tfrac r2(D-c)\}.
$$
Even after summing over $H$ this tends to zero.

For $H\ge M/r^{10}$ use the shortest dual basis vector $b$.
At a hit, the signed sum in row $i$ projects along $b$ to a residue
with a real lift $\xi_i$ satisfying
$|\xi_i|\le u|b|\le1/(4H_0)$. Every relation $z$ with
$\|z\|_\infty\le h$ has $z\cdot\xi\in\mathbb Z$ and
$|z\cdot\xi|\le rh/(4H_0)\le1/4$. Thus $z\cdot\xi=0$.
There are $r$ independent such relations, hence $\xi=0$.
In any one row the input projections have pairwise coprime orders
dividing the corresponding primes, so each projection vanishes.

At a fixed shape let $E_b$ denote this last event for all inputs.
Since $b$ is primitive, $\Pr(E_b\mid L)=\prod_i(p_i^2-1)/(p_i^3-1)
\le P_m^{-1}$. The full-rank part of the sign-row average with
$Y\le aM$ is bounded by the average over **all** rows on
$E_b\cap\{Y\le aM\}$, at most $a^r/P_m$. The mass of the entire
range $H\ge M/r^{10}$ is $O_x(M^{-2}r^{30})$ by (4) and geometric
summation. Since $a^r r^{30}\to0$, this part is $o(T_m)$.

## 5. The required saving below full rank

Suppose $j\ge1$. At fixed $H,k$ define the normalized count
$$
        S_k=\sum_{\text{sign matrices with this }k}
                         2^{-jm}e^{-X}.
$$
The key bound, proved below, is uniform in these choices:
$$
           S_k\le \frac{2^{rm}}{P_m}\exp(-c_0 m/r)              \tag{6}
$$
for some $c_0>0$. In particular the saving exceeds all the costs
of decreasing the frequency in (3).

Here is how to use (6). In the power expansion the normalization
$M^r 2^{-rm} M^{-j}$ equals $2^{-k} 2^{-jm}$. When
$X\ge4\log M$ we have $(\beta-1)X\ge4(D-c)_+$. Together (3), (4)
and (6) therefore cost at most
$$
  M^{-2}\frac{2^{rm}}{P_m}
       \exp\{-c_0m/r+O(r\log r+\log m)\}=o(T_m)
$$
after summing over $H,k$.

For $X<4\log M$ use the [prefix count (6)–(9)](poisson-critical.md#3-prefix-counts-with-few-recorded-positions)
at threshold $h$. Its counting argument alone, with all rows allowed,
uses $r\le a_0\log m$ and $\log h=O(m)$. Take
$a_0=(1+\delta)/\log 2$ and grid parameter $\epsilon=\delta$
for arbitrarily small fixed $\delta>0$. For each dimension list
$\log P_0\le X<4\log M$ in that notation, so multiplying its count
by $2^{-jm}e^{-X}$ costs at most
$\exp(4((1+\delta)^2-1)\log M+o(m))$. There are $\exp(o(m))$
lists. Since $D\le\eta\log M$, (3) and (4) make the total
exponentially small for sufficiently small fixed $\delta,\eta$.
This is $o(T_m)$ by §2.

## 6. A quantitative cut for $j=o(r)$

For (6) order the primes **decreasingly**, now writing $p_v$ for
the prime read at step $v$, and put
$$
 z_v=\log p_v,\qquad A_v=2^r/p_v,\qquad C=2\lambda.
$$
Thus $\min_v A_v\to C\ge4/e>1$ and
$\prod_v A_v=2^{rm}/P_m$. If $k/r$ stays away from one, the
[three-dimensional threshold bound](three-threshold.md) already gives
an exponential saving. More explicitly, on a subsequence with
$k/r\to\theta<1$, the normalized log count per column is at most
$\theta(1+\log C)$ by the
[intermediate-rank argument](three-threshold.md#7-an-intermediate-fraction-of-visible-minima)
with $\int_0^1\log^+(C/x')\,dx'=1+\log C$, and is at most
zero for $\theta=0$ by the
[small-rank count](three-threshold.md#5-few-visible-minima).
The latter uses $X\le k\log M$.
The log of the product of the $A_v$, divided by $m$, tends to
$1+\log C$. We can thus work along a subsequence with
$t=j/r\to0$, $j\ge1$.

We recall the [interval cut](poisson-threshold.md#3-a-count-on-an-arbitrary-time-interval).
On an interval of columns, round the first $k$ terminal successive
minima up to dyadic lengths $h_i$. At a prefix let $W_i$ be the
span of the current relation vectors of length at most $h_i$,
and let $D_i$ denote its dimension at the start of the interval.
A level is marked when the next congruence fails to annihilate
the current relation lattice on $W_i$. Write $\ell$ for the
largest unmarked level (zero if none) and $u'=k-\ell$.
For fixed interval records, putting weight
$$
 p_v^{-g(u')},\qquad
 g(u')=1-\prod_{i=\ell+1}^k\frac{D_i-i}{D_i-i+1}
$$
at each step majorizes $e^{-X}$ after a total factor
$\exp(O(r\log m))$ per interval. This is the telescoping
interval inequality with actual prime costs, since $\log p_v=O(\log m)$.

For an unrestricted uniform next column and an extendible prefix,
$$
      \Pr(\ell\ge i)\le 2^{-\dim W_i}\le 2^{-i}
                       \qquad (1\le i\le k).                 \tag{7}
$$
This follows by the pivot argument at the new odd prime. In the
normalized branch sum for $S_k$, further divide by $A_v$.
The resulting quantity is the expectation of
$$
                 B=2^{-j}p_v^{1-g(u')},                      \tag{8}
$$
setting incompatible choices to zero. The full expectation before
discarding choices is an upper bound.

### The intervals

Use the [splitting rule](poisson-threshold.md#5-splitting-the-time-intervals)
just at level $k$ with target $r$ and exceptional fraction $r^{-2}$.
Whenever the prefix dimension there is below $r$ for at least this
fraction, split off that suffix. It starts low ($D_k\le r-1$) and
is left intact. Recompute all thresholds on the remaining initial
interval. Each split shrinks that interval by a factor at most
$1-r^{-2}$. Stop if its length is at most $m/r^2$, treating the
whole remainder as exceptional, or if its low part has length
below the specified fraction, treating just that part as exceptional.
Thus there are $O(r^2\log r)$ intervals, an initial high part
with $\dim W_k=r$, at most $m/r^2$ exceptional columns, and a
suffix of low intervals.

Record endpoints, terminal rounded lengths, initial dimensions, the
exceptional positions by their endpoints, and the first position
with $\dim W_1<4$ on the initial interval, allowing none.
The log of the number of records, together with the telescoping
errors, is $O(r^3\log r\log m)=o(m/r)$.
Indeed each endpoint costs $O(\log m)$ bits and each dyadic length
has $O(m)$ possibilities. Keeping only branches compatible with
each record permits iteration of the following conditional bounds.

### A uniform estimate for the positive cuts

For $u'>0$, $D_i\le r$ gives $g(u')\ge u'/(j+u')$. Thus
$$
 B\le A_v^{-t}\exp(\Delta_\ell),\qquad
 \Delta_\ell=\frac{z_v j\ell}{r(r-\ell)}.                     \tag{9}
$$
In the range $\ell>r/2$, $u'>0$, the expectation of the exponential
in (9) over this range is $o(t)$. In fact $z_v\le r\log2$, so
by (7) each term is at most $2^{-\ell u'/(j+u')}$.
For $1\le u'\le j$ sum $2^{-u'/(4t)}$, and for $u'>j$ use
$r2^{-r/4}$. For $\ell\le r/2$,
$$
 \Delta_\ell\le (\log 2)t\ell(1+2\ell/r).
$$
The first-order upper expansion of the exponential therefore costs
at most $(\log 2)t\mathbb E\ell+O(t/r+t^2)$ above the corresponding
probability, by (7) and the boundedness of
$\mathbb E[\ell^2 2^{2t\ell}]$. All errors are uniform in the
prefix and column. In particular the unrestricted relative sum
is bounded by an absolute constant even at exceptional positions,
since the extra zero cut $\ell=k$ costs at most $1/A_v$ by (7).

### The high part

Here $u'=0$ is impossible. Indeed a column cannot annihilate
the whole current lattice, which contains every coordinate vector
multiplied by the product of the earlier primes.
When $\dim W_1\ge4$, (7) gives
$\mathbb E\ell\le\sum_{i\ge1}2^{-\max(4,i)}=5/16$.
The relative sum in (9) is then at most $1-c_1 t$ for some
$c_1>0$, since
$$
                 \log(4/e)>\tfrac5{16}\log2.
$$

When $\dim W_1<4$ insert a further weight $e^{-4t}$ at $\ell=0$.
By (7) the unrestricted probability of $\ell=0$ is at least $1/2$,
and $\mathbb E\ell\le1$. Thus the new relative sum is at most
$$
       A_v^{-t}\big(1-\tfrac12(1-e^{-4t})+(\log2)t+o(t)\big)
                      \le 1-c_1t
$$
after decreasing $c_1$ if necessary. To remove this extra weight
on each compatible path costs only $\exp(O(tm/\log m))$.
Indeed these positions are marks at level one on a single suffix
of the initial interval with dimension at most three. At most three
dimension drops occur. The product of indices on unchanged spans
is at most $(\sqrt r h_1)^3$ by the same covolume calculation as
in the [late-mark estimate](poisson-critical.md#3-prefix-counts-with-few-recorded-positions).
There are at most $\sqrt m$ primes below $\sqrt m$ and
$O(m/\log m)$ larger marks since $h_1\le M$.

### The low suffix

Here $D_i\le D_k\le r-1$, so for $u'>0$ we can replace
$j,r$ in the cut bound by $j-1,r-1$. The factor $2^{-j}$
in (8) leaves an extra $1/2$. On $\ell\le r/2$ this gives
$$
 B\le \tfrac12 (2^{r-1}/p_v)^{-(j-1)/(r-1)}
      \exp\!\left(\frac{z_v(j-1)\ell}{(r-1)(r-1-\ell)}\right).
$$
The power is at most $1+O(t)$ since $p_v\le 2^r$, and the
exponential has expectation on this range at most $1+O(t)$
by (7). For $\ell>r/2$, $u'>0$ the old tail bound still applies.
Adding the zero cut costs at most $1/A_v$. Thus the relative
branch sum is bounded by
$$
                          \tfrac12+1/A_v+o(1).
$$
These envelopes can be chosen decreasing in $v$, with a uniform
additive error. Their mean logarithm over all columns tends to
$$
 \int_0^1\log(1/2+y/C)\,dy
     = f(\lambda)-1-\log(2\lambda)<0,\qquad
 f(z)=(1+z)\log(1+z)-z\log z .
$$
This follows by the prime number theorem and boundedness of the
integrand. At $2/e$ the strict inequality follows from
$f(2/e)<f(1)=2\log2$, and $f(z)-\log z$ decreases strictly.
Every nonempty suffix has mean log at most the full mean.
Hence the suffix saves a fixed positive amount per position
on average.

Combining the high part and the low suffix gives a log saving
$\gg tm$. The exceptional cost $O(m/r^2)$, the removal cost
$O(tm/\log m)$ and the record costs are all $o(tm)$.
This proves (6) along the subsequence. The bound is uniform since
a sequence contradicting every fixed $c_0>0$ would have a further
subsequence with $k/r$ convergent, covered by one of the cases.
This completes (2) and the proof of (1).

## 7. Locating the window without rounding away the transition

The exact comparison of the two terms uses
$$
        \log(T_m/x^r)=(r-2)\log M-\log P_m-r\log x.
$$
For example, if this expression tends to $w\in\mathbb R$, then
$\mathbb E(Y)_r/x^r\to 1+D_x e^w$. At the next logarithmic scale,
put $L_0=\log m$. The classical prime number theorem with
remainder, inverted at the $(m+1)$st prime, gives
$$
 \frac{\log P_m}{m}
  =L_0+\log L_0-1+\frac{\log L_0-2}{L_0}
                +O((\log L_0)^2/L_0^2).
$$
For clarity, substitute $y=m(L_0+\log L_0-1+(\log L_0-2)/L_0)$
in $\pi(y)=y(1/\log y+1/\log^2 y+2/\log^3 y+
O(1/\log^4 y))$. The error from $m+1$ is
$O(m(\log L_0)^2/L_0^3)$, bracketed by adjusting $y$ on either
side by a sufficiently large constant times
$m(\log L_0)^2/L_0^2$. Use
$\sum_{p\le y}\log p=y+O(y/\log^3 y)$ at that prime and subtract
$\log2$. Consequently
$$
 \frac{\log(T_m/x^r)}m
  =\log(\lambda_m/(2/e))-\frac{\log L_0-2}{L_0}
                     +O((\log L_0)^2/L_0^2).
$$
If $\log(\lambda_m/(2/e))=(b+o(1))\log L_0/L_0$, then $b<1$
gives $\mathbb E(Y)_r\sim x^r$ and $b>1$ gives
$\mathbb E(Y)_r\sim D_xT_m\to\infty$. At $b=1$ the exact product
in (1) retains the finer information.

### Actual subsequences at the boundary

For **each fixed** $x>0$ there is a $w\in[-1,0]$ such that all the
numbers
$$
                    1+D_x e^{w-h},\qquad h\in\mathbb Z,         \tag{10}
$$
are subsequential limits of $\mathbb E(Y)_r/x^r$ at $\lambda_m\to2/e$.
In particular the finite critical limits for $x=1$ include an
infinite set. This does not assert that all real offsets occur.

Indeed, for large fixed integer $r$, put
$W_r(m)=(r-2)\log M-\log P_m-r\log x$. Choose constants
$0<c_-<2/e<c_+<2$ and bound $m$ between
$\lfloor 2^{r-1}/(c_+r\log2)\rfloor$ and
$\lfloor 2^{r-1}/(c_-r\log2)\rfloor$. At the endpoints the limiting
ratios are respectively $c_+$ and $c_-$, so $W_r$ starts positive
and ends negative. On this interval
$$
 W_r(m+1)-W_r(m)=(r-2)\log 2-\log p_{m+1}
                    =\log(\lambda_m/2)+o(1)
$$
uniformly by the prime number theorem. Here primes are again indexed
in increasing order. The increments are bounded and negative. Take
the first nonpositive value **in this interval**. Its boundedness
forces $\lambda_m\to2/e$ by the preceding expansion, and its last
increment therefore tends to $-1$. Along some subsequence the value
converges to a $w\in[-1,0]$. Keeping $r$ and shifting $m$ by any
fixed integer $h$ adds $-h+o(1)$. Apply (1) on this common subsequence.

For a check on the scale, the [independent majority calculation](poisson-plane-majority.md)
gives $C_{1,3}=(\pi^2+16)/(2\zeta(3))$. The Euler product here is
$7\zeta(3)/(6\zeta(2))$ after removing the prime two, so
$D_x=63(\pi^2+16)x^2/(32\pi^4)$.

All the estimates in (1) can be taken uniformly for $x$ in a fixed
compact subinterval of $(0,\infty)$. The bulk estimate is uniform
by [its proof](three-law.md). The deep-shape bounds use only the
endpoints of such an interval in the constants. For the discarded
rank below two in Section 2 use the upper endpoint for $R$.
For the large-fraction term use monotonicity at a fixed finite mesh
of $x$ and continuity of its limiting multiple of $x^2$, followed
by refinement of the mesh. Thus the same conclusions hold for the
[arithmetic experiment with independent marks](three-transfer.md#6-the-two-terms-at-the-transition)
at the boundary, whenever its growth restriction holds. For (10),
one can choose arithmetic primes sufficiently large after fixing
each $m$. No prime in a prescribed short interval is needed.
