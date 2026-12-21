# Convergence through the second logarithmic term on the whole surface

An exceptionally short circle can carry a cluster of early arrivals.
Its contribution controls the difference between the compact and
whole-surface moment ranges. We determine the coefficient of
$\log\log m$ in the latter range.

## 1. Result

Use the [interval test (1)](poisson-critical.md#1-statement) with the
full Haar average over shapes. Put $L=\log m$ and choose any fixed
$\beta<1$. The orders $N_i\ge3$ are arbitrary pairwise coprime
integers. The common shift of order dividing two can be chosen given
the shape independently of the torsion inputs.

**Theorem.** There is $\kappa>0$ such that, for all large $m$,
$$
 \left|\mathbb E\sum_{\boldsymbol\sigma}^* w(\boldsymbol\sigma)
           \prod_{h=1}^r1_{I_h}(Z_{\sigma^h})
   -M^{-r}\prod_{h=1}^r|I_h|\sum_{\boldsymbol\sigma}w(\boldsymbol\sigma)
 \right|\le e^{-\kappa m}                                      \tag{1}
$$
uniformly for deterministic $|w|\le1$, intervals $I_h\subset[0,R]$
and
$$
 1\le r\le R=\left\lfloor\frac{L+\beta\log L}{\log 2}\right\rfloor .
$$
The two sums use ordered distinct labels and all ordered labels,
respectively. In particular equality in the **leading** coefficient
of the [whole-surface range](poisson-critical.md) is allowed.

For $\beta>1$, even the moment at $r=R$ in the unit window can
diverge by the [partial alignment obstruction](poisson-second-order.md).
That obstruction also gives divergence for some constant shifts
at $\beta=1$. The [matching strict threshold](poisson-threshold.md#1-statement)
uses the ratio $2^{r-1}/(m\log m)$ to account for integer rounding.
At the critical ratio the [rate of approach matters](poisson-threshold.md#9-the-limiting-ratio-alone-does-not-determine-the-answer).
Section 6 below states the moving-level version of the upper bound.

## 2. Reduction to a uniform upper bound

We retain the notation of the
[shape estimate](poisson-critical.md#2-the-saving-at-each-shape).
Thus $s$ is the shortest length, $H$ the dyadic upper frequency
cutoff, $\mathcal L$ the lattice of congruence relations for the
columns of a sign matrix, $k$ the rank of its short span at $H$,
$j=r-k$, and $P=\prod_{i\le k}\lambda_i$ the product of the sup
norm successive minima through $k$. Write $X=\log P$. In particular
$\log H\le m$ and $X=O(mL)$. At any shape the hit probability
on a given tuple is at most
$$
             \exp(o(m))\,M^{-j}e^{-X}.                        \tag{2}
$$
We will prove the following estimate on the number of matrices,
allowing all signs in the first column and all repetitions. Fix
$H,k$ and round each $\lambda_i$ up to a power of two $h_i$, allowing
equality. Even for fixed rounded lengths the number is at most
$$
             2^{jm}\exp(X+o(m)),                              \tag{3}
$$
where $X$ on the right can be replaced by the logarithm of the
rounded product, differing by $O(r)$. For $k=0$ this is immediate.
There are $\exp(o(m))$ lists of rounded lengths. Together (2) and
(3) bound the entire positive factorial sum at **every** shape
by $\exp(o(m))$, since $2^{jm}M^{-j}=2^j$.

To check sufficiency, take the constant $\epsilon$ of
[the leading-order proof](poisson-critical.md#1-statement)
small and fixed. The range $s<M^{-\epsilon/2}$ has Haar mass
$O(M^{-\epsilon})$. Estimate (3) suffices there for the actual
positive sum, and the reference sum is bounded by $R^r=\exp(o(m))$.

On $s\ge M^{-\epsilon/2}$ use that proof with $b=3/2$, and
a fixed $a$ strictly between $1/\log 2$ and $3/(2\log 2)$
satisfying its two strict inequalities for small $\epsilon$.
Here is why the intermediate value of $b$ works. The scalar
frequency cutoffs have
$$
 K_1\gg M^{(1-\epsilon)/2}/\sqrt R,\qquad
 H\ll M^{(1+\epsilon)/2},\qquad K_1\ge H^{1/2}
$$
eventually. Subdivision modulo powers of two at $K_1$ gives
at most
$$
 (4K_1)^k\Big/\prod_{i\le k}\min(K_1,\lambda_i)
      \le (4K_1)^k P^{-1/2}
$$
first frequency lists. Indeed apply the bound at the rank
visible at $K_1$, allowing factors of four for the missing ranks.
The second list still saves $P^{-1}$, so the required bound
with $b=3/2$ follows. Also $\log H\le(2\log 2/3)m$ for large
$m$. The small-product nonseparated case of §4 of that proof
is absent since $s\ge M^{-\epsilon/2}$. The count, regularity
test and sieve there now apply unchanged, yielding exponentially
small error at these shapes. This reduces (1) to (3).

## 3. The cost of a cut in the list of lengths

Fix $k\ge1$. Put $x_i=\log h_i$ and $X_i=\sum_{j'\le i}x_{j'}$.
Repeated lengths are retained. At each threshold $h_i$, read the
columns in the same order, as in the
[prefix count](poisson-critical.md#3-prefix-counts-with-few-recorded-positions).
At time $v$ let $\mathcal L_v$ use the first $v$ congruences and
$W_{i,v}$ be the span of its vectors of sup norm at most $h_i$.
Write $D_{i,v}=\mathcal L_v\cap W_{i,v}$.

Mark position $v$ at level $i$ if its new congruence fails to
annihilate $D_{i,v-1}$, and always mark the possible even order.
The former condition is equivalent to a dimension drop or a
nontrivial index at unchanged dimension. Since the $D_{i,v-1}$
increase by inclusion with $i$, the marked levels at each position
are a suffix. Let $u_v$ be its length, called the cut below.
The level $i=k-u_v$ is the largest unmarked one, with zero meaning
all are marked. The final dimension $k_i=\dim W_{i,m}$ satisfies
$k_i\ge i$ and is known from the list of rounded lengths, including
ties.

Fix $\beta<\gamma<1$ and put $B=L+\gamma\log L$.
Let $p_v$ be the least prime dividing $N_v$ and put
$z_v=\min(B,\log p_v)$. These primes are distinct. We have
$$
 \sum_v(B-z_v)\le\sum_{p\le e^B}\log(e^B/p)
       \ll e^B/B=o(m).                                       \tag{4}
$$
Indeed the middle sum is $\int_2^{e^B}\pi(y)\,dy/y$ and
$\pi(y)\ll y/\log y$ follows by applying
$\prod_{n<p\le2n}p\le4^n$ on dyadic intervals.

Let $Q_i$ be the sum of $z_v$ over the positions marked at level
$i$. At unchanged dimension a nontrivial index is at least $p_v$.
Dimension drops and the even order cost at most $(r+1)B$.
The initial covolume is one, the final covolume at most
$r^{k_i/2}\exp(X_i+(k_i-i)x_i)$, and each dimension lost costs
at most $h_i\sqrt r$ by adjoining an old short vector. Thus
$$
 Q_i\le (r-i)x_i+X_i+O(rB).
$$
Equivalently
$(r-i+1)X_i\ge(r-i)X_{i-1}+Q_i-O(rB)$, with $X_0=0$.
If $k<r$, iteration assigns weight
$(r-k)/((r-i+1)(r-i))$ to $Q_i$ in the lower bound on $X_k$.
These weights sum to $u/(r-k+u)$ on the last $u$ levels.
If $k=r$ use $Q_k$ alone. Accordingly set
$$
 g(0)=0,\qquad g(u)=u/(r-k+u)\quad(1\le u\le k).
$$
Since $0\le g\le1$, equation (4) and $X_k=X+O(r)$ give
$$
                B\sum_v g(u_v)\le X+o(m).                    \tag{5}
$$

## 4. Recording only a few late cuts

Write $t=\lceil 8\log_2 L\rceil$. A position is late at level
$i$ if $\dim W_{i,v-1}<k_i+t$. At each level these positions
form a suffix. For any set $I$ of levels, let $J$ be the union
of positions marked and late at some level of $I$. We claim
$$
 |J|\ll \frac{X+|I|t m}{L}+\frac{m}{L^4}+O(r).                \tag{6}
$$

For each $i\in I$ let $t_i$ be the first prefix length with
$\dim W_{i,t_i}<k_i+t$, allowing $t_i=m$. Form the decreasing
sequence of subspaces
$$
 U_v=W_{k,m}+\sum_{i\in I}W_{i,\max(v,t_i)},\qquad 0\le v\le m .
$$
It starts in dimension at most $k+|I|t$ because each summand
contains its final space inside $W_{k,m}$, and ends at $W_{k,m}$.
The space $U_v$ is spanned by vectors of $\mathcal L_v$ of sup
norm at most $H$, since all defining prefixes are at least $v$.
At each position in $J$, apart from the even order, the new
congruence fails to annihilate $\mathcal L_{v-1}\cap U_{v-1}$.
Indeed it fails on $D_{i,v-1}$ for some late level $i$, and this
lattice lies in $\mathcal L_{v-1}\cap U_{v-1}$ by the choice of
$t_i$. Hence at unchanged dimension the index is at least $p_v$.
There are at most $|I|t$ dimensions lost and at most $r$ positions
where any loss occurs. The same covolume argument bounds the
product of the nontrivial indices by
$r^{k/2}P(H\sqrt r)^{|I|t}$. Splitting the distinct primes at
$m/L^4$ gives (6).

Put $T=\lceil(\log L)^7\rceil$. If $k\le L/(\log L)^3$ take
$I$ to consist of all levels. Otherwise keep the first and last
$T$ levels. Record the set $J$ and, at each recorded position,
the first marked late level in $I$. Given the prefix we can recover
the marked status of every late level in $I$ by the suffix property.
For fixed rounded lengths the logarithm of the number of records is
$$
                   o(m)+O(X\log\log L/L).                    \tag{7}
$$
For the small $k$ case, $X\le km$ and (6) gives
$|J|\ll m/(\log L)^2$. Choosing the locations and giving
$O(\log L)$ bits per location costs $o(m)$.
In the other case $|J|\ll X/L+O(m/(\log L)^3)$.
The level name costs $O(\log\log L)$ bits. If
$|J|\le m/(\log L)^2$ the locations still cost $o(m)$.
For larger $|J|$ the logarithmic binomial bound for the locations
costs $O(|J|\log\log L)$. This proves (7), with the rounded value
$X_k$ equally valid throughout.

## 5. Weighted branching

Let $\alpha=(\gamma-\beta)\log L/(4L)$ and assign the next
column of cut $u$ the weight $\exp(-(1-\alpha) B g(u))$.
For large $m$ one has $(1-\alpha)B\ge r\log 2$.
The trivial bound at $i=k-u=0$, or the unmarked bound
$2^{r-\dim W_{i,v-1}}$ for $i>0$, therefore gives a weighted
branch sum at this cut of at most
$$
        2^{r-i-rg(u)}
        \le 2^j\,2^{-u(k-u)/r}.                             \tag{8}
$$
Here $rg(u)-u=u(k-u)/(r-k+u)$ for $u>0$, and the case $u=0$
holds directly.

Fix the record. If the largest unmarked level belongs to $I$
and is late, its value is known. It must be the largest late
unmarked level in $I$. This alternative and the all-marked cut
together cost at most $2^j$, since the latter requires that no
late level in $I$ be unmarked. If the largest unmarked level
belongs to $I$ and is early, its dimension gives a further saving
$2^{-t}$ in (8), costing in total at most $k2^{-t}2^j$.
Any remaining possibilities occur only for $k>L/(\log L)^3$
and have $u,k-u\ge T$. They cost in total at most
$k2^{-Tk/(2r)}2^j$. These last two overheads are $o(1)$ times
$2^j$, uniformly. Thus the sum of the products of the weights
over matrices with a given record is at most $2^{jm}\exp(o(m))$.

By (5) the weight of each matrix is at least
$\exp(-(1-\alpha)X-o(m))$. Combining this with (7), the
logarithm of the number of matrices is at most
$$
 jm\log 2+(1-\alpha)X+O(X\log\log L/L)+o(m)
 \le jm\log 2+X+o(m).
$$
This proves (3) and hence the theorem.

## 6. Arithmetic transfer

For the [moving Gross populations](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
let $m=\omega(k)\to\infty$, using $k$ now for the arithmetic
level. Assume the support-independent estimate (1) there and
$$
           k\le p^\eta,\qquad \eta<1/3,\qquad \eta(A+1)<\delta .
$$
Then (1) holds on the actual planes, with possibly a smaller
$\kappa$. Use an independent uniform origin for named label
weights. Indeed $M^r\le k^{1+o(1)}$, so the
[transfer argument for factorial measures](poisson-critical.md#8-gross-populations)
applies with $1$ in place of $a\log 2$. For the lower comparison,
the height cut at $M^2$ costs $O(M^{-2}\exp(o(m)))$ under Haar
measure by (2) and (3). The proof above allows intervals in
$[0,2R]$ for the slight enlargements in that argument. In particular
the same coefficient of $\log\log m$ holds along $k=p^{o(1)}$
in the uniform bound and its divergence examples.
