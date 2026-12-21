# Inside the threshold window for whole-surface moments

This paper argument refines the [strict threshold](poisson-threshold.md),
referred to below as T. It is not a Lean proof. In particular an unspecified $o(m)$ in T does not suffice
at the scale considered here.

**Update.** The [vertical-fiber calculation](poisson-fiber-law.md) now
evaluates the unit-window moment throughout this regime. In particular
bounded $S$ gives convergence to one. The bounds below supply its
ordinary region and the estimates on exceptional matrices.

## 1. Uniform upper estimate

Use the full Haar setting of T, with
$$
 L=\log m,\quad M=2^{m-1},\quad w=2^{r-1},\quad d_m=w/(mL),
 \qquad d_m\longrightarrow d_*,
$$
where $f(d_*)=\log 2$ and $f(d)=(1+d)\log(1+d)-d\log d$.
The integer pairs $(m,r)$ may run through a subsequence. Denote
the $i$th prime by $p_i$ **including** $p_1=2$, and define
$$
 S=S(m,r)=\sum_{i=1}^m\log(1+w/p_i)-m\log 2 .                 \tag{I}
$$
In particular $S=o(m)$ by the prime number theorem and the
integral in T. Write $F$ for the ordered distinct-label statistic
inside the expectation in T (1), with a deterministic weight of
modulus at most one, and $F_{\rm Pois}$ for its reference
expectation. The notation $w$ here refers only to $2^{r-1}$.
The intervals may lie in $[0,B L]$ with $B>0$ fixed.

**Claim.** Uniformly over the input orders and shifts allowed in T,
for constants $c,C>0$,
$$
     |\mathbb EF-F_{\rm Pois}|
           \le e^{-cm}+\exp(S+C L\log L).                    \tag{II}
$$
The main point is the finite prime sum, including its dependence on
the integer $r$. An upper bound using just its first integral
approximation could lose more than $m/L$ in the exponent.

## 2. Shape and frequency bookkeeping

Write $\rho=\sqrt{BL/(\pi M)}$ and $s$ for the shortest length.
At $s\ge M^{-1/8}$ the
[intermediate cutoff argument](poisson-subcritical.md#2-reduction-to-a-uniform-upper-bound)
gives exponential accuracy since $r/L\to1/\log 2$.
More explicitly the first scalar frequency cutoff $K_1$ satisfies
$K_1\ge H^{1/2}$ for the upper dyadic cutoff $H$, and
$\log H\le(2\log 2/3)m$. Thus the leading-order proof with
$b=3/2$ and fixed $1/\log 2<a<3/(2\log 2)$ applies. Choose the
sieve parameter in that proof small enough that the range
$s<M^{-\epsilon/2}$ is treated by shape mass for tuples of
relation rank zero. The small-product nonseparated case there
is absent above $M^{-1/8}$. The fixed multiple of $L$ in the
interval bound changes only absolute factors in the radii.
This compares the integrated statistic to the reference times
the mass of this shape range. On its complement the reference
itself costs only $O(M^{-1/4})(BL)^r$, exponentially small.
We bound the positive actual statistic there with weights one.

Use the sign matrices and relation lattices of T, and the
[scalar kernels](poisson-multiscale.md#4-the-gain-from-the-successive-minima).
For a fixed $H$ and matrix write $k$ for the number of successive
minima $\lambda_i\le H$, $j=r-k$, $X=\sum_{i\le k}\log\lambda_i$.
The bound at this shape can retain both frequency savings:
$$
 \Pr(\text{hits})\le
 M^{-j}\exp(O(L\log L))\,
 e^{-X}\prod_{i\le k}\min(K_1,\lambda_i)^{-1}.                \tag{III}
$$
Indeed each frequency list is counted by subdivision modulo powers
of two at its own cutoff, with the second cutoff rounded up to
$H$ within a factor two. The losses are bounded by $C_1^r(BL)^r$.
At $K_1$ the ranks above that cutoff simply contribute the missing
factors $K_1$. This proves (III) even if $K_1=1$.

For fixed $H,k$ use the normalized sum
$$
 \mathcal W=\sum_{\text{matrices}}2^{-jm}e^{-X},
$$
including all choices of the first column. We will establish
$$
 \begin{array}{ll}
 \mathcal W(X\le 2\log H)\le\exp(o(m)),                       &(a)\\
 \mathcal W\le\exp((\log2-c_1)m) \quad (j\ne1),              &(b)\\
 \mathcal W\le\exp(m\log 2+S+O(L\log L))\quad (j=1),        &(c)
 \end{array}                                                  \tag{IV}
$$
with $c_1>0$. For (a) the shape mass $O(M^{-1/4})$ pays for the
entire positive contribution. In the other range
$$
 \prod_{i\le k}\min(K_1,\lambda_i)
   \ge K_1^{X/\log H}\ge K_1^2 ,
$$
by $1\le K_1\le H$. On a dyadic bin $J\le K_1<2J$ the shape mass
is $O(\rho^2 J^2)$ since $s\ll\rho K_1$, including in the
deepest part of the cusp. Thus (III) and this bin mass recover the
factor $M^{-1}$ up to $\exp(O(L\log L))$. The number of bins
and the number of dyadic $H$ are each $O(m)$, and
$2^{jm}M^{-j}=2^j$. Therefore (IV) suffices for (II).

## 3. Proof of (IVa) for small $X$

For $k=0$ the normalized count is at most one. For $k>0$ use
[the cut decomposition](poisson-subcritical.md#3-the-cost-of-a-cut-in-the-list-of-lengths)
on a single interval consisting of all $m$ columns, with each
threshold the next power of two above its terminal minimum,
allowing equality. Let $u_v$ be the number of marked levels at
step $v$. Put $g_0(u)=u/(j+u)$ for $u>0$ and $g_0(0)=0$.
The argument for (5) there works with $B$ of that equation
replaced by $L$. In detail the least prime factors of the input
orders are distinct. Clipping their logarithms at $L$ and
charging the deficits costs
$\sum_{p\le m}\log(m/p)=O(m/L)$.
The telescoping loss including dimension drops and rounding is
$O(rL)$, so
$$
            L\sum_v g_0(u_v)\le X+O(m/L+rL).
$$
Use the weights $\exp(-r(\log2)g_0(u_v))$ at the branches.
Since $r\log 2=L+\log L+O(1)$ and $X\le 2\log H=O(m)$, the
total logarithmic cost is at most $X+o(m)$.
This restriction on $X$ permits the larger factor $r\log 2$.

For completeness the
[late records](poisson-subcritical.md#4-recording-only-a-few-late-cuts)
cost $\exp(o(m))$ here. With $t=\lceil8\log_2 L\rceil$ retain
all $k$ levels if $k\le L/(\log L)^3$, otherwise the first and
last $\lceil(\log L)^7\rceil$. Their union of late marked positions
has cardinality $O(m/(\log L)^2)$ by (6) there and $X=O(m)$.
Locations and the first late marked retained level cost $o(m)$
in the logarithm. The weighted branching calculation (8) there
now applies directly with $r\log 2$ in the exponent. After
division by $2^j$ the sum of weights over possible columns is
at most $1+o(1)$ uniformly. The rounded minima have only
$\exp(O(rL))$ possible records, and the logarithm of their product
differs from $X$ by $O(r)$. This proves (IVa).

## 4. Weighting blocks of columns

Sort the orders by decreasing least prime factor as in T. At step
$v$ take
$$
    q_v=p_{m+1-v},\qquad z_v=\log q_v,\qquad
    A_v=2^r/q_v=2w/q_v,\qquad x=(m+1-v)/m .
$$
Here $q_v$ is a lower bound on the actual least prime factor.
In particular $z_v\le O(L)$. There is no clipping at $mL$.
That distinction retains the next-order term of the prime sum.
The interval inequality T (4) and its weighted version T (5)
need only this lower bound and the $O(L)$ upper bound on $z_v$.

Recall the notation for an interval of steps $(s_0,t_0]$. Its
thresholds are the $k$ rounded successive minima at time $t_0$.
Let $D_i$ be the rank at the start of the interval at its $i$th
threshold. At a step marked at the last $u$ levels the weight is
$$
  \exp(-z_v g(u)),\qquad
  g(u)=1-\prod_{i=k-u+1}^k\frac{D_i-i}{D_i-i+1}.
$$
The product of all step weights over $n$ consecutive blocks is
at least $\exp(-X-O(nrL))$ by the telescoping in T (5).
For $n=O(L)$ this is $\exp(-X-O(L^3))$.
Recording each block's endpoints, rounded lengths and initial
ranks costs $O(L^3)$ in the logarithm in this range of $n$.
This coarse bookkeeping is for (IVb) only. The proof of (IVc)
uses its own single-prefix estimate in §6.
Indeed each rounded length has $O(m)$ possible values, each
initial rank at most $r+1$, and there are $k\le r=O(L)$ levels.
We may also record the position of a fixed number of rank
transitions in each block at this cost.

The branch sums will be divided by $2^j$ at each step. By T (6)
the contribution at a particular cut $u$ is bounded by
$$
  2^u \exp(-z_v g_0(u))\le
      A_v^{g_0(u)}2^{-u(k-u)/r}.                              \tag{V}
$$
Pass to subsequences with $k/r\to\theta$. The prime number theorem
gives $A_v\to C_*/x$ uniformly on $x\ge\xi$ for fixed $\xi>0$,
where $C_*=2d_*$. The small-$x$ log tail bound in T §4 holds
unchanged. For $0<\theta\le1$ the full normalized sum at any step
is $O_\theta(\max(1,A_v))$ by geometric summation of (V).

## 5. Proof of (IVb) by a second split

For $\theta=0$ or $0<\theta<1$ repeat T §§4–6.
Their bounds for $\limsup m^{-1}\log\mathcal W$ are respectively
$0$ and $\theta C_*$. Both are at most $C_*<\log 2$.
Those arguments use boundedly many blocks for each fixed desired
accuracy and are unaffected by $2w/(mL)\to C_*$.
For $\theta=1$ and $j=0$, the rate is at most
$1+\log C_*<\log 2$ by T §7.

Now suppose $\theta=1$ and $j\ge2$. First split at the top
threshold with target rank $r$ as in T §7. This leaves an initial
part with prefix dimension $r$ and a succession of blocks with
$D_k\le r-1$, up to an arbitrarily small exceptional proportion.
Within **each** latter block split a second time with target
$r-1$. On the new children the condition $D_k\le r-1$ persists
because thresholds and spans can only decrease. Thus in the
latter blocks either the current top prefix dimension is $r-1$
or the block starts with $D_k\le r-2$, apart from the additional
exceptional positions. One may first fix the desired exceptional
fraction, using half for each pass. Both splitting depths and the
resulting number of blocks are bounded independently of $m$.
Record the exceptional transitions as in T §5.

For a block starting with $D_k\le r-a$ for $a=0,1,2$, positive
cuts satisfy $g(u)\ge u/(j-a+u)$. Their total normalized cost is
at most $A_v/2^a+o(1)$ uniformly on $x\ge\xi$. Indeed cuts with
fixed positive $u$ cost $o(1)$ since $j=o(r)$. The middle cuts
are bounded by geometric tails from (V). For $k-T\le u\le k$,
take the union of at most $2^r$ columns and use
$$
 z_v\left(\frac{k}{r-a}-\frac{k-i}{r-a-i}\right)
    = z_v\frac{(j-a)i}{(r-a)(r-a-i)}=o(1)
       \quad(0\le i\le T)
$$
for fixed $T$. The resulting upper bound
$(1+o(1))(A_v/2^a)^{k/(r-a)}$ tends to the claimed envelope.
The zero cut is impossible in dimension $r$, costs at most $1/2$
in dimension $r-1$ when $j\ge2$, and at most one otherwise.

In descending order of $x$ we therefore have the two envelopes
$$
 h(x)=C_*/x,\qquad
 l(x)=\max\{1/2+C_*/(2x),\,1+C_*/(4x)\}.
$$
The second envelope covers both kinds of later blocks, in any
order. The ratio $l/h$ is increasing. By the endpoint argument
of T §7, the maximum over possible first splits is bounded by
the larger of the two entire log integrals. The first is
$1+\log C_*<\log 2$. The second is strictly below $\log 2$
since $l(x)<1+C_*/(2x)$ throughout $0<x\le1$ and the latter
function has log integral $f(d_*)=\log 2$. Taking the exceptional
proportion sufficiently small preserves a positive gap, by (V)
and the small-$x$ tail estimate. These rates are separated from
$\log 2$ independently of the limiting $\theta$, so the
subsequence argument proves (IVb).

## 6. Proof of (IVc) by the first occurrence of the final plane

Here $j=1$, $k=r-1$, $w=2^k$. Write $W_v(h)$ for the short
span of the prefix lattice $\mathcal L_v$ at threshold $h$.
Let $W=W_m(H)$ be the final $k$-plane and $h_i(v)$ the least
power of two at least $\lambda_i(v)$. Put
$$
 t=\min\{v: W_v(h_k(v))=W\},\qquad
 X_t=\sum_{i\le k}\log\lambda_i(t).
$$
The minimum exists since $H$ is dyadic and $h_k(m)\le H$.
It is positive since the lattice at time zero is $\mathbb Z^r$.

For $1\le v\le t$ the dimension of $W_{v-1}(h_k(t))$ is $r$.
Indeed it contains $W_t(h_k(t))=W$. Equality would force
$W_{v-1}(h_k(v-1))=W$, since that smaller span is contained in
the former one and has dimension at least $k$. This contradicts
minimality. Thus on this entire prefix, at its own terminal
thresholds, the zero cut is impossible. There are **no exceptional
positions**. We now estimate the two parts separately.

### The suffix

At fixed $t$ use $W=W_t(h_k(t))$, a function of the prefix
alone. The intermediate spans $W_v(h_k(v))$ for $v>t$ need
not stay fixed. Allow all continuations for which $W$ is the
final plane. For $v>t$ charge the column weight one when it
annihilates $\mathcal L_{v-1}\cap W$ modulo $N_v$, and $1/q_v$
otherwise. In the latter case the index on this fixed plane is
at least $q_v$. Therefore
$$
 \prod_{v>t}\text{weight}_v\ \ge\
 \frac{\operatorname{covol}(\mathcal L_t\cap W)}
      {\operatorname{covol}(\mathcal L_m\cap W)}
 \ \ge\ \exp(X_t-X-O(r\log r)).
$$
Both lattices have the first $k$ successive lengths at their
respective times, since their short spans are exactly $W$.
The last comparison uses the covolume bounds from T §3.

In the weight-one case the new column annihilates the saturated
lattice $\mathbb Z^r\cap W$ modulo $N_v$ by coprimality with
the earlier orders. There are at most two sign choices. In fact
take a prime power dividing $N_v$ of size at least three.
Saturation gives an invertible $k$-rowed minor modulo the
underlying prime and hence modulo that power. One free sign
determines all the others, since the signs are distinct even
when the power is a multiple of four. The normalized weighted
branch sum is consequently at most
$$
                l_v=1+w/q_v.                                \tag{VI}
$$
Summing the suffix conditionally on its prefix reduces the desired
upper bound to a bound for the prefix with factor $2^{-t}e^{-X_t}$.
The suffix costs at most $\exp(O(r\log r))\prod_{v>t}l_v$.

### The prefix, compared to the exact suffix factors

Use the single interval $(0,t]$ of §4 with thresholds $h_i(t)$.
Then $D_i=r$ and $g(u)=u/(1+u)$ for $u>0$.
For clarity the loss in T (5) here is only $O(L\log L)$.
In T (4) the dimension drops at level $i$ number at most $r-i$,
since the terminal rank is at least $i$. Including the possible
even order, the additive loss at this level is
$O(r\log r+(r-i+1)L)$, using $z_v=O(L)$ and the same covolume
and rounding estimates. The iterated coefficients are
$1/((r-i)(r-i+1))$ for $1\le i\le r-1$. Multiplying and summing
gives $O(r\log r+L\log r)$. In particular
$$
         \prod_{v\le t}e^{-z_vg(u_v)}
          \ge \exp(-X_t-O(L\log L)).                          \tag{VII}
$$

On the prefix the normalized weighted branch sum at $v$ is
at most
$$
                       (2+o(1))w/q_v                         \tag{VIII}
$$
**uniformly** in $v$. To see this let $T_0=\lfloor\sqrt r\rfloor$.
For $u\ge k-T_0$ use the union of at most $2^r$ columns.
Its cost is at most $(w/q_v)q_v^{1/(r-T_0)}$, and
$q_v\le p_m\ll w$ makes the last power at most $2+o(1)$.
For $1\le u<k-T_0$ the cost divided by $w/q_v$ is bounded by
$$
 2^{u-k}q_v^{1/(1+u)}
 \ll 2^{-(k-u)u/(1+u)}
 \le 2^{-(k-u)/2}.
$$
This geometric tail is $o(1)$, proving (VIII).

The ratio of (VIII) to (VI) is at most
$(1+o(1))\,2w/(q_v+w)$. The sequence of its bounding logarithms
is increasing in $v$ when the same uniform error is used throughout.
The average of $\log(2w/(q_v+w))$ over all $m$ steps tends to
$$
           1+\log C_*-f(d_*)<0,
$$
by the prime number theorem, or by taking the difference of the
two log integrals in T §7. Every prefix average is at most the
full average. Hence for some $c_2>0$, uniformly for $1\le t\le m$,
the product of normalized branch bounds in (VIII) is at most
$$
               e^{-c_2 t}\prod_{v\le t}l_v .                  \tag{IX}
$$

### Paying for the recorded lengths

For each fixed $t$, if $X_t\ge t\log w$, the trivial count of
prefixes gives
$2^{-t}2^{rt}\exp(-t\log w)=1$.
The suffix bound is uniform for each such prefix, since $W$ is
then known without recording it separately. For $X_t<t\log w$
each rounded length $h_i(t)$ has $O(1+tL)$ choices. The log
cost of the record is $O(L\log(2+tL))$. No initial dimensions
need recording, as all equal $r$. For fixed recorded lengths
the branching in (VIII) uses only the prefix read so far and the
record. By (VII) and (IX) we pay at most
$$
  \exp\big(O(L\log L)+O(L\log(2+tL))-c_2t\big)
                   \prod_{v\le t}l_v.
$$
The exponent is bounded above by $O(L\log L)$ uniformly in $t$.
For example
$\log(2+tL)\le2\log L+\log(2+t/L)$ and the function
$C_2\log(2+y)-c_2 y$ is bounded above for $y\ge0$.

The $m$ possible times $t$ cost a further $O(L)$ in the logarithm.
Combining the two parts gives
$$
       \mathcal W\le\exp(O(L\log L))\prod_{v=1}^m l_v
         =\exp(m\log 2+S+O(L\log L)).
$$
This proves (IVc) and the upper estimate (II).

## 7. A corresponding lower bound

For the model with the first $m$ odd primes as input orders, let
$Y$ count the labels in $[0,1]$. Then
$$
                  \mathbb E(Y)_r-1\ \ge\ \exp(S-O(L)).        \tag{X}
$$
The subtraction of one matters when $S<0$. We count two disjoint
regions. The ordinary shapes $s\ge M^{-1/8}$ contribute at least
$1-e^{-cm}$ after decreasing $c$, by §2 with the unit interval
and weights one. For a lower bound one can alternatively use only
the regular tuples and (10)–(11) of
[the sieve proof](poisson-critical.md#5-a-tuple-test-allowing-one-deleted-column)
on $s\ge M^{-\epsilon/2}$ for its small fixed $\epsilon$.

For the second region use [the cluster calculation](poisson-second-order.md#2-a-cluster-counted-inside-the-target-disk)
on $u/4\le s\le u/2$, $u=1/\sqrt{\pi M}$, with its weight
$w$ set to the exact $2^{r-1}$. Replace its subset notation by
$J$ to distinguish it from (I). Fix
$0<\theta_-<\theta_*<\theta_+<1$, with
$\theta_*=d_*\log(1+1/d_*)$. For
$\theta_-m\le |J|\le\theta_+m$ the vertical count $Y_0$ there
satisfies $(Y)_r\ge Y_0 w^{|J|}/2$, and its conditional mean is
bounded below by a positive constant. The weighted Bernoulli
probability of the restriction tends to one since $d_m\to d_*$
and the variance of $|J|/m$ is $O(1/m)$. Therefore this region
contributes at least a constant times
$$
     M^{-1}\prod_{i=1}^m\frac{p_{i+1}+w}{p_{i+1}+1}.
$$
The logarithm differs from $S$ by $O(L)$, since the endpoints
of the prime list change and
$\sum_{i\le m}\log(1+1/p_{i+1})=O(L)$. As $S=o(m)$ this lower
bound absorbs the ordinary-region error, proving (X).

Under the [support-independent moving-level estimate](poisson-level.md#1-result-and-external-input)
the same upper bound and the indicated lower examples pass to
Gross populations with $k\le p^\eta$, $\eta<1/3$ and
$\eta(A+1)<\delta$. Here $m=\omega(k)$, and for the examples
$k$ is the product of the first $m$ odd primes. Indeed the
[interval smoothing transfer](poisson-critical.md#8-gross-populations)
compares the statistic to the enlarged and contracted Haar tests
at exponentially small cost, using height cutoff $M^4$ on the
lower side as in T. For the unit-window lower example use the
contracted interval. The ordinary part still contributes
$1-O(e^{-cm})$ since $r=O(L)$ and its endpoint moves by
$O(M^{-1})$. The cluster points counted by $Y_0$ have distance
at most $\sqrt5\,u/4$, so still give the same lower bound.
The Haar height-cut error is exponentially small by (III)–(IV)
and $S=o(m)$. The upper estimate applies to the enlarged and
contracted tests since $B$ can be increased by a fixed factor.
Signed weights can be treated by positive and negative parts.
For complex weights first take real and imaginary parts. For
named labels use the independent uniform origin of T. For example,
any prime $p>k^m$ suffices for the content-one examples for
large $m$. The content-four examples also require $kp\equiv3\bmod 4$.

## 8. Approaching the critical ratio

There is a finite centering parameter. Write $\widehat w_m$ for
the unique positive solution of
$$
   \prod_{i=1}^m(p_i+\widehat w_m)=2^m\prod_{i=1}^m p_i.
$$
Strict monotonicity and the asymptotic of (I) at fixed ratios
on either side of $d_*$ give $\widehat w_m/(mL)\to d_*$.
The derivative of $S$ with respect to $\log w$ is
$\sum_{i\le m}w/(p_i+w)=(\theta_*+o(1))m$ throughout the
interval between $w$ and $\widehat w_m$, by the prime number
theorem. Hence (II) gives uniform convergence to the reference
in absolute error if $m\log(w/\widehat w_m)/(L\log L)\to-\infty$.
The examples in (X) diverge if $m\log(w/\widehat w_m)/L\to+\infty$.
This comparison varies the real argument of the prime sum only.
The moments always have integer order.

To locate this window asymptotically put $\ell=\log L$,
$a=\ell-1$, and
$$
 B_j(d)=\int_0^1\frac{d}{x+d}\log^j(1/x)\,dx,\qquad
 \theta(d)=B_0(d)=d\log(1+1/d),\qquad
 b_*=1+B_1(d_*)/\theta_* .
$$
Writing $d=d_m$, uniformly on compact subintervals of $(0,\infty)$,
$$
 \begin{aligned}
 S/m={}& f(d)-\log 2+\frac{B_1(d)-a\theta(d)}L\\
 &+\frac{B_2(d)-2aB_1(d)+(a^2+1)\theta(d)-a^2d/(2(1+d))}{L^2}
     +O\left(\frac{(1+\ell)^3}{L^3}\right).
 \end{aligned}                                                \tag{XI}
$$
Indeed the expansion for the $i$th prime
([Cipolla's formula in Axler, (1.2)](https://arxiv.org/pdf/1706.03651#page=1))
gives, for $x=i/m\ge L^{-5}$ and $z=\log(1/x)$,
$$
 \frac{p_i}{mL}=x(1+v),\qquad
 v=\frac{a-z}L+\frac{a-1-z}{L^2}+O((1+\ell)^2/L^3).
$$
With $P=d/(x+d)$, expand the summand as
$\log(1+d/x)-Pv+(P-P^2/2)v^2+O(|v|^3)$.
The omitted prime sum divided by $m$ is $O(L^{-4})$, since
each term costs $O(L)$. The same truncation in the integrals
costs $O((1+\ell)^2/L^5)$, by integrating the logarithmic
powers. On the retained interval the derivatives grow at most
polynomially in $L$, so replacing sums by integrals costs
$O(\operatorname{poly}(L)/m)$. The leading integral is $f(d)$.
For the second correction use $P^2=P+xP'$ and integrate by
parts to obtain
$$
 \int_0^1(P-P^2/2)(a-z)^2\,dx
 =\int_0^1 P\big((a-z)^2+(a-z)\big)\,dx-\frac{a^2 d}{2(1+d)}.
$$
Together with the linear term in $v$ this proves (XI).

Set $b_m=L\log(d_m/d_*)-\ell$. Uniformly for bounded $b_m$,
$$
 \frac Sm=\frac{\theta_*}{L}
 \left(b_m+b_*+\frac{\ell^2}{2L}\right)+O(\ell/L^2).           \tag{XII}
$$
In fact differentiating with respect to $\log d$ gives
$\dot f=\theta$ and $\dot\theta=\theta-d/(1+d)$.
Taylor expansion at $d_*$ in (XI) gives the coefficient of
$\ell^2/L^2$ as
$\dot\theta_*/2-\dot\theta_*+\theta_*-d_*/(2(1+d_*))=\theta_*/2$.

Thus $\limsup b_m<-b_*$ suffices for uniform convergence, and
$\liminf b_m>-b_*$ gives divergence for the examples. Even
when $b_m$ is unbounded, compare $S$ by monotonicity to its
value at a fixed $b$ strictly inside the relevant gap.
In particular $d_m\le d_*$ eventually, or even
$d_m/d_*=1+o(\ell/L)$, suffices for convergence in our regime.
For $b_m=-b_*+o(\ell^2/L)$ the positive term in (XII) gives
divergence for the examples. For
$b_m=-b_*-(1/2+\epsilon)\ell^2/L+o(\ell^2/L)$ with
$\epsilon>0$ fixed, it gives uniform convergence.

These comparisons apply to subsequences. For instance one can
solve $2^{r-1}=d_*mL\exp((\ell+b)/L)$ for real $m$ tending to
infinity and round to the nearest integer. The function on the
right is eventually increasing with logarithmic derivative
$(1+o(1))/m$ with respect to $m$. Rounding changes the attained
$b_m$ by $O(L/m)$, also when $b$ is replaced by the smooth
targets above. At fixed $r$, increasing $m$ by one in the
critical regime changes $S$ by
$\log(1+w/p_{m+1})-\log 2=-\theta_*+o(1)$.

For an integer formulation let $m_0=m_0(r)$ be the first
positive integer $m$ with $S(m,r)\le0$ for fixed large $r$.
It can be found by comparing the two integer products above
at $w=2^{r-1}$. Each increment of $S$ is decreasing in $m$ and
is greater than $-\log 2$. The first term is positive, and
the increments tend to $-\log 2$ for fixed $r$. Consequently
$-\log 2<S(m_0,r)\le0$. Bracketing the crossing by ratios
$d_*+\epsilon$ and $d_*-\epsilon$ as in (XI) gives
$w/(m_0\log m_0)\to d_*$. Around $m_0$, for offsets $o(m_0)$,
the increment formula above holds uniformly. With $L_0=\log m_0$
and $t=\lceil L_0(\log L_0)^2\rceil$ this gives
$$
                S(m_0\pm t,r)\sim\mp\theta_*t.
$$
The larger $m$ therefore gives uniform convergence and the smaller
one gives divergence for the examples. Both choices have
$b_m\to-b_*$ by (XI) and (XII), first bracketing $b_m$ by
fixed constants on either side of $-b_*$. In the regime
$d_m\to d_*$ the remaining uncertainty is confined to
$O(L_0\log L_0)$ integer positions about $m_0$ for each $r$.
These estimates alone leave bounded $S$ undecided. See the
[corrected products and centers](poisson-fiber-score.md) for the resolution.

## 9. Exact checks

* [Integer products](check_poisson_score.py) give the last positive
  index for the prime list in (I) and for the shifted odd-prime list.
  For example, at $r=12$ the last positive index in (I) is 1110,
  so $m_0=1111$. This tests the centering calculation only. The
  product in the lower bound in §7 has a different denominator.
* [Rational intervals](check_poisson_critical_coefficient.py) give
  $2.43034835382591516<b_*<2.43034835382591523$. In the script
  `L` denotes $\log(1+1/d_*)$ and `B` denotes $b_*$ of §8.
  These letters are local to the computation.
