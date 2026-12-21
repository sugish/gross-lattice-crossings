# Rates for the extreme signed torsion sums

We quantify the [fixed-torus theorem](poisson-signs.md#1-model-and-statement)
and its version averaged over the full modular surface. All statements
here concern the random torsion model. Applying them to an arithmetic
sample requires matching its marked factorial measures to this model.

## 1. Results

Keep the notation of (1) in [the main argument](poisson-signs.md).
There are $m$ pairwise coprime local orders $N_i\ge3$ and
$M=2^{m-1}$ sign labels $\sigma$, represented with first sign positive.
Each point is recorded with its label. Use the processes
$$
 \widehat\Xi_m=\sum_{\sigma\in\mathcal S_m}\delta_{(Z_\sigma,\sigma)},
 \qquad \Pi_m=\text{a unit-rate Poisson process with independent
 uniform labels in }\mathcal S_m.
$$
The Poisson labels are sampled with replacement. In both processes
distinct occurrences are counted separately. All bounds hold
uniformly over the local orders, and either uniformly on a fixed
compact family of shapes or with the shape drawn from Haar
probability. The shift in $T[2]$ can be fixed given the shape, or
chosen independently of the local points given the shape.

Use natural logarithms unless a base is shown. Let $R=R_m$ be any
sequence of positive integers such that
$$
 R\to\infty,\qquad 2^R R^2=o(\log m).
 \tag{R}
$$
For example, for all sufficiently large $m$ we may take
$R=\lfloor \log_2\log m-3\log_2\log\log m\rfloor$.
Fix constants $\xi,\eta>0$ with $\xi+\eta<\log(4/3)$.

**Theorem A (factorial measures and windows).** Choose $0<A\le R$
and any partition of $[0,A]$ into $B\le\exp(\xi m/R)$ intervals.
Record the bin and the label of each occurrence in this window.
For any $1\le r\le R$ and any function $|F|\le1$ of an ordered
$r$-tuple of such records, write $S_r(F)$ for the sum of $F$
over ordered tuples of distinct occurrences. For large $m$,
$$
 \left|\mathbb E_{\widehat\Xi_m}S_r(F)-\mathbb E_{\Pi_m}S_r(F)\right|
 \le e^{-\eta m}.
 \tag{A}
$$
The total variation distance between the laws of the entire
multisets of records in the window is at most
$$
 2(2eA/R)^R+(1+2e^2)e^{-\eta m}.
 \tag{B}
$$
Total variation distance between probability laws means the supremum
over events. Formula (B) is useful, for example, on a growing window
$A=\alpha R$ for any fixed $0<\alpha<1/(2e)$.

**Theorem B (ordered extremes).** Fix $b\ge1$. Partition $[0,R]$
into $B=\lfloor\exp(\xi m/R)\rfloor$ equal bins of width $\Delta=R/B$.
Order the first $b$ points by their actual times before recording
their bins and labels, with any rule for ties. Use one extra bin
for times beyond $R$. For the two processes the total variation
distance between these lists is
$$
 O_b\big(R^{b+1}2^{-R/2}\big).
 \tag{C}
$$
The same error applies to the unbinned marginal distribution
functions of the minimum and of the second-to-first ratio,
uniformly over their arguments. Thus the errors in (2) of the
[main argument](poisson-signs.md#1-model-and-statement) are
$O_{b,\epsilon}((\log m)^{-1/2+\epsilon})$ for every $\epsilon>0$
with the example choice in (R), using $b=2$ for the ratio.
Constants can also depend on the fixed compact family and
$\xi,\eta$. Binning matters in (A)–(C), since at a fixed torus
the unbinned times have finite support.

## 2. Controlling the cusp

Write $s$ for the length of a shortest nonzero vector. In the
standard modular domain with shape parameter $x+iy$ we have
$s=y^{-1/2}$, a basis of diameter $O(1/s)$, and probability
measure $3\,dx\,dy/(\pi y^2)$. In particular
$\Pr(s<u)=3u^2/\pi$ for $0<u\le1$. Write $\mathbb E_\Lambda$ for
shape averaging, which may also be evaluation at one shape in a
fixed compact family. Then
$$
 \mathbb E_\Lambda(1/s)\ll1,\qquad
 \Pr_\Lambda(s<u)\ll u^2,\qquad
 \mathbb E_\Lambda\min(1,u^2/s^2)\ll u^2(1+|\log u|)
 \quad(0<u\le1).
 \tag{D}
$$
The last estimate follows by splitting at $s=u$ and integrating
$u^2/s^2$ on $u\le s\le1$. In the compact case use the uniform
positive lower bound for $s$.

The packing and cell estimates (5)–(6) in
[Section 2](poisson-signs.md#2-uniform-estimates-on-a-torus)
hold on every shape with right sides
$O(\min(1,\rho^2/s^2))$ and
$O(\operatorname{Lip}(f)(1+\log D)/(sD))$, respectively.
A Haar point has distance in any annulus with probability bounded
by its Euclidean area, by taking the minimum-length representative
in a Voronoi cell. This also bounds the areas of smoothing bands
at the two radii. For $s>2\rho$ the area formula for annuli inside
radius $\rho$ is exact.

**Consequence for fixed moments.** Equations (3), (12) and (13)
of [the main argument](poisson-signs.md) hold as written after
averaging over all shapes with Haar probability, with no cusp
cutoff. Here is the error accounting for fixed $r,A$.

* The Lipschitz replacement error with its additional $1/s$ factor
  is integrable by (D). The smoothing band estimate is uniform.
* The selected $j$ rows have Haar hit probability at most
  $(A/M)^j$ on every shape after replacement. For (8) of the
  main argument the additional rare-column condition costs
  $O_{r,A}(m/M)$ after averaging (5) by (D). The replacement errors
  may be integrated separately, dropping the rare condition there.
  The extra polynomial factor $m$ is absorbed by the existing
  $2^{-m}\exp(o_r(m))$ estimate.
* With $\rho=\sqrt{A/(\pi M)}$, the full-rank Haar main term and
  the integral of the three free points in a four-term relation
  are exact when $s>6\rho$. On the other shapes their respective
  errors are bounded by $O_{r,A}(M^{-r})$ and
  $O_{r,A}(M^{-(r-1)})$ per tuple, using the selected rows.
  The exceptional shapes have mass $O_A(1/M)$ by (D).
  Multiplication by the respective counts, at most $M^r$ and
  $O_r(M^{r-1})$ by (15), gives a total error $O_{r,A}(1/M)$.

### Fixed order on larger windows

The following weighted version is useful even for rare events
involving the selected labels. In this paragraph fix $r\ge1$ and let
$1\le u\le M^{1/16}$. Use intervals $I_a\subset[0,2u]$ and arbitrary
deterministic weights $|w|\le1$ defined also on repeated labels.
Write $L=\prod_a |I_a|$ and
$L_F=J_F\prod_{a\notin F}|I_a|$, with $J_F$ as in
[the four-term calculation](poisson-signs.md#8-the-first-correction-to-the-poisson-moments).
Let $\beta$ run over sign vectors on $F$ up to overall sign and let
$\mathcal R(F,\beta)$ denote the set of arrays obeying
$\sum_{a\in F}\beta_a\sigma_i^a\equiv0\bmod N_i$ for every $i$.
Use the first-sign convention from (1) on both sides. Then
$$
\begin{aligned}
 &\mathbb E\sum_{\boldsymbol\sigma}^{*}w(\boldsymbol\sigma)
                 \prod_{a=1}^r\mathbf1_{I_a}(Z_{\sigma^a})\\
 &\quad=\frac{L}{M^r}\sum_{\boldsymbol\sigma\in\mathcal S_m^r}w(\boldsymbol\sigma)
  +\frac1{M^{r-1}}\sum_{|F|=4}L_F
     \sum_\beta\sum_{\boldsymbol\sigma\in\mathcal R(F,\beta)}
                           w(\boldsymbol\sigma)
  +O_r\big(u^{r-1}(5/8)^m\big).
 \tag{G}
\end{aligned}
$$
Neither sum on the right imposes distinctness. This holds on a
fixed compact family, with constants allowed to depend on that
family, and for the full Haar shape average.

To verify (G), use the proof of (12) in the main argument, taking
absolute errors before multiplying by the bounded weights. The
bound from $j$ independent rows becomes $(2u/M)^j$ and the
exceptional shape probability is $O(u/M)$. Smoothing still has
the same precision, since the largest radius tends to zero.
The extra small-ball condition (8) costs $O_r(mu/M)$ after (D).
Thus all errors previously bounded by
$2^{-m}\exp(o_r(m))$, including the extensions of the sums to
repeated rows and lower frequent ranks, and the exceptional shape
costs are bounded by $O_r(u^{r+1}M^{-1+o_r(1)})$. A space with
$j<r$ and at most $(5/8)2^j$ sign vertices contributes at most
$O_r(u^{r-1}(5/8)^m)$ after the exceptional columns of Section 4
of the main argument have been handled. For the surviving
hyperplanes the signed relation is exact in the torus and the
Haar probabilities give $L_F/M^{r-1}$, just as in (12). The
sum over all fits rather than only the full frequent spans costs
at most $O_r(u^{r-1}M^{-1+o_r(1)})$ by the count following (15).
Finally $u^2 M^{-1+o_r(1)}\le M^{-7/8+o_r(1)}=o((5/8)^m)$,
which proves the bound.

## 3. Growing factorial moments

We prove (A) by allowing the order to grow in
[Sections 3–4](poisson-signs.md#3-frequent-column-types).
First fix one interval per row, each contained in $[0,R]$,
and keep any weight of modulus at most one on the label tuple.
All $o(m)$ terms in this section are uniform in $r\le R$.
Call a column type frequent when it occurs at least
$$
 L=\left\lceil12Rm/\log m\right\rceil
$$
times. The number of remaining columns is bounded by $h=2^R L$,
where $hR=o(m)$ by (R). A frequent type has product of orders
$D\ge L!$, so $\log D\ge(12-o(1))Rm$ by the integral bound for
$\log(L!)$. Hence $(1+\log D)/D\le e^{-10Rm}$ for large $m$.

Choose independent frequent types as in the main argument. For
each tuple, condition on all other inputs. Use smoothing width
$M^{-3R}$ in the distance variable. For either cutoff the Lipschitz
cost for each changed input is $O(R M^{3R})$ by summing over the
output coordinates. Replacement by independent Haar variables
therefore costs at most $O(R^2 M^{3R}e^{-10Rm}/s)$, and the bands
cost $O(RM^{-3R})$ by Section 2. The combined error after shape
averaging is $O(M^{-2R})$ per tuple. Summing even over $M^R$
tuples gives $O(M^{-R})$.

Let $V$ have dimension $j$ and contain $b$ sign vertices, with
$V$ again the span of the frequent types. There are at most
$(R+1)2^{R^2}$ choices for $V$ by choosing a basis. For fixed
$V$ the number of tuples is at most
$b^m\sum_{u\le h}\binom mu 2^{Ru}=b^m\exp(o(m))$, since the log
of the sum is $O(\log m+h\log(em/h)+Rh)=o(m)$. All factors
$R^{O(R)}$ and $2^{O(R^2)}$ also fit inside $\exp(o(m))$.

* At rank $r$ the exact Haar probability is $M^{-r}\prod|I_i|$
  unless $s\le2\sqrt{R/(\pi M)}$. On these exceptional shapes
  the same expression is an upper bound. By (D) the total error
  from this replacement over all tuples is $O(R^{r+1}/M)$.
* At rank $j<r$ the selected rows give probability at most
  $(R/M)^j$ after replacement. If no two coordinates agree up to
  sign on $V$, use $b\le(3/4)2^j$. The contribution is
  $(3/4)^m\exp(o(m))$ at most.

* Otherwise, since the actual rows are distinct and never opposite,
  (8) in the main argument gives the extra hit condition with
  coefficient vector of $\ell^1$ norm two. This costs $O(mR/M)$
  on shape averaging by (D), in addition to the selected-row
  bound. Even $b=2^j$ therefore gives only $2^{-m}\exp(o(m))$.

Extending the full-rank main term to all tuples costs at most
$2^{-m}\exp(o(m))$ by the deficient count with $j\le r-1$,
including a bound of $\binom r2 M^{r-1}$ for repeated label rows.
This extension is precisely the expectation for $\Pi_m$.
Indeed the factorial measure of order $r$ of a Poisson process
is the product of $r$ intensity measures, by independence of
disjoint counts and the falling factorial moments of a Poisson
variable. In particular, labels may repeat on the Poisson side.
Summing the one-interval-per-row bound over at most $B^r$ bin
choices costs at most $\exp(\xi m)$. This proves (A).

## 4. The entire window

For an event on multisets let $f$ be its indicator. For $r$
records $x_1,\ldots,x_r$ put
$$
 F_r(x_1,\ldots,x_r)
   =\sum_{J\subseteq\{1,\ldots,r\}}(-1)^{r-|J|}
       f([x_i:i\in J]).
$$
Square brackets denote a multiset, and $F_0=f(\varnothing)$.
For $N$ occurrences in the window the subset expansion
$f=\sum_{r=0}^N S_r(F_r)/r!$ holds by cancellation, summing over
subsets of occurrences even when the records coincide.
Truncate before $r=R$. The error is at most $2^R\binom NR$.
Indeed it vanishes for $N<R$. Otherwise the coefficient of each
$a$-element subset with $a<R$ in the truncated sum has absolute
value $\binom{N-a-1}{R-1-a}$ by the alternating binomial identity.

Bound this by $\binom{N-a}{R-a}$ and sum over all subsets.
The result is $(2^R-1)\binom NR$, leaving room for $f$ itself.
By (A), the truncated expectations differ by at most
$e^2 e^{-\eta m}$ since $|F_r|\le2^r$. The two expected errors
sum to at most $2^R(2A^R+e^{-\eta m})/R!$, again by (A).
Using $R!\ge(R/e)^R$ proves (B).

## 5. A polynomial bound for an empty interval

To estimate the first $b$ arrivals on a longer window we only need
to decide whether an interval contains **no other point**.
For $\lambda>0$ define polynomials by
$$
 e^{\lambda t}(1-t)^u=\sum_{j\ge0}C_j(u)t^j,\qquad
 S_n=\sum_{j=0}^n\frac{\lambda^j}{j!},\qquad
 P_n(u)=S_n^{-1}\sum_{j=0}^n C_j(u).
$$
The $C_j$ are scaled [Charlier polynomials](https://dlmf.nist.gov/18.23.E5).
For $Y\sim\mathrm{Poisson}(\lambda)$ the expectation of the product
of two generating functions in variables $t,v$ is $\exp(\lambda tv)$.
Hence $\mathbb E C_j(Y)C_k(Y)=\mathbf1_{j=k}\lambda^j/j!$.
Also $P_n(0)=1$ and $S_n P_n(u+1)=C_n(u)$ by cancellation.

At every nonnegative integer $u$ we have
$$
 (1-u)P_n(u)^2\le\mathbf1_{u=0}\le P_n(u)^2.
$$
The mean gap at the Poisson law satisfies
$$
 \mathbb E\,Y P_n(Y)^2
 =\lambda\,\mathbb E P_n(Y+1)^2
 =\frac{\lambda^{n+1}}{n!S_n^2}\ \le\ \lambda\,2^{-n}.
 \tag{E}
$$

The inequality follows by retaining the terms of total degree $n$
in the square of $S_n$, which sum to $(2\lambda)^n/n!$.

For either bounding polynomial $Q_\lambda(u)$ expand
$Q_\lambda(u)=\sum_{d=0}^{2n+1} a_d(\lambda)(u)_d$ in falling
factorials. Then
$$
 |a_d(\lambda)|\le (2n+2)5^d/d!.
 \tag{F}
$$
Indeed $S_nP_n(u)=\sum_{h=0}^{\min(n,u)}(-1)^h\binom uh S_{n-h}$
at integer $u\ge0$, so $|P_n(u)|\le2^u$. The $d$th forward
difference of $Q_\lambda$ at zero is $d!a_d(\lambda)$. Bounding
it by $\sum_{u=0}^d\binom du (1+u)4^u$ gives (F).

## 6. Selection with the error included

Use the bins of Theorem B. A collision means that two occurrences
share a bin inside $[0,R]$. Its probability is bounded by
$R\Delta/2+e^{-\eta m}$ for either process, using (A) on ordered
pairs. Restrict first to lists in the window. For a test
$0\le f\le1$ of the first $b$ records, sum over ordered $b$-tuples
of distinct occurrences with strictly increasing bin indices.
Weight the tuple by $f$ of its records. Let $\lambda$ be the right
endpoint of its last bin and $u$ the number of **other** occurrences
in the bins up to and including that bin. With the additional factor
$\mathbf1_{u=0}$ this sum is at most one and equals the desired
test times the indicator that the first $b$ points are in the
window, except possibly on a collision.

Choose $n=\lfloor(R-b-1)/2\rfloor$. Replace the extra factor by
either polynomial from Section 5. Each expectation changes by at
most $(2n+2)e^5 e^{-\eta m}$ **when switching processes with the
polynomial fixed**. Indeed each term $(u)_d$ selects $d$ further
distinct occurrences in the prescribed bins. Its coefficient
depends on the last bin of the initial tuple, and (A) at order
$b+d\le R$ applies with the bound (F).

For the reference process the gap between the two polynomial sums
in expectation is at most
$$
 (R^b/b!)\,R\,2^{-n}.
$$
To see this, integrate over the first $b$ records of the tuple
against product intensity. The increasing-bin condition gives
volume at most $R^b/b!$. Given those integration variables, the
extra $d$ records contribute exactly $\lambda^d$, the factorial
moment of a Poisson variable of mean $\lambda$. This is just the
product formula for factorial measures used in Section 3. The
integral of the gap is therefore bounded by (E).

The two polynomials now bracket the test expectations for both
processes. The gap bound, the switching cost and the collision
bounds give (C) with the first $b$ arrivals restricted to the window.
For $f=1$ this also bounds the difference in probabilities of
having fewer than $b$ points there. Under $\Pi_m$ that probability
is $e^{-R}\sum_{l=0}^{b-1}R^l/l!$. Allowing the extra bin thus
preserves (C).

Finally couple the binned records with mismatch probability equal
to their total variation distance. Off that event and the negligible
tail beyond $R$, the corresponding times differ by at most $\Delta$.
A fixed minimum threshold has Poisson probability at most $2\Delta$
within $\Delta$ of the threshold. For the ratio use $b=2$ and write
the Poisson times as $T_1,T_2$. For $v\ge1$ a change of the event
$T_2/T_1>v$ requires $|T_1-T_2/v|\le2\Delta$. Conditional on
$T_2=y$, $T_1$ is uniform on $[0,y]$ and $\mathbb E(1/T_2)=1$,
by the joint density $e^{-y}$ on $0<T_1<y$. Hence this event has
probability at most $4\Delta$ uniformly in $v$. This proves the
remaining claims of Theorem B. $\square$
