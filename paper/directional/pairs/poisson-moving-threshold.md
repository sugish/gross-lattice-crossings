# The first change of scale for a decreasing fraction

Use the [zero-shift experiment](poisson-fixed-fraction.md#1-statement)
with fixed $d\ge2$, $k=d-1$, $x>0$, and the first $m$ odd primes $p_i$.
Write $M=2^{m-1}$, $\kappa_d u^d=x/M$, and
$$
 B_j=\prod_{i=1}^m\frac{p_i^j-1}{p_i^d-1},\qquad
 A_m=u^{dk}B_k,\qquad P_m=\prod_i p_i.
$$
The random count $Y$ uses labels modulo simultaneous reversal.
Equivalently $Y/M$ is the successful fraction among all $2^m$ signs.
Let $0<a=a_m<1$ tend to zero and set
$$
       s=\lceil\log_2(1/a)\rceil,\qquad c_m=\frac{s\log p_m}{m}.
$$
The prime number theorem gives $\log p_m\sim\log m$. Thus the boundary
$c_m\to\log2$ corresponds to
$\log(1/a)\sim(\log2)^2m/\log m$.

## 1. Two sides of the boundary

**Theorem.** If $\limsup c_m<\log2$, then
$$
 \Pr(Y>aM)\sim\frac{\kappa_d\kappa_k^d}{2\zeta(d)}A_m a^{-d}.       \tag{1}
$$
Conditionally, with probability tending to one, all the inputs belong
to the same short hyperplane specified in §2. Its unit-covolume shape
and $(a q/(\kappa_k u^k))^d$, for hyperplane covolume $q$, converge
jointly to Haar shape and an independent uniform variable on $[0,1]$.
For every sequence of integers $r\to\infty$, $r\le M$,
$$
 \frac{\mathbb E[(Y)_r\,\mathbf1_{\{Y>aM\}}]}{(M)_r}
     \sim C_{1,d}A_m,\qquad
 C_{1,d}=\frac{\kappa_d}{2\zeta(d)}
      \int_{X_k}R_1(\Lambda)^{-dk}\,d\mu_k(\Lambda),               \tag{2}
$$
where $(Y)_r$ denotes the falling factorial and $R_1$ the covering radius.

Conversely, if $c_m\to c$ with $\log2<c<\infty$, then
$$
 \liminf_{m\to\infty}\frac1m\log
    \frac{\Pr(Y>aM)}{A_m a^{-d}}\ \ge\ c-\log2.                    \tag{3}
$$
In particular (1) fails by an exponential factor. Section 6 proves the matching upper rate. These statements
locate the boundary for (1) on the scale of $c_m$. They leave its
finer behavior at $c_m\to\log2$ undecided. The
[partition boundary](poisson-partition-boundary.md) resolves a second scale
inside this case.

## 2. Two successive tests for membership

Fix $c<\log2$ with $c_m\le c$ eventually. Choose $\epsilon>0$ with
$d\epsilon<\log2$ and $k\epsilon+c<\log2$. Put
$$
 h=\left\lfloor\frac{\epsilon m}{\log p_m}\right\rfloor,\qquad
 R=2u p_m^h,\qquad V=\operatorname{span}_{\mathbb R}
                       (L\cap\overline B_R).
$$
Then $R\to0$, $R/u=\exp(\epsilon m+o(m))$ and $\dim V\le k$ for
large $m$, since $d$ independent vectors of $L$ have determinant
at least one in absolute value. For the input points $x_i$ put
$T=\{i:x_i\notin(V+L)/L\}$.

**First test.** A successful pair differing on a set $I$ of at most
$h$ signs has $I\cap T=\varnothing$. Indeed the difference of two
successful lifts has length at most $2u$ and represents
$\sum_{i\in I}\pm 2x_i$. Multiplying by $\prod_{i\in I}p_i$ puts the
difference in $L\cap\overline B_R$. Hence the difference itself
belongs to $V$. The odd, distinct orders allow each input in $I$
to be isolated in the subtorus by multiplying by the other primes.

If $Y>aM$, fix the signs outside $T$ to obtain a subcube with
successful fraction greater than $a$. Its successful sign vectors
have mutual Hamming distance greater than $h$. The Hamming balls
of radius $l=\lfloor h/2\rfloor$ about them are disjoint. For
$|T|\ge l\ge1$ this implies
$$
 (|T|/l)^l\le\binom{|T|}{l}\le\sum_{j=0}^l\binom{|T|}j<1/a.
$$
Since $\log(1/a)\le s\log2=O(m/\log m)$ and $l\asymp m/\log m$,
we obtain $|T|=O(m/\log m)$, also when $|T|<l$.

If $\dim V=j\le k-1$, condition on $L$. Each index outside a
proposed exceptional set must belong to the subtorus. Its probability
is $(p_i^j-1)/(p_i^d-1)\le p_i^{-2}$ by primitivity of $V\cap L$.
The possible exceptional sets number at most $2^m$, and each omitted
product $\prod_{i\in T}p_i^2$ is $\exp(O(m))$. The whole contribution
of these ranks is therefore
$$
  \le P_m^{-2}\exp(O(m))=o(A_m).
$$
Here $B_k\ge (2/3)^m/P_m$, $u^{dk}=\exp(-k m\log2+O(1))$ and
$\log P_m\sim m\log m$.

**Second test.** Now $\dim V=k$. Let $y$ be a primitive dual normal
and $q=\|y\|=\operatorname{covol}(V\cap L)$. Then $q\le R^k$ by
taking $k$ independent short vectors. Under the map
$z\mapsto \langle y,z\rangle\bmod1$ the inputs indexed by $T$
have exact orders $p_i$ and all others vanish. A successful sum
projects into $[-u q,u q]$ modulo one. The key improvement is
$$
 2u q\,p_m^s\le 2^{k+1}u^d p_m^{kh+s}
   \ll_{d,x}\exp((k\epsilon+c-\log2)m)\longrightarrow0.          \tag{4}
$$
The extra factor $q$ comes from the short hyperplane found by the
first test.

If $|T|\ge s$, vary any $s$ of those signs, holding the rest fixed.
The $2^s$ projected sums are distinct by the Chinese remainder theorem,
and their circular spacing is at least $p_m^{-s}$. By (4) at most
one is successful. Averaging over the fixed signs would give
$Y/M\le 2^{-s}\le a$. Thus $|T|<s$. Any successful projection now has
denominator at most $p_m^s$ and so must vanish by (4). Distinct prime
orders force $T=\varnothing$.

## 3. Passing to the shape integral

This proves that, up to probability $o(A_m)$, the event $Y>aM$
requires rank $k$ and membership of every input. The converse use of
the reduction is exact with the hit test imposed. A hyperplane lattice
$\Gamma$ with last minimum $\lambda_k(\Gamma)\le R$ spans $V$
and is unique as an unoriented primitive hyperplane since $R<1$.
The adjacent layers have spacing $1/q>u$. On membership, all distance
tests therefore take place in the hyperplane. Its conditional inputs
are independent uniform points of the prescribed exact orders.

In the [uniform approximation and scale integral](poisson-fixed-fraction.md#uniform-approximation)
we have $\log(1/a)=o(m)$ and $D u<R<1$ eventually for $D=4c_k/a$.
These are exactly the size bounds required there after the rank and
membership reduction. In particular the exceptional probability from
(9) there is at most $B_k e^{-Jm}=o(A_m)$ for any fixed $J>k\log2$.
The change $b=a q/u^k$ gives the limiting density proportional to
$b^{d-1}\mathbf1_{\{0<b<\kappa_k\}}$ independently of the Haar shape.
This proves (1) and the conditional assertion. The same reduction with
the bounded normalized weight in (2) gives (2) by the integrable
majorant in that argument.

## 4. A competing family above the boundary

Assume $c_m\to c>\log2$ finite. Take the last $r=s-2$ primes as a
set $T$ and write $P=\prod_{i\in T}p_i$. Eventually $1\le r=o(m)$.
Uniformly for these indices $\log p_i/\log p_m\to1$, hence
$\log P=cm+o(m)$.

Choose a compact set of unit-covolume shapes of positive Haar
probability with covering radius bounded by a constant $H$. Such a
set comes from a compact neighborhood of the identity in
$\mathrm{SL}_k(\mathbb R)$, using the basis bound for the covering
radius. Choose $\delta>0$ so small that $(2\delta)^{1/k}H\le1/2$.
Require a primitive unoriented hyperplane of one of these shapes and
$$
                  \delta u^k\le q\le 2\delta u^k.
$$
Its covering radius is at most $u/2$. Its last minimum is $O(u)$
by compactness, so there is at most one such hyperplane for large $m$
by the determinant bound. The [marked hyperplane formula (4)](poisson-fixed-fraction.md#3-counting-short-hyperplanes)
therefore gives probability $\gg_{d,x,\delta}u^{dk}$.

Fix such a lattice and plane. Require the inputs outside $T$ to lie
in the plane subtorus and those in $T$ to have nonzero normal
projection. Writing $\alpha_i=(p_i^k-1)/(p_i^d-1)$, the conditional
probability is
$$
 B_k\prod_{i\in T}\frac{1-\alpha_i}{\alpha_i}
       \ge B_k\prod_{i\in T}(p_i-1)\ge B_k P\,\exp(-o(m)).
$$
Conditional on this choice the normal coordinates for $T$ are
independent uniform nonzero residues divided by $p_i$. This holds
because every nonzero residue has the same number of lifts.
Their sum with all signs positive is uniform on the units divided by
$P$ modulo one. Its probability of lying in $[0,uq/2]$ is
$$
 \frac{\#\{1\le j\le P u q/2:\gcd(j,P)=1\}}{\varphi(P)}
    =\frac{u q}{2}+O\left(\frac{2^r}{\varphi(P)}\right)
    \gg_{d,x,\delta} M^{-1}.                                    \tag{5}
$$
Inclusion-exclusion gives the error. Indeed $\varphi(P)=\exp(cm+o(m))$,
$2^r=\exp(o(m))$ and $u q\asymp M^{-1}$.

On this event **every** choice of the remaining signs succeeds.
Subtract a lattice vector to reach perpendicular distance at most
$u/2$ from the plane, then reduce in the plane using its covering
radius at most $u/2$. The successful fraction is at least
$2^{-r}>a$. Multiplying the three probabilities gives
$$
 \Pr(Y>aM)\gg u^{dk} B_k P M^{-1}\exp(-o(m)).
$$
Since $\log(1/a)=o(m)$, this proves (3).

## 5. An upper bound for many sign sums in one arc

This step is independent of the lattice. Write $L_m=m/\log m$.
For fixed $C,b>0$ take any $T\subseteq\{1,\ldots,m\}$ of size
$n\le C L_m$ and write $P_T=\prod_{i\in T}p_i$. Let $z_i$ be
independent uniform nonzero residues divided by $p_i$ modulo one.
Let $I$ be any fixed arc of length at most
$\rho_m=\exp(-bm+o(m))$, and suppose $s/L_m\to c\ge0$.
Let $S$ consist of the sign vectors on $T$ with
$\sum_{i\in T}\sigma_i z_i\in I$.

**Lemma.** Uniformly in $T$ and the position of the arc,
$$
 \Pr\left(\frac{|S|}{2^n}\ge2^{-s}\right)
   \le P_T^{-1}\exp\left(\big((c-b)_++o(1)\big)m\right),
 \qquad y_+=\max(y,0).                                            \tag{6}
$$

**Proof.** Fix $0<\delta<\min(b,C)/2$, put
$l=\lceil\delta L_m\rceil$ and suppose the event holds. Starting with
$S$, repeat the following procedure on its projections.

* If there are two projected rows at distance at least $l$, choose
  such a pair of **minimum** Hamming distance. Record two lifts to
  original successful rows. Let $I_j$ be their differing coordinates
  among the remaining ones. Delete these coordinates and project.
* If no such pair exists, put all remaining coordinates into one
  terminal block, record one original successful row and stop.
  Omit an empty terminal block.

The blocks partition $T$. Their number is at most $1+C/\delta$.
Let $D_j=|I_j|$ and let $f_j$ be the largest fiber size of this
projection on the current set of distinct rows. For a terminal block
use projection onto the empty set. We have
$$
  f_j\le 2^{D_j},\qquad
  f_j\le 2H,\qquad H=\sum_{v=0}^{\min(n,l-1)}\binom nv.
$$
Indeed in a nonterminal fiber fix one coordinate of $I_j$.
The remaining distances are at most $D_j-1$ and therefore less
than $l$ by minimality. Each of the two parts lies in one Hamming
ball of radius $l-1$. The same argument without the fixed coordinate
works in the terminal block.

The sizes of successive projections give $|S|\le\prod_j f_j$.
Consequently
$$
  \sum_j (D_j-\log_2 f_j)\le s
$$
and every summand is nonnegative. Since
$\log_2(2H)=O_C(\delta\log(1/\delta))L_m+o(L_m)$ by the elementary
bound $\binom nv\le(en/v)^v$ for $v\ge1$, the blocks with
$D_j\ge bL_m$ satisfy
$$
 \sum_{D_j\ge bL_m} D_j
 \le s+O_{C,b}(\delta\log(1/\delta))L_m+o(L_m).                  \tag{7}
$$
Here only $C/b$ large blocks can occur. The bound also holds when
there are no such blocks.

Now fix **in advance** the list of blocks and witnessing rows.
Discard all other selection requirements. At a nonterminal step,
subtracting the two original sums gives a condition in $I-I$, an
arc of length at most $2\rho_m$. The coefficients on $I_j$ are
$\pm2$ and all later coordinates cancel. At a terminal step the
coefficients are $\pm1$ and the arc has length at most $\rho_m$.
Condition on the previously exposed coordinates. Their only effect
is to shift the arc. On the new block, with $P_j=\prod_{i\in I_j}p_i$,
all coefficients are units because the primes are odd. By the Chinese
remainder theorem the contribution is uniform on units divided by
$P_j$. Hence each conditional probability is at most
$$
                \frac{2\rho_m P_j+1}{\varphi(P_j)}.
$$
This uses only the spacing of the full grid. It holds for every
realization of the previous coordinates. Thus the probabilities for
this list are bounded by the product of these quantities.

The number of lists is $\exp(O_{C,\delta}(n+1))=\exp(o(m))$, since
each step records a subset of $T$ and at most two sign vectors.
Also $\prod_j P_j/\varphi(P_j)\le(3/2)^n=\exp(o(m))$. After multiplying
by $P_T$, taking logarithms and using $p_i\le p_m$, the union bound
costs at most
$$
 \sum_j (D_j\log p_m-bm)_+ + o(m)
  = m\sum_j (D_j/L_m-b)_+ +o(m).
$$
For fixed $\delta$ all errors are uniform. If there are large blocks,
(7) bounds the sum after division by $m$ by
$c-b+O_{C,b}(\delta\log(1/\delta))+o(1)$. Otherwise it vanishes.
Let $\delta$ tend to zero after taking the upper limit. This proves (6).

## 6. The logarithmic rate

In fact for every finite limit $c_m\to c\ge0$,
$$
 \lim_{m\to\infty}\frac1m\log
 \frac{\Pr(Y>aM)}{A_m a^{-d}}=(c-\log2)_+.                        \tag{8}
$$

For the upper bound use only the **first test** of §2, with arbitrary
fixed $0<\epsilon<(\log2)/d$. The same Hamming packing applies
because $s=O(L_m)$, so $|T|\le C L_m$ for a fixed $C$ depending on
$\epsilon$ and a bound on $c_m$. The lower ranks still contribute
$o(A_m)$.

At rank $k$ condition on $L$ and on the specific indices $T$ outside
the subtorus. The membership pattern has probability at most
$B_k P_T\exp(o(m))$, since
$\alpha_i^{-1}\le(3/2)p_i$ and $|T|=o(m)$. The conditional normal
coordinates on $T$ have exactly the distribution of §5. Every hit
projects into an arc of length at most
$$
           2u q\le 2u R^k=\exp(-(\log2-k\epsilon)m+o(m)).
$$
Since the vertical test does not use the other signs, $Y>aM$
requires a successful vertical fraction greater than $a\ge2^{-s}$.
Apply (6) with $b=\log2-k\epsilon>0$, using $s/L_m\to c$.
The factor $P_T^{-1}$ cancels the membership cost $P_T$.
The number of possible sets $T$ is $\exp(o(m))$ by the binomial
bound with $|T|\le C m/\log m$.

The [hyperplane integral](poisson-fixed-fraction.md#3-counting-short-hyperplanes)
bounds the probability of rank $k$ by $O_d(R^{dk})$.
Since $(R/u)^{dk}=\exp(dk\epsilon m+o(m))$, we obtain the upper
rate $dk\epsilon+(c-\log2+k\epsilon)_+$. Sending $\epsilon$ to zero
gives the upper bound in (8). The lower bound follows from (3)
when $c>\log2$. For every $c$ the perfect-score event alone has
probability asymptotic to $C_{1,d}A_m$ by the
[fixed fraction theorem](poisson-fixed-fraction.md#1-statement).
Since $\log(1/a)=o(m)$ this gives the lower rate zero, including
at the boundary.

## 7. An untruncated moment consequence

The following short argument uses only the packing estimate and the
large-fraction result. The [column argument](poisson-high-moments.md)
subsequently lowers the sufficient order to the logarithmic scale.

For any integer sequence $1\le r\le M$ with
$$
       \liminf\frac{r\log\log m}{(\log m)^2}>\frac{2d}{\log2},
$$
one has $\mathbb E[(Y)_r]\sim (M)_r C_{1,d}A_m$.

**Proof.** Choose fixed $0<\epsilon<(\log2)/d$ and $0<\delta<1$
such that
$$
 \frac{\epsilon(1-\delta)}2
    \liminf\frac{r\log\log m}{(\log m)^2}>1.
$$
Use the first test of §2 with this $\epsilon$, so
$l=\lfloor h/2\rfloor\sim\epsilon m/(2\log m)$. Put
$$
 s_0=\lfloor(1-\delta)l\log_2\log m\rfloor,\qquad
 s_1=\lfloor\gamma m/\log p_m\rfloor,\qquad 0<\gamma<\log2.
$$
Eventually $s_0>s_1$. On $Y/M\le2^{-s_0}$ the normalized factorial
weight is at most $2^{-rs_0}=o(A_m)$ because
$\log A_m\sim-m\log m$.

On $Y/M>2^{-s_0}$, Hamming packing gives $|T|\le l\,2^{s_0/l}$.
All ranks are at most $k$, so each index outside $T$ has membership
probability at most $p_i^{-1}$. A union bound over at most $2^m$
possible sets gives
$$
 \Pr(Y/M>2^{-s_0})\le
  2^m P_m^{-1}p_m^{\,l\,2^{s_0/l}}
  \le A_m \exp\left(O(m(\log m)^{1-\delta})\right).
$$
On $2^{-s_0}<Y/M\le2^{-s_1}$ the extra weight is at most
$2^{-rs_1}$. Here $rs_1\gg m\log m/\log\log m$, which dominates
$m(\log m)^{1-\delta}$. Thus this portion also contributes $o(A_m)$.
Finally apply (2) with $a=2^{-s_1}$ to the remaining portion.
