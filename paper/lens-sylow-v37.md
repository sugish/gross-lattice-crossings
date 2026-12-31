# A prime-power reduction for topological complexity of lens spaces

**Research draft v37.** This is a mathematical argument, without a Lean
verification or a claim of priority. All sectional categories, LS categories
and topological complexities below are reduced. A value at most $k$ permits
$k+1$ open sets.

Let $L_N(m)=S^{2m+1}/C_N$ for the standard scalar action on the unit
sphere in $\mathbb C^{m+1}$, and put $T_N(m)=\mathrm{TC}(L_N(m))$.

**Theorem.** For every integer $N>1$ and $m\ge0$,
$$
 T_N(m)=\max_{p^a\parallel N}T_{p^a}(m).
 \tag{1}
$$
The maximum runs over the full prime powers in $N$. The proof first
compares motion planning to a covering problem above a dimension
threshold. Baris's Sylow principle then detects the covering problem prime by
prime. Section 4 gives exact values at odd squarefree orders.
The [sequential extension](lens-sylow-sequential-v37.md) gives another
proof using joins of the evaluation fibration.

## 1. The difference covering

Assume $m\ge1$ and write $d=2m+1$, $X=L_N(m)$, $B=X^2$ and $G=C_N$.
Let $P_N\to B$ be the principal $G$-cover obtained from the universal
$G^2$-cover by the character $(u,v)\mapsto u^{-1}v$. Write $D_N(m)$ for
its sectional category.

We have $D_N(m)\le T_N(m)$. A local planner gives a homotopy between
the two projections, hence an isomorphism between the two pulled-back
principal covers. Such an isomorphism trivializes the difference cover.

For every $k\ge d+1$,
$$
 D_N(m)\le k\quad\Longleftrightarrow\quad T_N(m)\le k .
 \tag{2}
$$
To prove the remaining implication use $E_kG=G^{*(k+1)}$ and
$Y=E_kG/G$. A principal $G$-cover has sectional category at most $k$
exactly when it is pulled back from $E_kG\to Y$. Indeed a partition of
unity subordinate to local trivializations supplies join weights, and
the group coordinates supply the vertices. This gives an equivariant
map of total spaces. Conversely each positive join coordinate gives a
local trivialization. Equivalently the associated bundle with fiber
$E_kG$ has a section.

The join is $(k-1)$-connected and $Y$ is a $k$-dimensional CW complex.
We record why $\mathrm{cat}(Y)=k$. The classifying map $Y\to BG$ has
homotopy fiber $E_kG$, hence is $k$-connected and injective on cohomology
in degree $k$. For any prime $p\mid N$, $H^k(BG;\mathbb F_p)\ne0$ by
the cyclic resolution, whose alternate differentials on trivial
coefficients are zero and multiplication by $N$. If $\mathrm{cat}(Y)<k$,
the principal cover would trivialize on $k$ open sets, forcing this
classifying map to factor up to homotopy through the $(k-1)$-dimensional
$E_{k-1}G/G$. This contradicts injectivity. The reverse bound follows by
dimension.

Choose $g:B\to Y$ classifying $P_N$ as above. Choose a base point $x_0$ in $X$ and use $g(x_0,x_0)$ in $Y$.
The restriction $g\Delta$ lifts to $E_kG$ since the diagonal character is trivial. It is based null by $d<k$. On the first axis $g$ induces inversion on fundamental groups,
and is a $d$-equivalence. Indeed the universal covers are $S^d$ and
$E_kG$, and the target has $\pi_d=0$. Apply
[García-Calcines and Vandembroucq, Theorem 3(b)](https://arxiv.org/pdf/1106.4943#page=6)
with connectivity parameter one and $2d\le d+\mathrm{cat}(Y)-1$.
This proves (2).

## 2. Sylow detection for the difference covering

For $k\ge d+1$ we claim that
$$
 D_N(m)\le k
 \quad\Longleftrightarrow\quad
 D_{p^a}(m)\le k\quad\text{for every }p^a\parallel N .
 \tag{3}
$$
Write $\Gamma=G^2$, $\widetilde B=S^d\times S^d$, and $Z=E_kG$.
Let $\Gamma$ act on $\widetilde B$ coordinatewise and on $Z$ by
multiplication through $(u,v)\mapsto u^{-1}v$ on all the join factors.
By the join criterion in Section 1, $D_N(m)\le k$ is equivalent to
the existence of a $\Gamma$-map $\widetilde B\to Z$. Indeed such a
map factors through $\widetilde B/\Delta G=P_N$ and is precisely a
$G$-map from $P_N$ to $E_kG$.

For $H=C_{p^a}\subset G$, the corresponding criterion for $D_{p^a}(m)$
uses the **same domain** $\widetilde B$, with the $H^2$ action and
target $E_kH$. The inclusion $H\to G$ admits an $H$-equivariant
retraction of sets. Choose one representative $a$ for each coset $Ha$,
using $1$ for $H$, and send $ha$ to $h$. Joining these maps gives
an $H^2$-equivariant retraction $E_kG\to E_kH$. This proves the
forward implication in (3) by restriction. Conversely, inclusion
$E_kH\to E_kG$ provides an $H^2$-map $\widetilde B\to Z$ whenever
$D_{p^a}(m)\le k$.

We now apply [Baris, Theorem B](https://arxiv.org/pdf/2612.29248#page=3).
The finite group is $\Gamma$, whose Sylow subgroups are exactly the
$H^2$ just used for primes dividing $N$. For all other primes the
subgroup is trivial. The domain is a finite free $\Gamma$-CW complex
by lifting a finite triangulation of $B$ along its covering. Its
dimension is $2d$. The target is a $\Gamma$-CW complex since every
element preserving a simplex fixes its vertices, which lie in distinct
join factors. The diagonal kernel in this action is allowed. The
underlying space is $c$-connected with $c=k-1\ge1$, and
$2d\le2k-1=2c+1$. The theorem gives a $\Gamma$-map and proves (3).

## 3. Proof of the theorem

For $m=0$ all spaces are circles. A single prime factor is immediate,
so let $N$ have at least two distinct prime factors and $m\ge1$.
Set $k=\max_{p^a\parallel N} T_{p^a}(m)$. We need $k\ge d+2$ to use
(2) and (3) both at $k$ and at $k-1$.

Choose a prime divisor $p$ for which $m+1$ is not a power of $p$.
Some base-$p$ digit of $m$, at a position $i$ with $\ell=p^i\le m$,
is less than $p-1$. Otherwise every digit through the leading one
would be $p-1$. Adding $\ell$ to $m$ has no carry, so
$p\nmid\binom{m+\ell}{m}$. Using the pair $(m,\ell)$ in
[Farber and Grant, Theorem 11](https://arxiv.org/pdf/0706.2497#page=7)
and subtracting one for the reduced convention gives
$$
 T_{p^a}(m)\ge 2(m+\ell)+1\ge 2m+3=d+2 .
$$
This argument includes $p=2$.

By (2) and (3), for every $j\ge d+1$ we have $T_N(m)\le j$ if and
only if $T_{p^a}(m)\le j$ for all the full prime powers. This holds
at $j=k$ and fails at $j=k-1$, proving (1).

## 4. Exact intervals at squarefree orders

Suppose $N$ is odd, squarefree and has at least two prime factors.
For $m\ge1$ put
$$
 K_p=\min\{2m+1,\ p(2\lfloor m/p\rfloor+1)\},\qquad
 K=\max_{p\mid N} K_p .
$$
Then $T_N(m)\le2K-1$. Equality holds if a maximizing $p$ satisfies
$p\nmid\binom{2t}{t}$ for $t=\lfloor m/p\rfloor$.

Here are details of the upper bound. For each $p$ there is a difference
map from two copies of $S^{2m+1}$ to $S^{2K_p-1}$ transforming by
$u^{-1}v$ under $C_p^2$. For the first choice of dimension use the
coefficients of the product of two complex polynomials of degree at
most $m$, conjugating the first input and normalizing the output.

For the second choice we give the frame argument. The associated scalar
line $\lambda$ over $S^{2p-1}/C_p$ satisfies $\lambda^{\otimes p}=1$.
In complex $K$-theory write $z=[\lambda]-1$. The direct sum $p\lambda$
has a nowhere-zero section by dimension, so its alternating exterior
sum gives $z^p=0$. Expanding $(1+z)^p=1$ gives $pz$ times a unit
equal to zero, since all intermediate binomial coefficients are
divisible by $p$ and $z$ is nilpotent. Thus $p\lambda$ is stably
trivial and is trivial. Indeed after adding trivial lines, cancel one
at a time by making the trivialization unitary and homotoping its last
column to a constant. The target sphere at each cancellation has
dimension at least $2p+1$.

The frame gives a unitary matrix $\rho(x)$ with $\rho(ux)=u\rho(x)$.
On unit $p$-blocks use $\rho(x)^{-1}\rho(y)e_1$. Extend by multiplying
by the two norms on normalized inputs, with value zero if either input
vanishes. Pad both original vectors to $t+1$ blocks of length $p$ and
sum the block outputs with indices adding to each fixed index from
$0$ to $2t$. At the sum of the last nonzero indices precisely one
contribution is nonzero. Normalize to obtain the claimed map.

The resulting difference map identifies $P_p$ with a pullback of the
standard cover of $L_p(K_p-1)$, hence $D_p(m)\le 2K_p-1$ by dimension.
Each $K_p\ge m+1$, with equality possible only for $p=m+1$. Thus
$K>m+1$. Apply (2) at $2K-1$ and then (1). For the lower bound write
$m=pt+j$ and take $u=pt+\min(j,(p-1)/2)$. Doubling $u$ has no carry
under the stated hypothesis, and $4u+1=2K_p-1$. Farber and Grant's
Theorem 11 applies directly at order $N$.

For example, let $p$ be the smallest prime factor, $R=N/p$,
$D=\mathrm{ord}_R(p)$, and for $h\ge0$ set
$$
 t=\sum_{i=1}^{R-1}p^{D(i+h)},\qquad M=p(t+1).
$$
Then $N\mid M$ and both $t$ and $t+1$ double without a base-$p$ carry.
For $1\le s\le (p+1)/2$ and $m=M-s$ one has $K_\ell=2M-\ell$ for
every prime $\ell\mid N$. Consequently
$$
 T_N(M-s)=4M-2p-1,\qquad T_N(M)=4M+1.
$$
The last equality uses the same lower bound at $u=M$ and
[Farber and Grant, Corollary 10](https://arxiv.org/pdf/0706.2497#page=6).
This gives infinitely many constant intervals followed by jumps of
exact size $2p+2$ at each such order.
