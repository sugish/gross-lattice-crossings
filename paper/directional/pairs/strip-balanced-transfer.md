# A single Möbius average and a balanced Type II estimate

Write $x=2P$, $L=\log x$ and

$$
 \frac13<\theta\le\frac25,\qquad \nu=1-2\theta,\qquad
 \theta+\nu=1-\theta,\qquad 2\nu\ge\theta.
$$

The example used below is $\theta=19/50$ and $\nu=6/25$.
Sections 1–4 give a direct proof for rational $\theta$. Section 5
determines the optimal lower constant under the usual hypotheses of
[Ford and Maynard, *On the theory of prime-producing sieves*, v1](https://arxiv.org/pdf/2407.14368v1)
(FM), for real $\theta$ in the indicated interval.

## 1. Inputs and conclusion

Assume $\theta$ is rational and $a_n,b_n$ are nonnegative, supported
on $P<n\le x$. Set $w_n=a_n-b_n$, $B_P=\sum_p b_p>0$ with the sum
over primes, and

$$
 H(n)=\sum_{\substack{d\mid n\\d\le n^\theta}}\mu(d),
 \qquad M=\sum_{P<n\le x} w_n H(n).
$$

Write $\mathbf v(n)$ for the nondecreasing list of prime-factor
logarithms divided by $\log n$, including multiplicities. Put

$$
 T=\{(s_1,s_2,s_3):\nu<s_1\le s_2\le s_3<\theta,\quad
                              s_1+s_2+s_3=1\},
 \qquad I=\int_T\frac{ds_1\,ds_2}{s_1s_2s_3}.
$$

**Proposition.** Suppose that for sufficiently large fixed $A$,
depending only on $\theta$, we have

$$
 \left|\sum_{P^\theta<u\le\sqrt x}\sum_v
        \xi_u\kappa_v w_{uv}\right|\le B_P L^{-A}
 \quad (|\xi_u|\le\tau(u)^A,\quad |\kappa_v|\le\tau(v)^A)        \tag{II}
$$

for arbitrary complex coefficients. Then

$$
 \sum_p a_p \ \ge\ B_P+M-2\sum_{\mathbf v(n)\in T} b_n-o(B_P).
                                                               \tag{1}
$$

In particular, assume also that

$$
 \sum_{\mathbf v(n)\in T} b_n\le (I+o(1)) B_P,
 \qquad M\ge-(\kappa+o(1))B_P                                   \tag{2}
$$

for a fixed $\kappa\ge0$. Then $\sum_p a_p\ge(1-2I-\kappa-o(1))B_P$.
At $\theta=19/50$ this gives, for large $P$,

$$
                   \sum_p a_p\ge(0.905-\kappa) B_P .           \tag{3}
$$

Thus $M=o(B_P)$ suffices with $\kappa=0$. When $B_P\sim P/\log P$
one may use $M\ge-(\kappa+o(1))P/\log P$ instead. The first inequality
of (2) holds for $b_n=1$ by FM Lemma 4.6 with $q=1$, $y=x/2$,
or by the prime number theorem. No divisor moment of $w$, pointwise
bound on $b$, or separate estimate on repeated factors of $a$ is
required. In particular the argument allows $b_n\ll P^{0.13}$.
All estimates on a particular sequence remain external inputs.

## 2. The noncentral integers

Call an integer $n$ central if it has a divisor in
$[n^\theta,n^{1-\theta}]$. Otherwise, if $q\mid n$ is prime and
$q\le n^\nu$, pair each squarefree divisor $d\le n^\theta$ coprime
to $q$ with $dq$. Indeed $dq\le n^{\theta+\nu}=n^{1-\theta}$,
so noncentrality forces $dq<n^\theta$. These pairs exhaust the
nonzero terms and $H(n)=0$.

It remains to consider noncentral integers with all prime factors
above $n^\nu$. Every proper subsum of their normalized log list
avoids $[\theta,1-\theta]$. The only possibilities are as follows.

* A prime has $H=1$.
* With two factors one log is below $\theta$, the other above
  $1-\theta$, so $H=0$.
* With three factors all logs are below $\theta$, since two others
  already have sum above $2\nu\ge\theta$. This is precisely $T$.
  Each pair has sum above $1-\theta$, so
  $H(n)=1-\#\{q\text{ prime}:q\mid n\}$ is between $-2$ and $0$.
  This counts actual divisors, giving $-1$ on $q^2q'$ for distinct
  primes and $0$ on $q^3$.
* With at least four factors the two smallest logs have sum in
  $(2\nu,1/2]$, which is impossible.

Consequently (1) follows from $a_n\ge0$ once we show

$$
          \sum_{n\ {\rm central}} w_n H(n)=o(B_P).             \tag{4}
$$

## 3. Detecting a central divisor by blocks

Expand $H(n)$ as a sum over $de=n$ with $\mu(d)\ne0$ and
$d\le n^\theta$. Process $d$ and $e$ separately. On either side
list the primes in nondecreasing order with multiplicity. Keep each
prime above $n^\nu$ as a singleton. Group the remaining initial
segment greedily, taking each time the longest available initial
product at most $n^\nu$. The total number of blocks is bounded in
terms of $\nu$ alone. Every two consecutive small blocks have product
above $n^\nu$, so there are at most $2/\nu+1$ small blocks per side.
There are at most $1/\nu$ large singletons in all.

Here are exact tests on a putative list of small blocks $c_i>1$.
Write $P^+,P^-$ for largest and smallest prime factors. Require

$$
 c_i\le n^\nu,\qquad P^+(c_i)\le P^-(c_{i+1}),\qquad
 c_i P^-(c_{i+1})>n^\nu                                      \tag{5}
$$

where adjacent tests are used only when there is a next small
block. Require the large singleton primes to be above $n^\nu$ and
nondecreasing. On the $d$ side take strict order at every junction
and insert the factor $\mu(c)$ for every block $c$, including each
singleton. This imposes squarefreeness and gives exactly $\mu(d)$.
On the $e$ side order remains weak. The first two tests of (5)
put the factors in order within the size limit. The last ensures
that no further prime fits. If the next prime is large it already
exceeds the limit by itself. Thus the tests reconstruct the unique
greedy lists, also for repeated primes. A side equal to one has
the empty list.

**Claim.** The integer $n$ is central if and only if some subset
of these blocks has product in $[n^\theta,n^{1-\theta}]$.

Only the forward implication needs proof. Suppose no subset works.
A selection of actual prime factors chooses some large singletons
and some factors from small blocks. If the log mass of the chosen
large singletons exceeds $1-\theta$, the selection cannot work.
Otherwise that mass is below $\theta$. Starting there, add **all**
small blocks, one at a time. A first partial sum reaching $\theta$
would be at most $\theta+\nu=1-\theta$. This contradicts our
supposition. Thus even the full addition stays below $\theta$,
proving the claim.

For central $n$ the complementary subset also works. Choose the
first subset in a fixed ordering for which its product $u$ satisfies
$n^\theta\le u$ and $u^2\le n$. For each choice impose failure of
those two simultaneous tests at every earlier position. This is a
bounded Boolean combination of monomial inequalities, even if
several subsets give the same product. It counts each $(d,e)$
exactly once.

## 4. Separation and the integral bound

Fix the two list lengths, the small-block counts and the selected
subset of positions. Keep the range $P^\theta<u\le\sqrt x$ before
separating any cuts. Write $v=n/u$. Primality of the singleton
blocks and individual Möbius factors are one-variable weights.
The remaining cuts include (5), the order tests, $d\le n^\theta$,
and the tests selecting the first subset. Expand Boolean combinations
into a bounded sum of products of indicators. Rationality of $\theta$
makes each cut, after clearing denominators, a comparison of positive
integer monomials in the block variables and in $P^\pm$ of individual
blocks. Both monomials are at most $x^C$ for some fixed $C$.

Use the [Fourier separation of rational cuts](strip-double.md#2-one-sieve-weight-and-a-second-cancellation).
Indeed distinct monomial values have log difference of magnitude
at least $x^{-C}$. A smooth cutoff of the log difference can realize
either endpoint convention exactly by placing its transition on
the appropriate side of zero within this gap. Cut it off outside
$[-2C\log x,2C\log x]$. Its function and first two derivatives
have $L^1$ norms $O_C(L),O_C(1),O_C(x^C)$, respectively. Splitting
the frequency integral at $1$ and $x^C$ and integrating by parts
gives Fourier $L^1$ norm $O_C(L)$. Fourier inversion therefore
separates all tests with total cost $L^{O_\theta(1)}$ and no
approximation error.

For fixed frequencies each block has an individual coefficient
of modulus at most one. Summing over factorizations within the
chosen positions produces a coefficient of $u$ bounded by
$\tau(u)^{O_\theta(1)}$, and likewise for the complementary
positions and $v$. Indeed each block is a divisor of its side's
product, and the number of positions is bounded. Applying (II)
and integrating the twists proves (4) and hence (1).

For (3), the full triangle before ordering has projected area
$(3\theta-1)^2/2$ in the coordinates $\theta-s_1,\theta-s_2$.
Ordering divides this by six. Concavity of $\sum_i\log s_i$
bounds the product from below by its value $\nu\theta^2$ at the
vertices of the closed triangle. Therefore

$$
 2I\le\frac{(3\theta-1)^2}{6\nu\theta^2}
   =\frac{1225}{12996}<0.095\qquad(\theta=19/50).
$$

**Relation to Type I.** FM (I) with $\gamma=\theta$ bounds $M$
directly, since for each $d\le x^\theta$ the extra condition
$d\le (dm)^\theta$ is an interval in $m$. Sufficiently strong
logarithmic savings give $M=o(B_P)$ under FM (b.1). In the proof
of FM Proposition 7.22, Type I also enters through [Lemma 7.14](https://arxiv.org/pdf/2407.14368v1#page=46)
using Lemma 7.12 for the reduction of large prime variables to
products just before (7.19). Section 3
instead leaves those primes intact. A composite with a prime
$p\ge n^{1-\theta}$ already has $H=0$, as the sum is then
$\sum_{d\mid n/p}\mu(d)$. The transfer still needs control of
$M$ itself.

## 5. The optimal constant under the original FM hypotheses

Here $\theta$ may be real. Keep $\nu=1-2\theta$ in the definition
of $T,I$, and allow a Type II interval of width $\nu'$ with

$$
 \frac13<\theta\le\frac25,\qquad \frac{\nu}{2}\le\nu'\le\nu.
$$

For the lower constant of FM Definition 4.8 we have

$$
 C^-(\gamma,\theta,\nu')=
 \begin{cases}
 0 & 0<\gamma<\theta,\\
 1-2I & \theta\le\gamma\le1-\theta .
 \end{cases}                                                \tag{6}
$$

The second value is positive. Indeed $3\theta-1\le\nu$ gives
$2I\le\nu/(6\theta^2)<1/2$. Thus there is a jump at $\gamma=\theta$.
This optimality statement concerns the original FM class of
sequences. Additional information about a particular sequence
can give stronger bounds.

### The lower bound

Suppose $\theta\le\gamma\le1-\theta$. Proper subsums occur in
complementary pairs. Avoiding $[\theta,\theta+\nu']$ is therefore
equivalent to avoiding $[\theta,1-\theta]$, since the two reflected
intervals meet. The basic entries of an FM fundamental vector
(Definition 4.3) are below $1-\gamma\le1-\theta$ and hence below
$\theta$. Conversely any vector with positive entries below
$\theta$, sum one and no such forbidden subsum is fundamental,
since $\theta\le1-\gamma$. The equal triple is an example.

**Gap in the possible subsums.** No proper subsum $y$ can lie in
$[\nu/2,\nu]$. Each remaining entry $z$ satisfies
$y+z<\nu+\theta=1-\theta$, hence $z<\theta-y$. This bound
survives merging any two remaining entries. Indeed their sum
is below $2(\theta-y)\le1-\theta$, using $\theta\le2/5$ and
$y\ge\nu/2$. So it is below $\theta$, and adding $y$ still gives
less than $1-\theta$, hence less than $\theta$. Iteration gives
$1-y<\theta-y$, a contradiction.

Grouping fundamental entries into blocks preserves all subsum
exclusions. In FM (7.1), the grouped vectors in $\mathcal H$
have at least two entries, each at least $\nu'$ and hence strictly
above $\nu$ by the gap. Section 2 now gives exactly the pairs
$(s,1-s)$ with $\nu<s<\theta$ and the triples in $T$, up to
permutation. Each triple is fundamental, and each such pair
comes from $(s,(1-s)/2,(1-s)/2)$.

Take $g(\varnothing)=1$, $g((s))=-1$ for $\nu<s<\theta$, and
zero elsewhere. Any extra entries below $\nu'$ extending the
empty list or such a singleton in $\mathcal Z$ keep the combined
mass below $\theta$. The first partial sum reaching $\theta$
would otherwise be below $\theta+\nu'$. Taking suprema gives
$|\mathbf y|+\psi(\mathbf y)\le\theta\le\gamma$ on the support.
This verifies FM Definition 7.2, with strict inequalities allowed
by Definition 5.7. The convolution $\mathbf1\star g$ is zero on
pairs and $-2$ on triples, giving the stated lower bound by
[FM Theorem 7.3(a)](https://arxiv.org/pdf/2407.14368v1#page=37).

For clarity, in that theorem's proof one can again count actual
divisors in FM (7.13)–(7.15). For the split at $n^{\nu'}$ put
equality on the small side as in Proposition 7.22 with $\sigma=\nu'$.
In Lemma 7.21 this changes only interval endpoints. In the divisor
expansion in Proposition 7.22 a nonempty selected list can only be
a singleton. Among the ordered large primes $p_1\le\cdots\le p_k$
select $p_i$ only at its first occurrence, imposing the extra linear
cut $\log p_{i-1}<\log p_i$ if $i>1$. This is absorbed into the same
polytope before (7.19).

On a grouped vector the gap excludes an entry equal to $\nu'$.
The support inequality makes the divisor truncation redundant.
The Möbius sum over the part below $n^{\nu'}$ kills any integer
with such a prime factor. Otherwise the weight is one minus the
number of distinct primes with log in $(\nu,\theta)$, as in
Section 2. It lies between
$-2$ and zero on triples even with repeated primes. This suffices
for the lower bound without identifying repeated positions with
distinct divisors.

### Matching construction

Take $\eta=\nu<1-\gamma$ and the symmetric function below, zero
off the indicated regions and their permutations,

$$
 f_3=-1\ \text{on }T,\qquad
 f_2(s,1-s)=\log\frac{\theta}{1-s-\theta}
       \quad(\nu<s<\theta),\qquad f_1(1)=-2I.
$$

It is at least $-1$ and satisfies FM Definition 6.2(a),(b) by
the grouping description and the bound $1-s-\theta\ge\nu$ on
the pair region. For (6.2) with two or more fixed coordinates
of total mass at most $\gamma$ all contributions vanish. Indeed
every pair of entries of a contributing triple has sum above
$1-\theta\ge\gamma$. With one fixed coordinate $s\le\gamma$,
the large entry of a contributing pair cannot be fixed either.
The only nonzero case has $\nu<s<\theta$ and cancellation follows
from

$$
 \frac{f_2(s,1-s)}{1-s}=
 \int_{1-s-\theta}^{(1-s)/2}\frac{du}{u(1-s-u)}.
$$

With no fixed coordinate the three terms are $-2I,3I,-I$.
Indeed integrating the last identity against $ds/s$ distinguishes
one of the three coordinates and orders the other two. This proves
(6.2), so [FM Theorem 6.3(b)](https://arxiv.org/pdf/2407.14368v1#page=28)
gives the reverse inequality even with $b_n=1$ on the interval.

### Below the jump

When $0<\gamma<\theta$, the zero result is a case of
[FM Theorem 4.16](https://arxiv.org/pdf/2407.14368v1#page=17).
For the construction in Definition 6.2 take any nondegenerate
closed interval $J\subset(\gamma,\theta)$ and set

$$
 f_1(1)=-1,\qquad f_2(s,1-s)=
 \left(\int_J\frac{du}{u(1-u)}\right)^{-1}\quad(s\in J)
$$

with symmetry and zero elsewhere. The pairs are fundamental since
both entries are below $1-\gamma$ and avoid the forbidden interval.
Choose $0<\eta<\min J$. The empty constraint in (6.2) cancels by
normalization. No fixed entry of size at most $\gamma$ contributes.
Theorem 6.3(b) therefore gives $C^-=0$.
