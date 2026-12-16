# Counting primes as the target approaches one sixth

Put $Z_p=B(p)/p$ and $t_n=1/6+1/(6n)$. The distribution at a
**fixed** threshold does not by itself say how often $Z_p$ falls below
a threshold that changes with $p$. We use the [uniform finite-size
estimate](rate.md) to address that question. All logarithms are natural.

## 1. An unconditional sparsity result

For **every fixed $C>0$** set

$$
 \mathcal A_C=\{p\text{ prime}:(Z_p-1/6)\log p<C\},\qquad
 A_C(X)=\#\{p\le X:p\in\mathcal A_C\}.
$$

**Theorem.** The reciprocal series on $\mathcal A_C$ converges, but
for every real $s<1$ the series $\sum_{p\in\mathcal A_C}p^{-s}$ diverges.
More precisely,

$$
 \liminf_{X\to\infty}
 \frac{\log(X/A_C(X))\log\log X}{\log X}
 =\frac{17\log 2}{24C}.
$$

Thus $\mathcal A_C$ has relative prime density zero but
$\limsup\log A_C(X)/\log X=1$. In particular

$$
 \boxed{\displaystyle\liminf_{p\to\infty}(Z_p-1/6)\log p=0.}
$$

Indeed the [common-plane construction](../limits/) gives
$B(p)\ge p/6$ eventually, and $\mathcal A_C$ is infinite for each
$C>0$. Equivalently, one can choose increasing primes with
$Z_p-1/6=o(1/\log p)$ by taking $C=1,1/2,1/3,\ldots$ in turn.

For every $\epsilon>0$ and **all** sufficiently large $X$ the
least-prime estimates give additional bounds in two ranges

$$
 A_C(X)\ge X^{5/12-\epsilon}\quad\text{if } C>17/10,
 \qquad
 A_C(X)\ge X^{211/250-\epsilon}\quad\text{if } C>85/24.
$$

The argument for the equality gives a relative asymptotic along a
subsequence. The [all-interval refinement](all-primes.md)
strengthens both lower bounds to $X^{1-o(1)}$ for every $C>0$.
It gives an exact expression for the upper limit and recovers a
limit using a uniform real-zero gap. No GRH or independence conjecture is used in Section 1.

### Uniform residue criterion

For an integer $n>20$ let $N_n$ and $M_n$ be the counts in
[the five-family formula](tail.md) with **inclusive** prime cutoffs,
so $N_n$ counts the primes in $A_n$ as defined in [the rate note](rate.md).
Here $A_n$ denotes that finite set of auxiliary primes, distinct from
the counting function $A_C(X)$.

For $p\ge(36n+1)^4$, either of $Z_p<t_n$ and $Z_p\le t_n$ is
equivalent to the following two disjoint possibilities. In both, require
$p\equiv1\bmod24$, positive $e_q=(-6p/q)$ at $5,11,31,59,79$,
and negative $e_q$ on $A_n$.

* Take $e_7=-1$, with no further conditions.
* Take $e_7=+1$ and negative $e_q$ also at $q\equiv17\bmod24$
  in the interval $n<q\le25n/7$.

Indeed the arithmetic test in [the tail proof](tail.md) is an equivalence
for the absence of any score at least $t_n$. All axes with such scores
are among $d\le36n$. Each eligible score is attained with a positive
correction by the fixed-axis argument at this size of $p$. In detail,
the classification at $d\ge300$ in [the spectrum proof](proof.md) is a
statement about $(d,p\bmod d)$. One may prove it using arbitrarily large
auxiliary primes in the class. The profiles themselves apply at the
actual prime as soon as $p\ge\max(4096,d^3)$, and the
[partner construction](long-axis.md) needs only $p\ge d^2$.
The cutoff here satisfies both bounds simultaneously for all $d\le36n$.
Conversely,
if all such scores are absent, the two error estimates in
[the rate note](rate.md) apply regardless of the sign at 7.
Thus a boundary score is always counted on the upper side.

### Moving the cutoff between integers

Write $E_p(v)$ for the same sign test at real $v>20$, using
**inclusive** upper cutoffs in all the prime counts. Its fraction
among the units of a common modulus is

$$
 F_{\rm open}(v)=2^{-9-N_v}(1+2^{-M_v}).
$$

This is the open version in [the tail proof](tail.md#which-side-of-an-atom).
As $v$ increases the sign constraints in each branch are nested.
In the second branch the entire class 17 runs up to $25v/7$.
The test changes only at the five families of thresholds in that proof.

Let $p\ge P\ge(36n+1)^4$, $R=36n$ and $\Delta=R^2/(32P)$.
Set $\eta=6n^2\Delta$ and take $20<v<v+\eta\le n$. Then

$$
 \mathbf1_{E_p(v+\eta)}
 \le\mathbf1_{Z_p<t_v}\le\mathbf1_{E_p(v)}.
$$

Indeed $E_p(v)$ rules out exactly the scores $\ge t_v$, by the same
finite local test. All such scores come from $d\le R$, with positive
correction less than $\Delta$. A score below $t_{v+\eta}$ stays
below $t_v$ because $t_v-t_{v+\eta}=\eta/(6v(v+\eta))\ge\Delta$.
For $d\le R$, pairs with an excess by norm $d$ have normalized first
excess at most $R/p<t_n$. For $d>R$ use the two ranges in the rate note.
This comparison handles moving thresholds even when no uniform
rational gap is available.

### Upper count

Let $Y=X^{1-1/\sqrt{\log\log X}}$ and
$n=\lfloor\log Y/(6C)\rfloor$. For $Y<p\le X$ membership in
$\mathcal A_C$ implies $Z_p<t_n$. Keep only the common requirements
of the two branches. With
$Q_0=24\prod_{q\in A_n\cup\{5,11,31,59,79\}}q$,
the allowed units form a fraction $2^{-8-N_n}$ of the unit group.
By the fixed-modulus prime number theorem at 24,

$$
 \log Q_0\sim17n/4,\qquad N_n\sim17n/(4\log n).
$$

Here $Q_0$ can exceed $X$. Its largest prime factor is $O(\log Q_0)$
and $\log X/\log Q_0\to24C/17>0$. Apply the integer bound of the
[coset proposition](smooth.md), with any fixed exponents straddling
this limit. The allowed units are a single coset, cut out by real
characters. Indeed the units modulo 24 have exponent two, and all
other conditions are quadratic signs. Counting even the composite
integers gives

$$
 A_C(X)\le Y+(1+o(1))X 2^{-8-N_n}
 \le X\exp\left[-\left(\frac{17\log2}{24C}+o(1)\right)
                   \frac{\log X}{\log\log X}\right].
$$

This proves the lower bound for the liminf of the logarithmic count. It also implies
$A_C(X)\ll X/(\log X)^2$. On each block $2^j<p\le2^{j+1}$
the reciprocal sum is therefore $O(j^{-2})$.

### Lower count for every large $X$

Here assume $C>17/10$. Use the first branch, strengthening the
condition at 2 as in
[the construction of the coset](rate.md). Write $Q_n$ for its modulus,
$h_n$ for the index. Thus $\log Q_n\sim17n/4$ and
$\log h_n=N_n\log2+O(\log n)$. Choose $\delta>0$ with $17(12/5+\delta)/24<C$ and put
$n=\lfloor4\log X/(17(12/5+\delta))\rfloor$. Every prime in
the coset up to $X$ lies in $\mathcal A_C$, since
$\log X/(6n)<C$ eventually. The [smooth-modulus least-prime
bound of Chang](https://arxiv.org/pdf/1201.0299#page=39) gives at
least one prime per allowed unit class below $Q_n^{12/5+\delta/2}\le X$
for large $X$. The classes are disjoint. We have
$\varphi(Q_n)/h_n=Q_n^{1-o(1)}$ since each of the $O(n/\log n)$ distinct
prime divisors costs at most a factor two in $\varphi(Q_n)/Q_n$.
Letting $\delta$ decrease proves the first all-$X$ bound.

For the refinement suppose $C>85/24$. Every prime of this coset up
to $Q_n^5$ belongs to $\mathcal A_C$ eventually, since
$5\log Q_n/(6n)\to85/24$.

We apply [Xylouris, dissertation, Lemma 6.2(a,b), pp. 86–87](https://d-nb.info/1017437416/34#page=87).
For each unit class $a$ modulo $Q=Q_n$, in the nonexceptional case
there is $u_a\in[Q^{4.22},Q^5]$ with
$\pi(u_a;Q,a)\gg u_a/(\varphi(Q)\log u_a)$. Take the zero threshold
in (a) from (b). In the exceptional case, part (b) supplies
$u_a\in[Q^{4.99},Q^5]$ with lower bound
$u_a^{1-\delta}/(\varphi(Q)\log u_a)$ for any fixed $\delta>0$,
once $Q$ is sufficiently large. Take $\delta=1/10$.
Since $4.99(1-\delta)>4.22$, both cases give at least a constant
times $Q^{4.22}/(\varphi(Q)\log Q)$ primes by $Q^5$.
The implied constant is uniform in $a$.

Sum over the $\varphi(Q)/h_n$ disjoint classes. Take $n$ maximal
with $Q_n^5\le X$. The moduli are nondecreasing and unbounded,
with $\log Q_{n+1}/\log Q_n\to1$, hence $\log Q_n\sim(\log X)/5$.
We obtain $A_C(X)\gg Q_n^{4.22}/(h_n\log Q_n)=X^{211/250+o(1)}$.

### Long intervals with a uniform prime number theorem

Return to **any** fixed $C>0$. We will prove along an unbounded
sequence of integers $j$ that, uniformly for

$$
 \exp(6Cj/\sqrt{\log j})\le X\le \exp(6Cj),\quad
 Y=X^{1-1/\sqrt{\log\log X}},\quad v(y)=\frac{\log y}{6C},
$$

one has the relative asymptotic

$$
 A_C(X)\sim\int_Y^X F_{\rm open}(v(y))\frac{dy}{\log y}.
 \tag{1}
$$

In particular, for any fixed relative tolerance the set of $X$ satisfying
that tolerance has upper logarithmic density one. Indeed the interval
displayed above accounts for a proportion $1-1/\sqrt{\log j}$ of the
logarithmic length up to its upper endpoint.

Use the following nested moduli, with the entire second branch included
and no increase of the power of 2,

$$
 q_j=24\prod_{\ell\in J\cup A_j\cup
 \{\ell\text{ prime}:\ell\equiv17\bmod24,\ j<\ell\le25j/7\}}\ell,
 \qquad J=\{5,7,11,31,59,79\}.
$$

Indeed class 17 now runs through $25j/7$. Thus $q_j\mid q_{j+1}$,
$\log q_j\sim(3+25/7+5+25)j/8=32j/7$, and the largest prime factor is
at most $25j$. Write $Q=q_j$.
[Klurman, Mangerel and Teräväinen, Lemma 12.3](https://arxiv.org/pdf/1909.12280#page=58)
applies with $\kappa=2C_0/\log\log(10Q)$, where $C_0$ is the sufficiently
large constant of that lemma. Indeed $\kappa<0.001$ eventually and
$25j<Q^\kappa$. For some absolute $c>0$, the product over all
characters modulo $Q$ is zero-free in

$$
 \Re s\ge1-w_j,\qquad |\Im s|\le Q,\qquad
 w_j=\frac{c}{\kappa\log Q},
$$

apart from at most one real simple zero. For infinitely many $j$,
the half-width $w_j/2$ has no zero at all. Otherwise choose a zero in
each late half-width. Since $q_j\mid q_{j+1}$, it persists under
induction to the next modulus. The new Euler factors are nonzero in
the region. As $w_{j+1}/w_j\to1$, the old zero lies in the next full
width. Uniqueness forces consecutive chosen zeros to coincide. A
constant zero in shrinking widths would be at 1, which is impossible.

Fix such a good $j$ and put $m=\lceil v(X)\rceil$, $q=q_m$.
Then $m\le j$, so $q\mid q_j$. A zero for the smaller modulus in
the half-width up to height $q$ would persist for the larger one.
Uniformly throughout the stated interval,

$$
 w_j\log q\gg\sqrt{\log j},\qquad
 \frac{\log X}{\log q}=\frac{21C}{16}+o(1).
$$

The [coset proposition](smooth.md) now applies with $Q$ there equal
to $q$ here, $w=w_j/2$ and fixed positive exponents straddling
$21C/16$. It gives, uniformly for $Y\le y\le X$ and all cosets $E$
defined by sign conditions modulo $q$ of index $h$,

$$
 \sum_{\substack{p\le y\\p\bmod q\in E}}\log p
 =(1+o(1))y/h.
 \tag{2}
$$

The short character sums in that proof are important. A prime number
theorem for individual residue classes would require a different
range of moduli.

### Summing the moving residue classes

Use the moving comparison with $n=m+1$ and $P=Y$. Thus
$\eta\ll_C(\log X)^4/Y=o(1)$. It suffices to count $E_p(v(p))$.
Indeed the tests at $v(p)$ and $v(p)+\eta$ can differ only at
$O_C(\log X)$ possible jumps, in intervals of $p$-length at most
$6CX\eta$ each by the derivative of $v$. This costs $X^{o(1)}$
integers. Including or deleting the primes up to $Y$ is also harmless
as shown below.

Treat each branch separately. No prime in $(Y,X]$ divides $q$.
All tests at $v(y)$ in the first branch select a coset of index
$2^{9+N_{v(y)}}$. In the second the index is $2^{9+N_{v(y)}+M_{v(y)}}$.
Partition $[Y,X]$ for each branch at the points where the index changes.
If the endpoints are $y_0=Y<\cdots<y_{s+1}=X$, write $h_i$ for the
index in interval $i$. The coset is fixed in each interior.
Then $h_{i+1}\ge2h_i$. In the second branch use the single class-17
cutoff $25v/7$ to avoid artificial subdivisions. Put

$$
 I=\sum_{i=0}^s (y_{i+1}-y_i)/h_i,\qquad
 S=\sum_{i=0}^s y_{i+1}/h_i.
$$

Using (2) at each end, the main term for the weighted count is $I$.
The sum of the errors is $o(S)$ plus $O_C(\log^2 X)$ for endpoint
conventions. The doubling of the index gives
$S\le I+Y/h_0+S/2$. Moreover
$I\ge(X-Y)/h_s$ and $\log h_s=O_C(\log X/\log\log X)$, so
$Y\log X=o(I)$. Thus the error is $o(I)$, including the possible
moving-cutoff discrepancies above. This argument does not require an
asymptotic on each short interval. The [Lean interval estimates](../../../lean/GrossCrossings/Directional/Doubling.lean)
give a total error of at most $\epsilon(3I+4Y/h_0)$ when the endpoint
errors are at most $\epsilon$ in relative terms, before the endpoint
convention adjustments. Remove the weights using
$\log y\sim\log X$ uniformly on $[Y,X]$. Adding both integrals and
absorbing the primes up to $Y$ proves (1).

In particular the lower estimate along these intervals gives

$$
 \log(X/A_C(X))\le (9+N_m)\log 2+O(\log\log X)
 =\left(\frac{17\log2}{24C}+o(1)\right)
   \frac{\log X}{\log\log X}.
$$

The earlier upper count proves the exact liminf. For $0\le s<1$
the partial sum dominates $X^{-s}A_C(X)$, which tends to infinity
along this sequence. Negative $s$ follow by comparison at zero.
This completes the unconditional proof for every fixed $C>0$.
The [Lean series criterion](../../../lean/GrossCrossings/Directional/Reciprocal.lean)
derives convergence exactly for $s\ge1$ given the logarithmic upper
bound and arbitrarily large counts above every fixed power below one.

## 2. Counting at a smaller scale under GRH

This section alone assumes RH for $\zeta$ and GRH for primitive
quadratic Dirichlet $L$-functions. Put $C_*=17\log 2/12$. For a fixed
$C>0$ let

$$
 D_C(X)=\#\{X<p\le2X:(Z_p-1/6)\log p\log\log p<C\}.
$$

**Conditional theorem.** Write $v(y)=\log y\log\log y/(6C)$ in
this section. For each fixed $C>0$,

$$
 D_C(X)=\int_X^{2X}F_{\rm open}(v(y))\frac{dy}{\log y}
 +O_C(\sqrt X\log^4 X).
 \tag{3}
$$

The error is smaller than the main term whenever $C\ge C_*$.
For $C>C_*$,

$$
 D_C(X)=X^{1-17\log2/(24C)+o(1)}.
$$

At $C=C_*$ one has the finer estimate

$$
 D_{C_*}(X)=\sqrt X\exp\left[\left(\tfrac12+o(1)\right)
       \frac{\log X\log\log\log X}{\log\log X}\right].
$$

First prove the stated orders of magnitude. Use either integer
$n=\lfloor\log X\log\log X/(6C)\rfloor$ or
$n=\lceil\log(2X)\log\log(2X)/(6C)\rceil$.
The condition $Z_p<t_n$ gives an upper count in the first case and
a lower count in the second. The uniform criterion applies since
$(36n+1)^4<X$ eventually.

Use modulus 24 times the product of all auxiliary primes of the two
branches. Denote it by $Q$. It satisfies $\log Q=O(n)$ and can exceed
$X$. Each branch is a single coset of a subgroup, of respective
indices $2^{9+N_n}$ and $2^{9+N_n+M_n}$. All characters in each
quotient are real, since units modulo 24 have exponent two and the
other conditions use quadratic signs.

For every character involved we have uniformly for $X\le y\le 2X$

$$
 \psi(y,\chi)=\mathbf1_{\chi\ {\rm principal}}y+
 O(\sqrt X\log^2(XQ)).
$$

Indeed, for a nonprincipal primitive quadratic character of discriminant
$\Delta$ the sum is the difference of the prime-ideal Chebyshev sums
for $\mathbb Q(\sqrt{\Delta})$ and $\mathbb Q$ by Euler products.
Use [Grenié and Molteni, Corollary 1.2](https://arxiv.org/pdf/1312.4463#page=3)
with degree at most two and $|\Delta|\le Q$. The stated zero hypotheses
give GRH for both Dedekind zeta functions. Inducing to modulus $Q$
costs at most $O(\omega(Q)\log y)$ from omitted prime powers. The
principal case follows from RH with the same omission. No estimate
requiring $X\ge Q$ enters.

Each coset indicator has a character expansion with absolute coefficient
sum one, by orthogonality on the quotient. Removing prime powers and
applying partial summation gives the following count for $Z_p<t_n$
in $(X,2X]$,

$$
 (\operatorname{Li}(2X)-\operatorname{Li}(X))
 2^{-9-N_n}(1+2^{-M_n})+O(\sqrt X\log^2(XQ)).
$$

Write $L=\log X$, $l=\log L$. For either choice of $n$, the
[fixed-modulus prime number theorem, Section 2](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
gives $N_n=17n/(4\log n)+O(n/\log^2 n)$. Hence

$$
 N_n\log2=\frac{17\log2}{24C}L
 \left(1-\frac{\log l+O(1)}{l}\right).
$$

The main term dominates the error even at $C=C_*$, where the positive
secondary term in its logarithm is $(1/2+o(1))L\log l/l$. The two
bounds for $D_C$ now agree to the precision stated.

For (3), apply the moving comparison with $P=X$ and
$n=\lceil v(2X)\rceil+1$. There are $O_C(\log\log X)$ jumps since
$v(2X)-v(X)=O_C(\log\log X)$ and the five sets of thresholds lie
in $\frac1{75}\mathbb Z$. The derivative $v'(y)\gg_C(\log\log X)/X$
bounds the total number of integers affected by the shift $\eta$ by
$O_C((\log X\log\log X)^4)$. Use the common modulus through $n$.
On each interval between jumps the coset is constant in each branch.
The character estimate above applies at both endpoints with an absolute
error $O(\sqrt X\log^2(XQ))$ per interval after partial summation.
Since $\log Q=O_C(\log X\log\log X)$, adding the errors, including
endpoint conventions, proves (3). For $C\ge C_*$ the lower sandwich
already dominates this absolute error.

The integral retains the jumps. The [endpoint comparison](dyadic.md)
shows why one cannot replace its integrand by a single endpoint
probability. The fixed-threshold law and Section 1 need no GRH.
