# A least-prime tie invisible to maximal Type I

Use the actual [comparison weights](strip-balanced-model.md) $b_n$,
their class $3\bmod4$, row profiles and windows. Write $L=\log P$,
$x=2P$, $\alpha=0.376$, $\theta=0.3759$, $t_m=\log_P m$ and
$B_P=\sum_{p\ {\rm prime}}b_p\sim2P/L$.
Take the [least-prime identity](strip-least.md) at $\theta$,
the [original finite rectangles](strip-least-boxes.md) and
[their correction](cross-right-ties.md#1-definition-and-counting).
Here $S,F,F^\star=F+E$ denote the three unprojected linear forms
evaluated on a difference $\bar a-b$.

**Proposition.** There is an absolute constant $\lambda_0>0$
for the fixed input profiles with the following property. Choose
fixed $0<\lambda\le\lambda_0$ and $0\le\rho\le1$. There are
nonnegative weights $\bar a_n\ll L b_n$, preserving every row
total and every three-prime weight, with prime weights
$\bar a_p=(1-\rho)b_p$. For every fixed $B\ge0$,
$$
 \sum_{m\le x^\alpha}\tau(m)^B\max_{J\ {\rm interval}}
  \left|\sum_{n\in J,\,m\mid n}(\bar a_n-b_n)\right|
             \ll P^{1-0.001}/L.                                    \tag{1}
$$
For every mesh $0<h<10^{-6}$ with $hL\to\infty$, the **same**
weights give
$$
    S=F^\star=-\rho B_P,\qquad
    F=\left(-\rho-\lambda+O\big((hL)^{-1}\big)\right) B_P .          \tag{2}
$$
Use any fixed roughness exponent $0<\epsilon\le10^{-6}$ in the
rectangle definitions.

Thus the loss from a tie need not go to zero even as the mesh
goes to zero, under these inputs. For example take $\lambda<0.01$
and $\rho=0.925-\lambda/2$. The original and corrected tests lie
on **opposite sides** of $-0.925 B_P$ for large $P$, even though
the exact signed sum passes the test. Taking $\rho=0$ already
isolates a main-term loss with no changes at primes. These are
auxiliary sequences. We make no claim that they arise from the
quadratic parametrization or that they have its character projection.

## 1. Numbers available in a short interval

As in [the semiprime switch](strip-least-switch.md#1-local-supply)
write $b_n=c_r W((n-Z_r)/Y_r)$ in the required class on a row,
where $c_r=4PM_r/(\mathcal M Y_r)$ and $Y_r\asymp P^{0.749875}$.
Inside each row choose the same fixed subinterval of the profile
variable on which $W$ is bounded below by a positive constant.
Partition its image in the row into cells $J$ of length comparable
to $y=P^{0.748875}$. In these cells $b_n\asymp c_r$ in the class.
Every number used in this section is required to be $3\bmod4$.

Form a set $\mathcal N_J$ of products $n=p_1p_2p_3p_4\in J$ of
four primes. Use all dyadic intervals $(A,2A]$ contained in
$(P^{0.190},P^{0.192}]$, taking
$$
    A<p_1\le1.2A,\qquad 1.4A<p_2\le1.6A .
$$
Independently take $p_3$ in any full dyadic interval $(C,2C]$
contained in $(P^{0.205},P^{0.210}]$. In particular
$0.405<t_{p_4}<0.416$ for large $P$. All assignments are unique.

Uniformly in the cell, and also uniformly in a fixed prime $p$
in any of the three smaller positions, we have
$$
 \#\mathcal N_J\asymp y/L^2,\qquad
 \#\{n\in\mathcal N_J:p\mid n\}\ll y/(pL^2).                       \tag{3}
$$
For each fixed $A$ alone the first count is $O(y/L^3)$.

Here are details for the lower bound, where the single variable
$p_4$ is too short for a direct prime number theorem. For each
$(A,C)$ use a smooth weight supported inside $J$, obtained by
translating and rescaling a fixed nonnegative bump by the cell
width. The weighted count is $\gg y/L^4$ by the
[two long groups and a spare prime proof](strip-regular.md#2-prime-tuples-in-boxes)
with [the fixed class modification](strip-classes-b.md).
Specifically, the groups are $p_1p_2$ of scale $A^2\ge P^{0.38}$
and $p_4$ of scale $P/(A^2 C)\gg P^{0.405}$, with $p_3$ spare.
For $p_4$ take the bounded number of dyadic intervals covering
all possible values, counting each once. The relative window
length is now $\asymp P^{-0.251125}$. Truncate the Fourier integral
at $P^{0.27}$ by rapid decay, still below both group lengths.
On this range the mean squares are $\ll M^2 L$ for a group of
length $M$, by expanding the square with bounded multiplicities.
The spare-prime Perron proof works unchanged through this height,
since $C\ge P^{0.205}$ and the contour is truncated at $P^3$.
In particular the nonprincipal twist uses
[Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457#page=1)
for the fixed modulus four. Hence the sum equals half the
continuous integral with densities $du_i/\log u_i$ up to
$O(y/L^6)$. Integrating the fourth variable first shows that
the main term is $\asymp y/L^4$. There are $\asymp L^2$
choices of $(A,C)$.

For the upper bounds fix $p_1,p_2,p_3$. The last prime is
in an interval of length $\asymp y/(p_1p_2p_3)\gg P^{0.15}$.
The elementary upper sieve bounds its count by
$O(y/(p_1p_2p_3 L))$, as in
[the interval estimate](strip-least-switch.md#5-how-narrow-can-the-omitted-interval-be).
For each dyadic interval the prime reciprocal sum is $O(1/L)$.
Thus a fixed $(A,C)$ costs $O(y/L^4)$, and a fixed $A$ costs
$O(y/L^3)$. If a smaller prime is prescribed, it fixes one of
$A,C$, leaving $O(L)$ choices and two reciprocal sums, proving (3).

For each smaller prime $p$ used here there are
$\gg y/(pL)$ semiprimes $p\ell\in J$ with $\ell$ a prime.
These sets are disjoint, since the other prime exceeds $P^{0.78}$.
There are also $\gg y/L$ semiprimes in $J$ with smaller prime
in $(P^{0.38},P^{0.385}]$. Both claims follow by
[the local supply argument](strip-least-switch.md#1-local-supply)
with subdivision exponent $0.001$ and
[Thorner–Zaman, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2108.10878v2#page=2).
Indeed $0.748875-s>(1-s)7/12$ uniformly for $s\le0.385$,
so both reduced classes modulo four are available.

## 2. Matching the smaller prime divisors

In every chosen cell add $t L c_r$ at each $n\in\mathcal N_J$.
Choose a common $t>0$ making the total added at these products
$\lambda B_P$. By (3), the total for $t=1$ is comparable to
$\sum_r c_rY_r/L=4P/L$, so $t\asymp\lambda$.

* For each of the three smaller primes of a recipient subtract
  the same amount from the pool of semiprimes $p\ell$ for that
  prime in its cell, dividing the subtraction equally over the pool.
  By (3) the total demand on that pool is $O(t c_r y/(pL))$, so
  each donor loses at most $O(t c_r)$. A sufficiently small
  $\lambda_0$ ensures nonnegativity.
* Add twice the total recipient mass of the cell to its pool
  of semiprimes with smaller prime in $(P^{0.38},P^{0.385}]$,
  divided equally. This costs $O(t c_r)$ per semiprime.

Each unit added has thus cost three units and returned two more.
All nontrivial divisors $\le x^\alpha$ of a recipient are exactly
its three smaller primes, since even $p_1p_2>P^{0.38}$.
Each donor has just its named prime in that range. Neither factor
of a semiprime receiving the last increment is in the range.
Hence the change sums to zero on multiples of **every** tested
modulus in every full cell, including modulus one.

For the interval maximum, at most two cut cells per row matter
for any one modulus. At modulus one their cost per row is
$O(t c_r y/L)$, and at a nontrivial modulus that occurs, necessarily
a prime $p$, it is $O(t c_r y/(pL))$. The latter sum over the
allowed primes costs $O(t c_r y/L)$ by Mertens' theorem.
This proves (1) for the change just made.
Independently apply the fraction $\rho$ of the
[prime-to-semiprime redistribution](strip-least-switch.md#2-exact-redistribution-before-thinning)
with the same subdivision exponent and band $(0.38,0.385]$.
Only primes lose weight in this second change, and it also satisfies
(1) and preserves row totals. Both changes leave all triples intact.

## 3. Computing the signs

Every donor has coefficients zero in $S,F,F^\star$. Each changed
semiprime with both factors above $P^{0.38}$ has coefficient $-1$
in all three tests, with the two half-weight orientations in the
rectangle tests. A prime has coefficient zero.

For a four-prime recipient the exact positive contributions to $S$
are $u=p_1p_2$ and $u=p_1p_3$. Indeed $p_4$ is too large to be
the second prime in $u$ and already $p_2p_3$ exceeds the cutoff
on $u/p_1$. All product-size and partner cutoffs have fixed slack
greater than $10^{-4}$. The first contribution is always retained
in $F$. The second is retained exactly when $t_{p_1},t_{p_2}$
are in different cells of the log mesh. In a tie the correction
adds $1/2$ each for $u=p_1p_3,p_2p_3$. Thus the coefficient in
$F^\star$ always equals two.

Only $O(1/h)$ dyadic intervals in the first band can straddle
a mesh edge, and each such $A$ has at most $O(y/L^3)$ recipients
per cell. Their relative mass is $O(1/(hL))$ by (3).
The first redistribution therefore changes $S,F^\star$ by zero
and $F$ by $(-\lambda+O(1/(hL)))B_P$. The second changes all three
by $-\rho B_P$. This proves (2).

The separation can also be made sparse, allowing $o(B_P)$ errors
in (2). Round independently to zero or $K=P/\mathcal M$ with
means $\bar a_n$, which are at most $O(L)b_n<K$ for large $P$.
The [simultaneous rounding proof](strip-least-switch.md#3-a-sparse-version)
applies because the means on multiples of $m\le x^\alpha$
are unchanged globally by the exact cancellations. Its maximal
Type I error is $P^{0.8756875+o(1)}$, within (1).
The signed identity controls $S$ after also testing primes and the
three fixed triple multiplicities in the same concentration argument.
For $F,F^\star$ use [uniform bilinear rounding](strip-least-switch.md#4-simultaneous-bilinear-control-after-thinning)
at exponent $0.3759$. Both sides of every rectangle exceed
$P^{0.3759}$, and even varying $h$ with $hL\to\infty$ requires only
$O(L^4)$ rectangles for each mesh. The rounding bound holds at once
for every choice of coefficient vectors. Thus some sparse outcomes
of size $(1+o(1))\mathcal M$ preserve the separation.
