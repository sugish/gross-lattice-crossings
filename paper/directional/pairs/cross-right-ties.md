# Restoring the tied least-prime face with positive rectangles

Use the notation of [the signed comparison](high-lower.md),
$\theta=0.3759$, $a=\theta/2$, $\xi=1/20000$ and the very same
[inner boxes](strip-least-boxes.md). Keep all their coefficients.
We give an **alternative** test by appending positively weighted
rectangles. Its accuracy relative to the least-prime identity is
two-sided. This removes the cost of omitted terms in the alternative
test, without proving their cost small in the original one.

**Proposition.** For sufficiently small fixed $\epsilon$ and then
sufficiently small fixed $h$, the explicit additional sum $E$ below
satisfies
$$
             |F+E-S|\le \xi B_P
$$
for all sufficiently large $P$. For every fixed $\eta>0$, taking
$h$ sufficiently small also gives
$$
  \left|E_{\rm high}-\sum_n a_n D(n)\right|\le\eta B_P,            \tag{1}
$$
where $D$ is exactly the omitted count of
[the signed comparison, §1](high-lower.md#1-a-reverse-comparison-with-the-signed-sum),
with $a=0.18795$ and the chosen mesh. Define
$F^\star_{\rm high}=F_{\rm high}+E_{\rm high}$, using the same
[congruence projection](strip-balanced-characters.md#5-a-test-using-only-congruences)
on every rectangle. Put $C_T=\sum_{n\in T}(\omega(n)-1)a_n$, counting
distinct primes in $\omega$, and $A=\sum_{p\ {\rm prime}}a_p$.
Then
$$
 \left|F^\star_{\rm high}-\left(A-C_T-(1-2I)B_P\right)\right|
                    \le(\xi+o(1))B_P.                            \tag{2}
$$
In particular,
$$
 F^\star_{\rm high}\ge-11.5641 B_P,\qquad
 A-C_T\ge0.00074B_P\ \Longrightarrow\
 F^\star_{\rm high}\ge-0.925 B_P\ \Longrightarrow\
 A-C_T\ge0.00057B_P .
$$
The middle inequality is an open sufficient test for prime inputs.
It would give $A\ge0.00052 B_P$ even without an estimate on $D$.
It does not imply the corresponding lower bound for $F_{\rm high}$.

## 1. Definition and counting

Write $t_y=\log_P y$. Keep the original mesh with left-open,
right-closed cells. For the extra terms require $u=pj$ with distinct
primes $p<j$, and $v$ with two or three prime factors counted with
multiplicity. Let $q=P^-(v)$. Require $t_p,t_q$ to lie in the **same**
cell $J$ with left endpoint at least $a$. Use the original cells for
$t_u,t_v,t_p,t_q$. Retain exactly the boxes on which
$$
        t_u,t_v\ge\theta+h,\qquad t_u-t_p\le\theta
$$
hold everywhere on the closed box. Impose no comparison between
$t_p$ and $t_q$ inside $J$. For $x=u,v$ let $m_x$ be the number of
prime factors of $x$ in $J$, counted with multiplicity. Split each
side into sets by its own value of $m_x$. Use coefficient
$$
                    \frac{m_u}{m_u+m_v}
$$
on the resulting product of sets, multiplying $a_{uv}-b_{uv}$ in
$E$ or $W^{\rm high}_{uv}$ in $E_{\rm high}$. Both multiplicities
are positive and all prime factors exceed $P^a$. These are a fixed
finite number of rectangles with separate tests on each side.

Consider an integer $n$ with no repeated prime in its lowest occupied
cell $J$. Write $m$ for the number of primes of $n$ in $J$.
In the extra rectangles we must have $m\ge2$. For any given choice
of the $2-k$ primes of $u$ outside $J$, let $k=m_u\in\{1,2\}$ and
require $k<m$. Suppose for the moment that the other cuts do not
change as we vary the choice of the $k$ primes in $J$.

There are $\binom{m}{k}$ choices, weighted by $k/m$. Their sum is
$\binom{m-1}{k-1}$, exactly the number containing the actual least
prime of $n$. These are precisely the choices satisfying $p\le q$.
They fail the original closed-box order test, since $J$ has positive
width, and have $0\le t_q-t_p\le h$. Thus on this family the total
new coefficient equals the true omitted count. For example, when
three distinct primes share the first cell and $u$ takes two of them,
each of three choices has weight $2/3$, reproducing two choices
containing the true least prime. If $k=m$, there is no remaining
prime in $J$ and no order-test loss, so this case is excluded.

## 2. Error terms

Every integer contributing to either $D$ or the extra rectangles
has all prime factors above $P^a$, and has four or five factors
counting multiplicity. For $D$ this is proved in
[the majorant argument](high-lower.md#2-a-single-majorant-for-the-triple-and-the-omitted-terms).
All multiplicities of terms at an integer are bounded absolutely.

First omit integers having a divisor $l$ with
$|t_l-\theta|\le10h$. In this step consider only integers of the
preceding roughness. The cost in either sequence is
$O_\epsilon(h B_P)+o(B_P)$ by
[the rough-multiple argument](strip-least-boxes.md#2-an-upper-bound-for-rough-multiples).
The wider fixed multiple of $h$ is harmless. With
$\delta=0.376-\theta$ take $h<\delta/100$, so
$\theta+10h+\delta/4<0.376$, and count $O(h\log P+1)$ dyadic
blocks as before. This exception makes all the other cuts in
Section 1 invariant under choices inside $J$. Indeed the logarithms
of $u,v$ change by at most $2h$ and that of $j=u/p$ by at most $h$.
The closed-box tests use margins at most $2h$ beyond the actual
values, and $\theta(t_n-1)<h$ for large $P$. All of $u,v,j$
are divisors. In particular an occurrence of $D$ away from these
boundaries is lost only by the order test. If $t_p,t_q$ are in
different cells and $p\le q$, the original weak inequality holds
throughout the closed cells, even for consecutive cells.

If the lowest cell crosses $a$, a loss in $D$ still requires a
pair $p,q$ in this same cell, with $t_{pq}\le\theta+2h$.
Its cost is $O_\epsilon(h B_P)+o(B_P)$ by the second family
of the same rough-multiple argument, allowing $p=q$.
The extra rectangles omit this cell.

A repeated prime $\ell$ in the lowest cell satisfies
$a<t_\ell\le t_n/4+h<0.251$ for large $P$. Its square costs
$o(B_P)$ in total. For $a_n$ work first in a single unnormalized
row. By [the individual modulus estimate](high-count.md#1-a-square-root-error-at-each-modulus)
the cost of all these $\ell\nmid q(r)$ is at most
$$
   O(M_r P^{-a}+P^{0.251+0.1249375+o(1)})=o(M_r/\log P).
$$
For $\ell\mid q(r)$ one needs $\ell\mid j$ in the row input,
costing $O(H(H/P^a+1))$ for each of boundedly many primes.
For $b_n$ use $b_n\ll P^{0.13}$ and the ordinary square divisor
count $O(P^{1-a})$. Repetitions higher up do not affect the
binomial identity, since the choice outside $J$ is of a divisor,
not of a labelled occurrence.

It follows that the new sum on $a_n$ differs from
$\sum_n a_nD(n)$ by $O_\epsilon(h B_P)+o(B_P)$. Its $b_n$ part
is itself $O_\epsilon(h B_P)+o(B_P)$ since $pq\mid n$ and
$|t_p-t_q|\le h$, $t_{pq}<0.51$. Here both least primes in
the cell have logarithm at most $t_n/4+h$. The rough-multiple
bound on $b_n$ applies through $P^{0.70}$.
For the two-sided estimate use the proof of
[the signed comparison (2)](high-lower.md#1-a-reverse-comparison-with-the-signed-sum)
with the same small-prime budget $\xi B_P/2$. Choose $h$
sufficiently small that the sum of **all** remaining boundary
errors, including the new ones, is at most $\xi B_P/2$ for large $P$.
This proves the first assertion.

## 3. Projection and cost

Both factors exceed $P^{0.3759}$ and all coefficients are fixed
bounded products of indicators after splitting by $m_u,m_v$.
Thus the same [projection proof](strip-balanced-characters.md#5-a-test-using-only-congruences)
gives $E_{\rm high}=E+o(B_P)$ and hence (1) after choosing $h$.
Now (2) follows by the exact least-prime identity with the comparison
triple asymptotic, exactly as in
[the original comparison (6)](high-lower.md#4-returning-to-the-high-conductor-test).
The margins follow from $0.07432<2I<0.07437$ and $\xi=1/20000$.

Finally all prime factors on $T$ exceed $P^{1-2\theta}$ and
$1-2\theta>0.188$. The [odd Selberg square](high-lower.md#3-selberg-upper-bounds-using-odd-divisors)
with $Z_1=P^{0.188}$ is available by maximal Type I at $P^{0.376}$,
so $C_T/B_P\le2/0.188+o(1)$. This proves the unconditional bound by
$1+2/0.188-0.07432+1/20000<11.5641$.

## 4. The separate Selberg price after correction

The obstruction in [the separate pricing problem](cross-right.md#2-a-continuous-optimization-problem)
persists even if one can completely forget all four- and five-entry
profiles. In the corrected test **only** the three-entry profiles
remain. In the relaxed profile model the minimum cost of covering
them is exactly $2/0.188$, attained only with base value two and
zero extra function almost everywhere.

For clarity, put $\alpha=0.376$, $a_0=\alpha/2$,
$\nu=1-2\theta=0.2482$ and $w(t)=2/[t(\alpha-t)]$.
Let $B\ge0$ and let $g\ge0$ be measurable on $[a_0,\theta]$.
Require
$$
              B+g(u)+g(v)+g(y)\ge2
$$
whenever $u,v,y\in(\nu,\theta)$ sum to one, allowing ties of limiting
exponents. The price is $B/a_0+\int_{a_0}^\theta wg$.
Only $B<2$ needs proof. We will integrate the displayed constraints
against positive measures of total mass greater than $1/a_0$, while
using at most density $w$ over all three coordinates.

First take $(u,(1-u)/2,(1-u)/2)$ for $\nu<u<1/3$ with density
$$
       f(u)=\min\{w(u),\,w((1-u)/2)/4\}.
$$
This has mass above $4.94$. The remaining densities below and above
$1/3$ are respectively
$$
 L(u)=\max\{0,w(u)-w((1-u)/2)/4\},\qquad
 U(v)=\max\{0,w(v)-4w(1-2v)\}.
$$
Both are increasing on their respective intervals in the weak sense.
Use two more families with constant densities in the first variable.

| Range | Triple | Density |
| --- | --- | ---: |
| $0.3121<u<0.3200$ | $(u,u,1-2u)$ | 27 |
| $0.3001<u<0.3070$ | $(u,u+0.024,0.976-2u)$ | 32 |

All entries lie in $(\nu,\theta)$. Below $1/3$ the three occupied
intervals are disjoint. They have enough density since
$L(0.3121)>54$, $L(0.3001)>32$ and $L(0.3241)>32$.
Above $1/3$ both last coordinates exceed $0.36$, and even their
overlap costs at most $(27+32)/2<U(0.36)$.
It follows that
$$
 \int_{a_0}^\theta w g
 \ \ge\ (2-B)(4.94+27\cdot0.0079+32\cdot0.0069)>(2-B)/a_0.
$$
This proves the minimum. It is a statement about the stated
pointwise pricing rule, without any lower bound on the actual
three-prime mass.

Run **python -B -O cross-right-ties.py** for the finite counting
coefficients, the numerical constants and a rational lower sum for
the first family.
