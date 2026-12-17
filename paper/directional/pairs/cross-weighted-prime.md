# A constant threshold for shared cofactors

Use the prime columns $d_v$ of [the unweighted test](cross-cm-prime.md)
on the original rows. Thus $X=2P$, $Y=X^{.624}$, $D=X^{.376}$,
$L=\log P$, and, for all positive odd $v$,
$$
  d_v=\frac1{\mathcal M}\sum_r\sum_{p\ {\rm prime}}
    (\log p)\,\mathbf1_{(pv,q(r))=1}A_{r,pv}.
$$
Here $A_{r,n}$ is the [original input weight](strip-balanced-i.md)
before normalization and before any geometric exclusions.
Take a fixed $0<\delta<.376$ and put
$$
 Z=X^\delta,\qquad Y'=YZ,\qquad z=\sqrt Z .
$$
In this note $Z$ is a divisor level, distinct from the row centre $Z_r$.
All sums over cofactors $v$ are restricted to odd $v$.

**Proposition.** For $\delta=.0005$ the explicit nonnegative weight
$h$ in Section 2 satisfies $h(1)=1$, $h(v)\le\tau(v)^2$ and
$$
  \sum_{v\le Y'}h(v)d_v=4997+o(1).
$$
It would therefore suffice to have, on an unbounded sequence of blocks,
$$
    \sum_{3\le v\le Y'} v h(v)d_v^2 \ \le\ 9998-\eta            \tag{1}
$$
for some fixed $\eta>0$. This is an **open** upper bound involving
only composites. The permitted absolute excess above the comparison
value is still less than eight. The comparison value is now a
constant, so a sufficiently small fixed relative error would work.
In this example $Y'/\mathcal M\ll P^{-.000125+o(1)}$. Thus identical
entries in (1) cost $o(1)$, by the
bounded input weights, $h(v)\le P^{o(1)}$, and
$\sum_{p\mid n}\log p\le\log n$.

The first moment and the harmonic computation below allow the full
range $0<\delta<.376$. When $\delta\ge .000625$ the argument
just given no longer disposes of the diagonal in a sum of individual
squares. Section 3 links to the corresponding test on groups.

## 1. A first moment on multiples

For every fixed $A,B>0$,
$$
 \sum_{\substack{d\le Z\\d\ {\rm odd}}}\tau(d)^B
 \left|\sum_{\substack{v\le Y'\\d\mid v}}
                  (d_v-2/v)\right|\ll_{A,B,\delta} L^{-A}.       \tag{2}
$$
The cutoff $Y'$ is common to all $d$.

To prove (2), first include the higher powers with von Mangoldt
weight $\Lambda(u)$ in place of the prime weight. Write $v=dw$.
At a fixed $n$ divisible by $d$, summation over **all** $w$ with
$udw=n$ gives $\log(n/d)$. Apply the
[maximal Type I bound](strip-typei-nonzero.md) at $d$, by partial
summation on the row window. In the omitted range $w>Y'/d$ we have
$u<n/Y'\le D/Z$, so the same bound applies at $du\le D$ with the
independent endpoint $Y'/d$. The number of decompositions of $du$
and the external divisor weights are covered by fixed powers of
$\tau(du)$. The logarithms do not affect the power saving.
The [nonunit estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors)
allows the unit condition to be removed on the actual side before
comparison: all divisor weights on a given $n$ together cost $P^{o(1)}$.
The comparison $B_{r,n}$ has no unit condition.

For $n(t)=Z_r+Y_rt$, smooth summation in the single class modulo
four gives the following comparison expression in a row, divided by
$M_r$:
$$
 \frac1d\int W(t)\left(\log\frac{n(t)}d-
     \sum_{\substack{u<n(t)/Y'\\u\ {\rm odd}}}\frac{\Lambda(u)}u
                         \right)dt .
$$
The total progression error including the $d$ weights is
$O(P^{o(1)}D/Y_r)$, since each summation in the progression
costs $O(L/Y_r)$ and $du\le D$. As in
[the moving endpoint calculation](cross-cm-prime.md#1-the-first-moment-and-the-moving-endpoint),
the bracket is $\log(Y'/d)+\gamma+\log2+O_C(L^{-C})$ for arbitrary
fixed $C$, uniformly on the support. The Euler constant is $\gamma$.
Dividing by $d$ gives $\sum_{v\le Y',d\mid v}2/v$ up to
$O_C(L^{-C}/d+1/Y')$. These errors sum as required by taking $C$
large enough, since $\sum_{d\le Z}\tau(d)^B/d\ll L^{O_B(1)}$.

Finally remove $u=p^k$, $k\ge2$. They have $p^k>P/Y'=D/(2Z)$.
The [three ranges](cross-cm-prime.md#2-dropping-higher-powers-before-taking-the-square)
still apply with a refinement for small primes. Put $W_0=D/(2Z)$.
Keep the original unit condition when removing higher powers. In
particular $p\mid q(r)$ contributes zero, and for the remaining
$p$ the unrestricted count at $p^k$ bounds the unit-restricted count
from above with main term $M_r/p^k$ by
[the individual modulus bound](high-count.md#1-a-square-root-error-at-each-modulus).
At $p\le P^{.32}$ this main term
costs $O(M_r L W_0^{-1/2})$ in a row before the external divisor
weights. Indeed
$$
 \sum_{p}\sum_{k\ge2,\ p^k>W_0}p^{-k}\ll W_0^{-1/2}
$$
by bounding the inner sum by $2/W_0$ for $p\le\sqrt{W_0}$ and by
$2/p^2$ otherwise. The error costs $P^{.32+.1249375+o(1)}$.
The interval and global counts in the other two ranges are unchanged. Here the extra
$d$ weights cost only $P^{o(1)}$ per input, so all three ranges
save a power. This proves (2).

## 2. An explicit weight and its harmonic mass

On the odd squarefree integers up to $z$ use
[the upper sieve square](cross-bdh.md#4-arbitrarily-slowly-shrinking-bands-on-rough-factors)
$$
 C=\sum_k\frac1{\varphi(k)},\qquad y_k=\frac{\mu(k)}{C\varphi(k)},
 \qquad \lambda_d=d\sum_{k:\,d\mid k}\mu(k/d)y_k,\qquad
 h(v)=\left(\sum_{d\mid v}\lambda_d\right)^2 .
$$
Set $y_k,\lambda_k$ to zero off that support. In fact $|\lambda_d|\le1$:
for each odd squarefree $m\le z/d$ with $(m,d)=1$, the terms
$ma$ for $a\mid d$ contribute $d/(\varphi(d)\varphi(m))$ to $C$,
and all these terms are distinct as $(m,a)$ varies. This bounds
$C|\lambda_d|$ by $C$. Also $\lambda_1=1$.
Writing $h(v)=\sum_{l\mid v}c_l$ by grouping the pairs with
$[d,e]=l$ gives $l\le z^2=Z$ and $|c_l|\le\tau(l)^2$. Hence (2) gives
$$
 \sum_{v\le Y'} h(v)d_v=2H_h+O_A(L^{-A}),\qquad
 H_h=\sum_{v\le Y'}h(v)/v .                                    \tag{3}
$$

We compute the constant including the effect of the logarithmic
endpoint. Möbius inversion gives $\sum_{d:\,k\mid d}\lambda_d/d=y_k$.
For each odd squarefree $d\le z$,
$$
 \sum_e\frac{\lambda_e}{[d,e]}
   =\frac1d\sum_{k\mid d}\varphi(k)y_k
   =\frac{\mathbf1_{d=1}}C .
$$
Thus $\sum_l c_l/l=1/C$, and in $\sum_l c_l\log l/l$ the contributions
of $\log d+\log e$ vanish. The negative of this last sum equals
$$
 \sum_{p\ {\rm prime}}(\log p)
 \sum_{\substack{d,e\\p\mid d,\ p\mid e}}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_p(\log p)\sum_k\varphi(k)y_{[p,k]}^2
 =\frac1{C^2}\sum_m\frac1{\varphi(m)}
              \sum_{p\mid m}\frac{p\log p}{p-1}.                 \tag{4}
$$
The indices $m$ are odd squarefree up to $z$. The first equality
uses $\log(d,e)=\sum_{p\mid d,\ p\mid e}\log p$ and expansion of
$(d,e)$ in the denominator identity. In the last equality each
$m$ divisible by $p$ occurs at $k=m,m/p$.

For completeness $C=\frac12\log z+O(1)$. Indeed the Dirichlet series
of the odd squarefree coefficients $1/\varphi(m)$ equals
$\zeta(1+s)$ times
$$
 (1-2^{-1-s})\prod_{p>2}
 \left(1+\frac{p^{-s}-p^{-2s}}{p(p-1)}\right).
$$
The latter has absolutely summable coefficients even with a small
positive power weight and takes value $1/2$ at zero. Convolution
with the harmonic sum proves the estimate. In (4) the extra terms
beyond $\log m$ contribute $O(1/C)$ after division by $C^2$,
using $\sum_{m:\,p\mid m}1/\varphi(m)\le C/(p-1)$ and
$\sum_p(\log p)/(p-1)^2<\infty$. The $\log m$ term is
$(\frac14\log^2 z+O(\log z))/C^2=1+o(1)$ by partial summation.
Consequently
$$
 2H_h=\frac{\log Y'+\gamma+\log2}{C}
          -\sum_l\frac{c_l\log l}l+O(ZP^{o(1)}/Y')
      =\frac{2\log Y'}{\log z}+1+o(1).                          \tag{5}
$$

## 3. The test

For any nonnegative $h$ with $h(1)=1$, completion of the square gives
$$
 \sum_{3\le v\le Y'}v h(v)d_v^2
 =4H_h+4-4d_1+\sum_{3\le v\le Y'}v h(v)(d_v-2/v)^2
        +4\left(\sum_{v\le Y'}h(v)d_v-2H_h\right).
$$
For the weight above, $4H_h+4=4\log Y'/\log z+6+o(1)$ by (5).
At $\delta=.0005$ this is $9998+o(1)$. Hence (1) gives
$d_1\ge\eta/4-o(1)$ by (3), sufficient for
[the transfer to lattice witnesses](strip-balanced.md#3-transfer-to-primes-and-to-lattices).
No assertion about the signed high-conductor sum is needed.

For a sharper threshold with grouped cofactors and a treatment of
exceptional pairs of rows, see [the grouped test](cross-distinct.md).
[CrossWeightedPrime.lean](../../../lean/GrossCrossings/Directional/CrossWeightedPrime.lean)
checks the weighted square completion, the grouped inequality for
arbitrary positive group weights, and the numerical substitution.
The Type I application, the sieve and limiting constants, and the
asymptotic deductions here are on paper.
