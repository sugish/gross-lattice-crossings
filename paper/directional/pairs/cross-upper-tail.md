# A signed divisor test using only large cofactors and coprime rows

Use the [prime columns](cross-weighted-prime.md) for the original
rounded rows. Write $d_{r,v}$ for the contribution of row $r$ to
$d_v$ with the **global** denominator $\mathcal M$, so
$d_v=\sum_r d_{r,v}$. All cofactors here are positive and odd.
Put $X=2P$, $L=\log X$ and fix
$$
 0<a<b<.376,\qquad y=.624+b,\qquad I=(X^a,X^y].
$$
Take [rows with $P^-(q(r))>R^{.24}=P^{.03}$](cross-quartic.md) and the usual lower
bound $R/(\log P)^{O(1)}$ for their number, $R=P^{1/8}$.

**Sufficient condition.** For any fixed
$$
               0<C<4\log\left(1+\frac{b-a}{.624}\right),           \tag{1}
$$
one can fix the smooth function below so that the following
inequality on an unbounded sequence of blocks would give $d_1\gg1$
on that sequence, hence $\gg\mathcal M/L$ prime inputs:
$$
 \boxed{\quad
 \sum_{\substack{r\ne s\\(q(r),q(s))=1}}
 \left(\sum_i\frac{D_{ri}D_{si}}{W_i}
                 -\frac{D_rD_s}{W}\right)\le C .\quad}          \tag{2}
$$
The pairs are ordered. This upper bound remains **open**.
Every tested input is composite. Even the centering term uses
only actual entries on $I$. The range may extend beyond $\mathcal M$,
since the test takes squares after grouping the cofactors.
For $a=.05$, $b=.374$ one can use $C=1.67$.
If $a>.028$, the equal-cofactor terms inside the products in (2)
can also be left out with an $o(1)$ change.

Choose $g\ge0$ smooth of compact support in $(a,b)$, of integral
one, with $\int_a^b(y-t)g(t)^2dt<4/C$. Put
$$
 F(t)=\int_t^\infty g(s)\,ds,\qquad
 \lambda_d=\mu(d)F(\log d/L),\qquad c(v)=\sum_{d\mid v}\lambda_d .
$$
Subdivide $I$ into successive multiplicative intervals of ratio
$1+P^{-.025}$, truncating the last one. Within each interval group
the cofactors by $\lfloor P^{.001}c(v)\rfloor$. Index the nonempty
groups by $i$ and set
$$
 H_i=\sum_{v\in i}1/v,\quad W_i=H_i+P^{-.028},\quad
 D_{ri}=\sum_{v\in i}d_{r,v},\quad D_r=\sum_iD_{ri},\quad W=\sum_iW_i.
$$
Both $W_i$ and $W$ are deterministic. The added mass will allow
removal of entire row pairs, including those in very small groups.

## 1. The signed test and its projection

The [first moment on multiples](cross-weighted-prime.md#1-a-first-moment-on-multiples)
at $Z=X^b$ applies, since $|\lambda_d|\le1$ and
$\lambda_d=0$ for $d>Z$. We have $c(1)=1$ and $c(v)=0$
for $1<v\le X^a$, by exact Möbius cancellation. Consequently
$$
             2-d_1=\sum_{v\in I}c(v)(d_v-2/v)+o(1).             \tag{3}
$$
We shall prove in §2 that
$$
       \sum_{v\in I} c(v)/v=o(1),\qquad
       \sum_{v\in I} c(v)^2/v=J+o(1),\quad
       J=\int_a^b(y-t)g(t)^2\,dt.                              \tag{4}
$$
The infimum of $J$ is $1/\log((y-a)/(y-b))$, by Cauchy and
smooth approximation to a constant multiple of $(y-t)^{-1}$.
This proves the choice of $g$ is possible under (1).

Write $D_i=\sum_rD_{ri}$, $\rho=\sum_iD_i/W$. We have $W\asymp L$
and $\rho\ll1$ since $\sum_v d_v\ll L$ by the logarithmic divisor
identity. Let $c_i$ be the average of $c$ with weights $1/v$ in
group $i$. Its pointwise error is at most $P^{-.001}$.
There are at most $P^{.026+o(1)}$ groups, since $|c(v)|\le\tau(v)$.
Thus $\sum_i c_i W_i=o(1)$ and $\sum_i c_i^2 W_i\le J+o(1)$ by
(4) and Jensen's inequality. Equation (3) gives
$$
 |2-d_1|^2\le (J+o(1))
    \left(\sum_i D_i^2/W_i-\frac{(\sum_i D_i)^2}{W}\right)+o(1) \tag{5}
$$
when the bracket is bounded. Indeed before squaring we have
$2-d_1=\sum_i c_i(D_i-\rho W_i)+o(1)$.

Each row has $D_r\le M_r\log X/\mathcal M\le P^{-1/8+o(1)}$.
For fixed $r$ the number of other rows with $(q(r),q(s))>1$
is $O(RP^{-.03})$ by the
[common-divisor degree bound](cross-upper.md#1-a-finite-partition).
Expanding the bracket in (5), each pair costs at most
$2P^{.028}D_rD_s$ in absolute value. The diagonal and all pairs
with noncoprime moduli therefore cost $O(P^{-.002+o(1)})$ in total.
This leaves exactly the expression in (2). Under (2), (5) gives
$d_1\ge2-\sqrt{JC}-o(1)>0$ with a fixed margin.

For the optional equal-cofactor removal, the
[individual modulus estimate](high-count.md#1-a-square-root-error-at-each-modulus)
applied at $v$ gives
$d_v\ll P^{o(1)}(1/v+P^{-.3746875})$.
A row with $(v,q(r))>1$ contributes nothing. The equal-cofactor
cost is bounded by $2P^{.028}\sum_{v\in I}d_v^2=o(1)$ for $a>.028$.

## 2. The harmonic norm

For odd squarefree $k\le Z$ set $t_k=\log k/L$ and put
$$
 A_k=\sum_{k\mid d}\frac{\lambda_d}{d},\qquad
 B_k=\sum_{k\mid d}\frac{\lambda_d\log d}{d},
$$
where $d$ is odd. Uniformly for these $k$,
$$
 \begin{aligned}
 A_k&=\frac{2\mu(k)}{\varphi(k)L}\big(g(t_k)+o(1)\big),\\
 B_k&=\frac{2\mu(k)}{\varphi(k)}
               \big(t_kg(t_k)-F(t_k)+o(1)\big).               \tag{6}
 \end{aligned}
$$
Here is a verification of uniformity. Define
$M(v)=\sum_{n\le e^v}\mu(n)/n$ and
$N(v)=\sum_{n\le e^v}\mu(n)\log n/n$ for $v\ge0$.
Both $M(v)$ and $N(v)+1$ decay faster than every negative power
of $1+v$, by the classical prime number theorem for Möbius sums
(e.g. [Lee–Leong, Theorem 1.1, (9)](https://arxiv.org/pdf/2208.06141#page=2))
and partial summation. The constants follow by taking the right
limit and first derivative of $1/\zeta(1+s)$ at $s=0$. Also
$\int_0^\infty M(v)\,dv=1$ by integrating up to $V$ to get
$VM(V)-N(V)$.

Restrict the two sums to $(n,2k)=1$, writing $M_k,N_k$.
Their terms are obtained by convolving $\mu(n)/n$ with $1/h$
on integers $h$ supported on primes dividing $2k$, then multiplying
by $\log n$ for $N_k$. These $h$ have total weight
$C_k=2k/\varphi(k)$ and logarithmic moment
$C_k\sum_{\ell\mid 2k}\log\ell/(\ell-1)\ll C_k\log L$,
by splitting the primes at $L$. Hence
$$
 \int_0^\infty M_k(v)\,dv=C_k,\qquad
 \int_0^\infty\left(v|M_k(v)|+|N_k(v)+C_k|\right)dv
                      \ll C_k\log L .
$$
Indeed a shift by $\log h$ costs $O(1+\log h)$ in each estimate,
including the initial interval $[0,\log h)$ and the additional
$\log h$ times the shifted $M$ in the second one.
Writing $d=kn$ gives
$$
 A_k=\frac{\mu(k)}{kL}\int_0^\infty g(t_k+v/L)M_k(v)\,dv .
$$
The same expression with $N_k$ gives $B_k-A_k\log k$.
The moment bounds and the bounded derivative of $g$ give (6).

Write $h_0=\gamma+\log2$.
Summing over all odd $v\le X^y$, including $1$, gives
$$
 \sum_v c(v)/v=\tfrac12((yL+h_0)A_1-B_1)+O(Z/X^y)=1+o(1)
$$
by (6). Expanding the square instead gives
$$
 \sum_v c(v)^2/v=\tfrac12((yL+h_0)S-T)+O(Z^2/X^y),\qquad
 S=\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]},\quad
 T=\sum_{d,e}\frac{\lambda_d\lambda_e\log[d,e]}{[d,e]} .
$$
Here $[d,e]$ is the lcm, the sums are odd, and $2b<y$.
By $(d,e)=\sum_{k\mid(d,e)}\varphi(k)$,
$$
 S=\sum_k\varphi(k)A_k^2,\qquad
 T=\sum_k\varphi(k)\left(2 A_k B_k-
 A_k^2\left(\log k+\sum_{\ell\mid k}\frac{\log\ell}{\ell-1}\right)\right).
$$
The second identity uses $\log[d,e]=\log d+\log e-\log(d,e)$
and differentiation at $s=1$ of
$m^s=\sum_{k\mid m} k^s\prod_{\ell\mid k}(1-\ell^{-s})$,
with $\ell$ prime.

Finally $\sum_{k\le x,\ k\ {\rm odd}}\mu^2(k)/\varphi(k)
=\tfrac12\log x+O(1)$. Indeed the Dirichlet series is
$\zeta(1+s)$ times an absolutely convergent product near zero,
with factor $1-2^{-1-s}$ at two and
$(1+\ell^{-s}/(\ell-1))(1-\ell^{-1-s})$ at odd primes.
The product has value $1/2$ at zero, so convolution with the
harmonic sum proves the estimate. By (6) and partial summation,
$$
 LS=2\int_0^b g(t)^2\,dt+o(1),\qquad
 T=2\int_0^b\left(tg(t)^2-2g(t)F(t)\right)dt+o(1).
$$
Since $2\int gF=1$, the full squared norm is $1+J+o(1)$.
Removing the term $v=1$ from both full sums proves (4).

## What the first moments on multiples cannot detect

There is a nonnegative comparison satisfying the
[first moments on multiples](cross-weighted-prime.md#1-a-first-moment-on-multiples)
**exactly and simultaneously** for every $0<b<.376$, with zero
prime column. Put
$$
 \mathcal P=\{p\ {\rm prime}: X^{.376}\le p\le X^{.624}\},\qquad
 S=\sum_{p\in\mathcal P}1/p=\log(78/47)+o(1)>\tfrac12
$$
by the prime number theorem. For sufficiently large $X$ and odd $v>1$ take
$$
 d_1^*=0,\qquad d_v^*=\frac{2}{v}\left(1+
              \frac{\mathbf1_{v\in\mathcal P}}S\right),\qquad
 d_{r,v}^*=\frac{M_r}{\mathcal M}d_v^*
$$
with the same proportional split at $v=1$. For every odd $d\le X^b$,
$$
 \sum_{\substack{v\le X^{.624+b}\\d\mid v}}(d_v^*-2/v)=0 .
$$
For $d=1$ the extra mass on $\mathcal P$ is exactly two.
For $d>1$ no changed column is a multiple of $d$.

The bound $\max_v v d_v^*=2+2/S<6$ is optimal among redistributions
of the missing two units that only **increase** the other columns,
are supported in $v\le X$, and preserve all these identities at
fixed $X$. Indeed, taking $b$ arbitrarily small forces all increases
into $v\le X^{.624}$. Taking $b$ arbitrarily close to $.376$ rules
out any prime factor below $X^{.376}$. Since $2(.376)>.624$, only
$\mathcal P$ remains. A bound $vd_v^*\le B$ permits at most
$(B-2)S$ additional mass there, forcing $B\ge2+2/S$.

Thus (3) holds with left side $2$ for every permitted choice of $g$.
The projection in §1 gives a bracket in (5) of at least $4/J-o(1)$
by Cauchy, and the proportional row masses permit the same
$O(P^{-.002+o(1)})$ deletions. Hence the left side of (2) for these
columns is at least $4/J-o(1)>C$.

This obstruction concerns only the stated first moments of the
**columns**. It does not realize these columns by a sequence on the
quadratic rows or give a counterexample to the underlying maximal
Type I estimate.
