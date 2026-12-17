# A common direction in every row and a moving cutoff

Use the [signed test](cross-upper-tail.md) and write
$\alpha_r=M_r/\mathcal M$, $\pi_r=d_{r,1}/\alpha_r$.
Here $X=2P$, $L=\log X$, and all cofactor sums use odd integers.
The individual first moments leave a common signed component in
every row if the prime column is empty. One can use several
different cutoffs to increase the constant in a **modified** test.

## 1. Uniformity in one row

For fixed $0<t<.376$ and $A,B>0$,
$$
 \sum_{\substack{d\le X^t\\d\ {\rm odd}}}\tau(d)^B
 \left|\sum_{\substack{v\le X^{.624+t}\\d\mid v}}
       (d_{r,v}/\alpha_r-2/v)\right|\ll_{A,B,t} L^{-A} .         \tag{1}
$$
Indeed every step of [the first moment on multiples](cross-weighted-prime.md#1-a-first-moment-on-multiples)
is uniform in one row except the global removal of high powers with
$p>P^{.4}$. Here only squares occur. For each $v\ll P^{.2}$,
the window $p^2v=Z_r+O(Y_r)$ gives a $p$-interval of length
$O(Y_r/\sqrt{Pv})$. By uniqueness of the row inputs and boundedness
of the weights, the number of possible entries is at most
$$
 \ll\sum_{v\ll P^{.2}}\left(1+P^{.249875}/\sqrt v\right)
       \ll P^{.349875}.
$$
All logs and divisor weights cost $P^{o(1)}$ and
$M_r\asymp P^{.499625}$. This proves (1).

In particular, with the interval $I$ and score $c$ of the signed test,
$$
       \sum_{v\in I} c(v)d_{r,v}
         =\alpha_r(2-\pi_r+o(1)) .                              \tag{2}
$$
Indeed $c$ vanishes on $1<v\le X^a$ and the signed harmonic sum
over $I$ is $o(1)$. The error is uniform in $r$. In frequency
language (2) is the derivative divided by $i$ at $u=0$ of
$\sum_{v\in I} d_{r,v}\exp(iu c(v))$, at Mellin frequency zero in
$v$. Even the difference quotient at $u=P^{-.001}$ costs only
$\alpha_r P^{-.001+o(1)}$ in error, since $|c(v)|\le\tau(v)$ and
$\sum_v d_{r,v}\le\alpha_r L$.

In the original groups, set $E_{ri}=D_{ri}-D_r W_i/W$ and let
$c_i$ be the harmonic average of $c$ in group $i$. Then
$\sum_i c_i E_{ri}=\alpha_r(2-\pi_r+o(1))$, since the score
rounding costs $O(P^{-.001}\alpha_r L)$ and
$\sum_i c_iW_i=o(1)$, $D_r/W\ll\alpha_r$. If there are no prime
entries, **every** row points in the same direction under this
projection. Cauchy on the sum of the rows forces the variance to
be at least $4/J-o(1)$, including after the allowed pair deletions.
Even perfect cancellation in the orthogonal complement alone could
not give the proposed upper bound in this case.

## 2. Orthogonal scores from different endpoints

Fix $0<a<b<.376$ and $m\ge1$. Write $\Delta=(b-a)/m$,
$t_j=a+j\Delta$, $y_j=.624+t_j$ for $0\le j\le m$.
For each $1\le j\le m$ take a nonnegative smooth probability
density $g_j$ compactly supported in $(t_{j-1},t_j)$, with
$F_j(t)=\int_t^\infty g_j(s)\,ds$. On the single interval
$I=(X^a,X^{y_m}]$ put
$$
 c_j(v)=\mathbf1_{v\le X^{y_j}}\sum_{d\mid v}\mu(d)F_j(\log d/L),
 \qquad c_*(v)=\frac1m\sum_{j=1}^m c_j(v).
$$
Each $c_j$ vanishes for $1<v\le X^{t_{j-1}}$. Thus (2) holds for
$c_*$ by (1) at the $m$ endpoints. Also
$$
 \sum_{v\in I}c_*(v)/v=o(1),\qquad
 \sum_{v\in I} c_*(v)^2/v=J_*+o(1),\qquad
 J_*=\frac1{m^2}\sum_{j=1}^m\int (y_j-t)g_j(t)^2\,dt.            \tag{3}
$$
To verify orthogonality let $j<k$. The common upper endpoint
in the inner product is $X^{y_j}$. Use the **mixed** version of
[the harmonic norm calculation](cross-upper-tail.md#2-the-harmonic-norm).
One must expand just the mixed term, since $2t_k<y_j$ can fail.
For the product of the two different coefficients the rounding error is
$O(X^{t_j+t_k-y_j})=O(X^{t_k-.624})$. More explicitly, in the
harmonic sum including one, the mixed $S,T$ satisfy
$$
 LS=2\int g_jg_k+o(1),\qquad
 T=2\int(t g_jg_k-g_j F_k-g_k F_j)\,dt+o(1)
$$
by the same individual divisor transforms and partial summation.
Since $\int(g_jF_k+g_kF_j)=1$, the full mixed sum is
$1+\int(y_j-t)g_jg_k\,dt+o(1)=1+o(1)$ by disjoint supports.
Removing $v=1$ gives $o(1)$ as required. The identical-score terms
in (3) have $2t_j<y_j$, so their individual calculations apply
without modification.

By approximating the constant $1/\Delta$ on each open interval in
$L^2$ with smooth probability densities, $J_*$ can be made
arbitrarily close to
$$
                    \frac{.624}{b-a}+\frac1{2m}.                 \tag{4}
$$
In particular for any fixed $C<4(b-a)/.624$ one may first choose
$m$ and then the functions so that $CJ_*<4$. At $a=.0005$,
$b=.3755$, $m=256$, the expression in (4) is $1.665953125<5/3$.
This permits $C=2.4$.

**Limit of this family of projections.** The infimum $.624/(b-a)$
of the limiting squared norm is sharp even allowing overlapping
supports. More precisely, take any fixed finite list of endpoints
$t_j\in(a,b]$, smooth probability densities $g_j$ compactly
supported in $(a,t_j)$, and real coefficients $\beta_j$ with
$\sum_j\beta_j=1$. Define the scores as above and put
$G=\sum_j\beta_j g_j$. The same mixed calculation, with no
disjointness assumption, gives the limiting squared norm of
$\sum_j\beta_j c_j$ on $I$ as
$$
 \begin{aligned}
 &\sum_{j,k}\beta_j\beta_k
     \int_a^b (.624+\min(t_j,t_k)-t)g_j(t)g_k(t)\,dt\\
 &\quad=.624\int_a^b G(t)^2\,dt+
    \int_a^b\int_t^b\left(\sum_{j:\,t_j\ge u}
                        \beta_j g_j(t)\right)^2du\,dt
       \ \ge\ \frac{.624}{b-a}.
 \end{aligned}
$$
Indeed where $g_j(t)g_k(t)$ is nonzero,
$\min(t_j,t_k)-t$ is the length of the common interval above $t$.
The last step uses $\int G=1$. This proves the optimal supremum
$4(b-a)/.624$ for the constant obtained by Cauchy with this
harmonic norm, by (4) and letting $m$ increase after taking limits
at fixed $m$. It gives no optimality claim for other methods.

## 3. A test with no subdivision by size

Group the cofactors in $I$ solely by
$\lfloor P^{.0001} c_*(v)\rfloor$, and take
$W_i=\sum_{v\in i}1/v+P^{-.0002}$. Use $D_{ri},D_r,W$ as in the
signed test for these new groups. The following upper bound along
an unbounded sequence would suffice for $d_1\gg1$ there:
$$
 \sum_{\substack{r\ne s\\(q(r),q(s))=1}}
       \left(\sum_i\frac{D_{ri}D_{si}}{W_i}-\frac{D_rD_s}{W}\right)
                \le C,\qquad C J_*<4 .                          \tag{5}
$$
Indeed there are at most $P^{.0001+o(1)}$ groups. The total
regularization and the rounding error in (2) after summing all
rows are $o(1)$. The same proportional centering and Cauchy
argument as in Section 1 bounds $|2-d_1|^2$ by $J_* C+o(1)$
under (5): the denominator for Cauchy is at most $J_*+o(1)$ by
(3) and Jensen, and the cost of restoring the same and noncoprime
rows is $O(P^{.0002-.03+o(1)})$ by
[the row degree bound](cross-upper.md#1-a-finite-partition).
This proves the implication. For $a>.0002$ one may also remove the
equal-cofactor terms at cost $o(1)$ by the individual modulus
argument in [the signed test](cross-upper-tail.md#1-the-signed-test-and-its-projection)
with $.0002$ in place of $.028$. Alternatively one can retain
$O(P^\sigma)$ size intervals, $0<\sigma<.0299$, by increasing
the regularization exponent above $.0001+\sigma$ and keeping it
below $.03$ for the same-row and shared-modulus deletions.

The bound (5) remains **open**. The score and the partition have
changed, so the improved constant does not apply to the original
single-cutoff test. The [redistribution onto prime cofactors](cross-upper-tail.md#what-the-first-moments-on-multiples-cannot-detect)
also satisfies (1) at every endpoint simultaneously. For that
comparison all rows have zero prime mass, so (5) fails.
