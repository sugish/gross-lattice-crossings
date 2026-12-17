# A lower bound after summing small groups of characters

In the [Mellin comparison](high-right-mellin.md#3-an-obstruction-to-taking-absolute-values-simultaneously)
one can keep the **entire height integral signed** and sum small groups
of characters before taking absolute values. A loss still occurs
for general coefficients. We quantify it on a single balanced block.

Use the [quadratic rows](strip-balanced-model.md#1-rows-and-weights)
after [removing rows with a cube factor](strip-cubefree.md). Put
$U=V=\sqrt P$, $H=P^{0.249875}$, $c_r\asymp P^{-0.000125}$ equal
to the density of the rounding condition in a period. Thus
$M_r\asymp c_r H^2$ and $\mathcal M=\sum_r M_r$.
In each row $q=q(r)$ let
$$
 D_\chi(s)=\sum_j V_{r,j}(s)\overline{\chi(-4j^2)},\qquad
 s_{uv}=(uv-Z_r)/Y_r,
$$
with the [actual input weights](strip-balanced-characters.md#1-a-projection-identity).
Use the box
$$
 u\in[U,1.01U],\quad u\equiv1\pmod4,\qquad
 v\in[1.05V,1.95V],\quad v\equiv3\pmod4 .
$$
Write $F_\chi$ for the matrix on this box with entries
$\chi(uv)D_\chi(s_{uv})$. Its dependence on the row is implicit.

**Proposition.** In each row retain the characters
$\operatorname{cond}(\chi^2)>P^{0.3745}$, optionally omitting up to
$P^{0.4}$ more characters. Prescribe any partition $\mathcal G_r$
of the retained set into groups of at most $S$ elements,
$1\le S\le P^{0.12}$. The omissions and partitions can vary with
the row and are fixed before choosing coefficients. There are real
signs $\alpha_u,\beta_v$, common to all rows, for which
$$
 \frac1{\mathcal M}\sum_r\frac1{\varphi(q)}
 \sum_{G\in\mathcal G_r}
 \left|\sum_{u,v}\alpha_u\beta_v \sum_{\chi\in G}F_\chi(u,v)\right|
 \ \gg\ \frac{P^{0.0001875-o(1)}}{\sqrt S}.                     \tag{1}
$$
The coefficients vanish off the box and can be chosen to trigger
none of the [large Mellin value tests](high-right-mellin.md) on this
block.

The left side includes division by $P$ in the normalization of the
bilinear problem. In particular it can grow by a power if
$S\le P^{0.000374}$. This includes summing conjugate pairs together
or grouping all twists by quadratic characters of the row modulus.
Equation (1) concerns a majorant for **arbitrary** coefficients.
It gives no lower bound on the fully signed sum or on this majorant
for the particular rough indicators of the prime test.

## 1. Norms and correlations on the hyperbola

Fix a row. Write $\|\cdot\|$ for the Frobenius norm and set
$E_\chi=\sup_s(|D_\chi(s)|+|D'_\chi(s)|)$. We have
$$
 \sum_{\chi\bmod q} E_\chi^4\ll q(c_r H)^2P^{o(1)},\qquad
 \sum_{\chi\bmod q}\|F_\chi\|^2\gg q\,UH\,c_rH .                 \tag{2}
$$
For the first estimate bound both suprema by integrals of the next
derivatives on a fixed compact interval, then use Hölder and
orthogonality. At each $s$ the contributing quadruples of allowed
positive $j_i$ have $(j_1j_2)^2\equiv(j_3j_4)^2\bmod q$ on units.
For each of $O((c_r H)^2)$ first pairs there are at most
$2^{\omega(q)}$ possible residues for $j_3j_4$. Each gives at most
one product since $25H^2<q$, with $P^{o(1)}$ factorizations.

For the second estimate the squares of the allowed $j$ are distinct
modulo $q$. Orthogonality gives the diagonal exactly for every unit
pair $u,v$. The sum of $C_r(j)W_1(j/H)^2$ on units is $\gg c_rH$
by [the progression count](strip-balanced-i.md#1-the-main-mass-and-common-divisors).
There are $\gg U$ unit choices of $u$. Given such a $u$ and $j$, an
interval of length $\gg H$ in the $v$ range has the $W_2$ factor
bounded away from zero, since $1.2P\le Z_r\le1.8P$ and
$Y_r/u\asymp H$. It gives $\gg H$ unit choices in the required
class modulo four. Indeed the nonunit count in each such interval
is $O(\sum_{\ell\mid q,\ \ell\ {\rm prime}}(H/\ell+1))=o(H)$ by
roughness. Also $\varphi(q)\asymp q$.
This proves (2). We always have $\|F_\chi\|^2\ll UH E_\chi^2$
by the support in $s$. Thus (2) and Cauchy retain the second lower
bound even after deleting $O(P^{0.4})$ characters. This covers the
low conductors too, since the number with $\operatorname{cond}(\chi^2)
\le P^{0.3745}$ is at most $2^{\omega(q)}\tau(q)P^{0.3745}$.

For $\chi\ne\chi'$ the matrix inner products satisfy
$$
 |\langle F_\chi,F_{\chi'}\rangle|
 \ll P^{o(1)} U\sqrt H\, E_\chi E_{\chi'} .                       \tag{3}
$$
To check this, let $\psi=\chi\overline{\chi'}$, nonprincipal modulo
$q$. For any fixed $C>0$,
$$
 \sum_{|n|\le CU}\max_{0\le h\le CH}
          \left|\sum_{n<w\le n+h}\psi(w)\right|^2
 \ll_C U H P^{o(1)}.                                            \tag{4}
$$
Indeed the [average over starting points](high-right-gram.md#2-an-average-over-all-starting-points)
for a fixed length $L\ll_C H$ costs $ULP^{o(1)}$. Here the conductor
is at most $q<U$, so the complete-period argument there applies
on any translated interval of length $O_C(U)$. Decompose each
prefix into at most one dyadic segment per scale, and use Cauchy.
At scale $L$ there are $O_C(H/L)$ possible translates of the
segment, giving (4).

Choose $0\le b<4$ with $3+bq\equiv0\bmod4$. Then $w=(v+bq)/4$
runs through consecutive integers and $\psi(v)=\psi(4)\psi(w)$.
For fixed $u$ the support has
$|w-(Z_r/u+bq)/4|\ll H$. Its starting point can be taken as
$n_u=\lfloor(Z_r/u+bq)/4-C_0H\rfloor$ for fixed large $C_0$.
These starting points have bounded multiplicity because
$Z_r/(4u^2)\asymp1$. Partial summation in $w$ costs
$O(E_\chi E_{\chi'})$ times the maximum prefix sum starting there.
The scale derivative of $s_{uv}$ is $O(1/H)$ and the support has
length $O(H)$. Taking absolute values over $u$, then using Cauchy
and (4), proves (3).

## 2. Grouping and choosing common coefficients

Put $F_G=\sum_{\chi\in G} F_\chi$, $N=UH\,c_r H$. By (3) the total
off-diagonal in $\sum_G\|F_G\|^2$ is bounded in absolute value by
$$
 P^{o(1)}U\sqrt H\, S\sum_\chi E_\chi^2
 \ll q N P^{o(1)} S/\sqrt H=o(q N).
$$
We used $S\le P^{0.12}$ and (2). With the same off-diagonal estimate
within one group, $\|F_G\|^2\ll UH\sum_{\chi\in G} E_\chi^2$.
Consequently
$$
 \sum_G\|F_G\|^2\gg qN,\qquad
 \sum_G\|F_G\|^4\ll S q N^2 P^{o(1)},\qquad
 \sum_G\|F_G\|\gg q\sqrt{N/S}\,P^{-o(1)},
$$
the last assertion by interpolation.

Choose two independent families of independent uniform signs on the
box. For every fixed complex matrix $F$, the second moment of
$\sum_{u,v}\alpha_u\beta_v F(u,v)$ is $\|F\|^2$ and the fourth
moment is at most $9\|F\|^4$. For the latter apply the one-variable
fourth-moment bound from pairing indices first in $\alpha$, then use
the triangle inequality in $L^2$ on the sum over rows of squared
linear forms in $\beta$, and pair indices again. Interpolation gives
expected absolute value at least $\|F\|/3$.
The same bound up to a constant holds with the indicator of the
simultaneous good event from the
[Mellin argument](high-right-mellin.md#3-an-obstruction-to-taking-absolute-values-simultaneously).
Its complement has probability smaller than any fixed inverse power
by the mesh and sign estimate there, so Cauchy bounds its cost by
$o(\|F\|)$.

Sum the expectations over all groups and rows. Since
$$
       \frac{\sqrt N}{M_r}\asymp
       \frac{\sqrt U}{H\sqrt{c_r}}\asymp P^{0.0001875},
$$
some common choice on the good event satisfies (1).
