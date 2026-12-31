# Prime-power reduction for sequential topological complexity of lens spaces

**Review draft v37.** This extends [the two-point argument](lens-sylow-v37.md).
It is a paper proof, with no claim of priority or Lean verification.
All sectional categories are reduced, so a bound $k$ allows $k+1$ open sets.

Let $L_N(m)=S^{2m+1}/C_N$ for the scalar action, and write
$T_{N,r}(m)=\mathrm{TC}_r(L_N(m))$ for path evaluation at $r$ equally
spaced times including the endpoints.

**Theorem.** For $N\ge2$, $m\ge0$ and $r\ge2$,
$$
 T_{N,r}(m)=\max_{p^a\parallel N}T_{p^a,r}(m).
$$

## 1. The comparison with a covering

Suppose $m\ge1$. Put $d=2m+1$, $X=L_N(m)$, $G=C_N$,
$B=X^r$, $\widetilde B=(S^d)^r$ and $D=G^{r-1}$. Write $G$ additively.
The quotient $P=\widetilde B/\Delta G\to B$ is the principal $D$-cover
associated to
$$
 \delta:G^r\longrightarrow D,\qquad
 (g_1,\ldots,g_r)\longmapsto(g_2-g_1,\ldots,g_r-g_1).
$$
Write $D_{N,r}(m)$ for its sectional category. Lifting a path to $S^d$
and taking the diagonal orbit of the tuple of evaluations gives a map
from the evaluation fibration to this cover over $B$. This is the map in
[Paul and Sen, Proposition 3.8](https://arxiv.org/pdf/1912.05141#page=7).
Thus $D_{N,r}(m)\le T_{N,r}(m)$.

We claim that for every $j\ge(r-1)d+1$,
$$
 D_{N,r}(m)\le j\quad\Longleftrightarrow\quad T_{N,r}(m)\le j. \tag{1}
$$
On a fiber the comparison is a map $F\to D$ inducing a bijection on
components. Indeed choose a representative lifted tuple of the specified
orbit. Fixing its first point selects a unique lift of each path in the
preimage of that orbit. Its successive lifted segments range independently
over path spaces between prescribed endpoints in $S^d$. Hence each
component has the homotopy type of $(\Omega S^d)^{r-1}$ and is
$(d-2)$-connected.

Take the $(j+1)$-fold fiberwise join. The map on fibers
$F^{*(j+1)}\to D^{*(j+1)}$ is $(j+d-1)$-connected. To see this,
use based CW models with a chosen point lying over the basepoint.
The join is naturally equivalent to the $j$-fold suspension of the
corresponding smash of $j+1$ factors, by collapsing the two cones
through the basepoints in each binary join. In reduced integral homology
the map on the original fibers is an isomorphism in degree zero and
both sides vanish in degrees $1$ through $d-2$. The degree-zero groups
are free. The reduced Künneth theorem therefore gives an isomorphism on
the joins through degree $j+d-2$, and surjectivity in degree $j+d-1$
because the target has dimension $j$. Both joins are simply connected
as $j\ge2$. Relative Hurewicz gives the asserted connectivity.

The map of joined total spaces has the same connectivity by the
homotopy exact sequences over the common base. Since
$\dim B=rd\le j+d-1$, a homotopy section of the joined cover lifts up
to homotopy to the joined evaluation fibration. Indeed the mapping
path replacement has $(j+d-2)$-connected fiber, so the lift extends
over every cell of $B$. The join criterion for sectional category
proves (1). See [García-Calcines and Vandembroucq, Theorem 2](https://arxiv.org/pdf/1106.4943#page=4)
and the [comparison in their proof of Theorem 3(a)](https://arxiv.org/pdf/1106.4943#page=6).

## 2. Detection on Sylow subgroups

In the same range of $j$,
$$
 D_{N,r}(m)\le j
 \quad\Longleftrightarrow\quad
 D_{p^a,r}(m)\le j\quad\text{for every }p^a\parallel N. \tag{2}
$$
The left condition means there is a $G^r$-map
$\widetilde B\to D^{*(j+1)}$, where $G^r$ acts on every target factor
by translation through $\delta$. This is the join criterion for the
principal cover, since an equivariant map factors through $\Delta G$.
For $H=C_{p^a}\le G$, restriction followed by the join of the
retractions $G^{r-1}\to H^{r-1}$ from the Chinese remainder theorem
gives the corresponding $H^r$-map. Conversely the latter map gives an
$H^r$-map into $D^{*(j+1)}$ by inclusion.

Now apply [Baris, Theorem B](https://arxiv.org/pdf/2612.29248#page=3).
The groups $H^r$ are the Sylow subgroups of $G^r$ for primes dividing
$N$, and the remaining Sylow subgroups are trivial. The domain is a
finite free $G^r$-CW complex by lifting a triangulation of $B$. The
join is a $G^r$-CW complex because a stabilizer of a simplex fixes
its vertices in their distinct factors. Its connectivity is at least
$c=j-1\ge1$, and $rd\le2j-1=2c+1$. This gives the global map.

## 3. Reaching the comparison range, including the prime two

Assume $N$ has at least two distinct prime divisors. Choose one, $p$,
such that $m+1$ is not a power of $p$, and put $M=p^a\parallel N$.
Some base-$p$ digit of $m$, at a position $i$ through its leading digit,
is less than $p-1$. Put $\ell=p^i\le m$. Adding $\ell$ to $m$ has no
carry, so $\binom{m+\ell}{m}$ is a unit in $R=\mathbb Z/M$.

Work at order $M$. In $H^*(BC_M;R)$ take $x$ given by the identity
homomorphism and $y=\beta x$ for the connecting map of
$0\to R\to\mathbb Z/M^2\to R\to0$, with first map multiplication
by $M$. Use the same letters after restriction to $L_M(m)$. By
[Farber and Grant, proof of Theorem 11](https://arxiv.org/pdf/0706.2497#page=7)
the classes $y^h,xy^h$ for $0\le h\le m$ form a free $R$-basis.
Here $y^{m+1}=0$, and $x^2=0$ for odd $M$, while $x^2=(M/2)y$
for even $M$. In particular $x^2=y$ at $M=2$. Freeness gives the
external product basis on the $r$-fold product by iterated Künneth.

The classifying map to $B(C_M^{r-1})$ pulls the coordinate classes
back to $x_i-x_1$ and $y_i-y_1$ for $2\le i\le r$, by additivity and
naturality of $\beta$. Its image in cohomology therefore contains
$$
 \prod_{i=2}^r (x_i-x_1)(y_i-y_1)^{m+e_i},
 \qquad e_2=\ell,\qquad e_i=0\quad(i>2).
$$
The coefficient of $y_1^\ell\prod_{i=2}^r x_i y_i^m$ is
$(-1)^\ell\binom{m+\ell}{m}$. Indeed each factor $i\ge2$ must have
odd degree, forcing the choice $x_i$ from its unique linear factor.
Then the powers of $y_i$ force every remaining choice of exponents.
Thus even a nonzero square of $x_1$ cannot cause cancellation.

The classifying map is consequently nonzero in cohomology in degree
$h=(r-1)d+2\ell$. If the cover had sectional category below $h$, its
classifying map would factor up to homotopy through the quotient of
the $h$-fold join of $C_M^{r-1}$, of dimension $h-1$. This proves
$$
 T_{M,r}(m)\ge D_{M,r}(m)\ge (r-1)d+2 .
$$

Finally set $k=\max_{p^a\parallel N}T_{p^a,r}(m)$. Both $k$ and $k-1$
are in the range of (1) and (2). The simultaneous bound at all prime
powers holds at $k$ and fails at $k-1$, proving the theorem.
For a single prime power the statement is immediate, and when $m=0$
all the spaces are circles.
