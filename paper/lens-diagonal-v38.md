# The diagonal covering and two-point planning on a lens space

**Review draft v38.** This is a paper argument without a Lean verification
or a priority claim. All sectional categories are reduced. A bound $k$
permits $k+1$ open sets.

Let $N\ge2$, $d=2m+1$, $X=L_N(m)=S^d/C_N$ for the scalar action,
and $T_{N,r}(m)=\mathrm{TC}_r(X)$. Denote by $D_{N,r}(m)$ the sectional
category of the covering
$$
 (S^d)^r/\Delta C_N\longrightarrow X^r .
$$
For $m\ge1$ this is the diagonal covering from the universal cover,
with deck group $C_N^{r-1}$ given by differences from the first coordinate.

**Theorem.** For every $m\ge1$ and $N\ge2$,
$$
 D_{N,2}(m)=T_{N,2}(m).
$$
For $r\ge3$ the same equality holds unless possibly $N=p$ is prime,
$m+1=p^u$ with $u\ge2$, and
$$
 D_{p,r}(m)=(r-1)d,\qquad D_{p,2}(m)>d .
$$
The argument does not assert that such exceptions occur.
A [conditional BP calculation](lens-one-carry-v38.md) addresses a
further range of the remaining parameters.

## 1. The comparison range and a one-carry test

Write $D_r=D_{N,r}(m)$ and $T_r=T_{N,r}(m)$. The general map from
evaluation to the diagonal cover gives $D_r\le T_r$, as in
[Paul and Sen, Proposition 3.8](https://arxiv.org/pdf/1912.05141#page=7).
For comparison, [Minowa, Lemma 6.7](https://arxiv.org/pdf/2612.15373#page=17)
gives the estimates within one for two inputs at odd prime order.
The [sequential comparison, §1](lens-sylow-sequential-v37.md) gives
$$
 D_r\le T_r\le\max\{D_r,(r-1)d+1\}. \tag{1}
$$
Indeed the map on evaluation fibers is the component map, with each
component homotopy equivalent to $(\Omega S^d)^{r-1}$. On the
$(j+1)$-fold join it is $(j+d-1)$-connected. The ordinary join
homology formula gives isomorphisms below degree $j+d-1$ since the
components are $(d-2)$-connected and the degree-zero groups are free.
The target has dimension $j$, so relative Hurewicz applies for $j\ge2$,
when both joins are simply connected. Thus the joined cover's section
lifts up to homotopy for $j\ge(r-1)d+1$, by dimension $rd$ and the
[join criterion](https://arxiv.org/pdf/1106.4943#page=4).

We recall a cohomology test for the covering itself. Take $R=\mathbb Z/N$,
let $x\in H^1(BC_N;R)$ be the identity character and $y=\mathfrak b x$ for
the Bockstein of $0\to R\to\mathbb Z/N^2\to R\to0$. Write the same
letters on $X$. By [Farber and Grant, proof of Theorem 11](https://arxiv.org/pdf/0706.2497#page=7),
$y^i,xy^i$ for $0\le i\le m$ form a free basis. For even $N$,
$x^2=(N/2)y$, and for odd $N$, $x^2=0$. The classifying map of the
cover pulls the coordinate generators back to $x_i-x_1,y_i-y_1$.
For $0\le\ell\le m$, consider
$$
 (y_2-y_1)^\ell\prod_{i=2}^r (x_i-x_1)(y_i-y_1)^m .
$$
In the external product basis the coefficient of
$y_1^\ell\prod_{i=2}^r x_i y_i^m$ is
$(-1)^\ell\binom{m+\ell}{m}$. Each $i\ge2$ needs odd degree,
which forces the choice $x_i$ and rules out contributions from powers
of $x_1$ even when $x_1^2\ne0$. A classifying map for a cover of
sectional category at most $j$ factors up to homotopy through the
$j$-dimensional quotient of the $(j+1)$-fold join of the deck group.
Consequently
$$
 N\nmid\binom{m+\ell}{m}
 \quad\Longrightarrow\quad D_r\ge(r-1)d+2\ell . \tag{2}
$$
In particular $D_r\ge(r-1)d$.

If a prime $p\mid N$ has $m+1$ not a power of $p$, choose a digit
of $m$ below $p-1$ through its leading position, say at place $i$.
Then $\ell=p^i\le m$ adds without a carry. Otherwise $N=p^a$ and
$m+1=p^u$ for $u\ge1$, because $m+1>1$ cannot be a power of two
different primes. If $a\ge2$, take $\ell=p^{u-1}$. The addition to
$m=p^u-1$ makes exactly one carry, so the binomial has valuation one
by Kummer's theorem. In both cases (2) and (1) give $D_r=T_r$.
It remains to examine $N=p$ and $m+1=p^u$.

## 2. Cancelling the two axis degrees

For two points only $D_2=d$ needs attention, by (1) and (2).
Let $G=C_N$ in multiplicative notation and $J=G^{*(d+1)}$.
The join criterion supplies a map $(S^d)^2\to J$ transforming
by $u^{-1}v$ under $(u,v)\in G^2$. Indeed a section of the joined
principal cover is equivalent to such a map, with the group labels
chosen to transform by left multiplication. The spaces $J$ and $S^d$
are free $d$-dimensional $G$-CW complexes and $(d-1)$-connected.
For $S^d$ lift a triangulation of $X$. Equivariant maps in both
directions exist by extending over representatives of the cell orbits.
One may prescribe values on a free orbit of vertices. Composing with
$J\to S^d$ gives
$$
 F:S^d\times S^d\to S^d,\qquad F(ux,vy)=u^{-1}v F(x,y).
$$
The use of maps of spheres is related to the axial and skew maps in
[Minowa, §§2–3](https://arxiv.org/pdf/2612.15373#page=4).
The following degree adjustment is needed because the source and
target of each axis map have the same dimension.

Let $\alpha,\beta$ be the degrees of the restrictions to the first
and second axes. Each axis descends to a map $X\to X$, inducing
inversion and identity on $\pi_1$, respectively. Its degree agrees
with the degree upstairs since the quotient map has degree $N$.
The generator $xy^m$ of top cohomology over $R$ transforms by the
$(m+1)$-st power of the multiplier on $x$, by naturality of the
Bockstein. Thus
$$
 \alpha\equiv(-1)^{m+1},\qquad \beta\equiv1\pmod N .
$$
Here $N=p$ and $m+1=p^u$, so $\alpha\equiv-1$ for odd $p$ and
also modulo two.

For every integer $e\equiv1\bmod N$ there is a $G$-equivariant
self-map $R_e$ of $S^d$ of degree $e$. Replace the first coordinate
$z$ by $z^e$ if $e>0$ and by $\overline z^{\,|e|}$ if $e<0$, keep
the remaining coordinates and normalize. The first coordinate circle
winds $e$ times, and at the $|e|$ preimages of its first unit vector
the transverse derivative is the identity. The local signs are
therefore all $\operatorname{sign}(e)$.

Set $F_0(x,y)=F(R_\beta x,R_{-\alpha} y)$. This is still a difference
map. Its axis degrees are $\alpha\beta$ and $-\alpha\beta$. The map
$x\mapsto F_0(x,-x)$ has degree zero, since the top cohomology
generator of the target pulls back to the sum of the two axis terms
and the antipodal map on $S^d$ has degree $+1$. This map is
$G$-invariant, so it descends to $X\to S^d$ of degree zero.
By the Hopf degree theorem it is nullhomotopic. Equivalently
$[X,S^d]\cong H^d(X;\mathbb Z)$ by cellular obstruction theory and
$X$ is closed, connected and orientable. Let $H(x,s)$ be the lifted
invariant homotopy from $F_0(x,-x)$ to a fixed pole $z_0\in S^d$.

## 3. Homotopy extension and a planner at the dimension threshold

We arrange $F_1(x,-u x)=u z_0$ for every $u\in G$ by equivariant
homotopy extension. Here is an explicit extension on disjoint tubes.
Choose $0<\varepsilon<1$ with $2\varepsilon<|u-v|$ for distinct
$u,v\in G$. On $\|y+u x\|\le\varepsilon$ the label $u$ is unique.
At time $s$ put $\theta=2s(1-\|y+u x\|/\varepsilon)$. Use
$$
 \begin{cases}
 F_0\!\left(x,\dfrac{(1-\theta)y-\theta u x}
                         {\|(1-\theta)y-\theta u x\|}\right),
       &0\le\theta\le1,\\[6pt]
 uH(x,\theta-1),&1\le\theta\le2 .
 \end{cases}
$$
The two nearby unit vectors being interpolated are never antipodal.
The formulas agree at $\theta=1$ and glue to the unchanged $F_0$
outside the tubes. Under $(a,b)\in G^2$ the label becomes $a^{-1}bu$
and the distance is unchanged, giving equivariance throughout.
At $s=1$ this gives the stated $F_1$.

Choose $g_0\ne1$ in $G$. Compose $F_1$ with an equivariant map
$S^d\to J$ sending $z_0$ to the vertex $g_0$ of the first join factor,
using a triangulation with the orbit of $z_0$ among its vertices.
The $d+1$ positive-weight domains descend to an open cover of $X^2$.
In each such domain the corresponding vertex label $g$ is locally
constant upstairs. For a lifted pair $(x,y)$ use the projection to $X$
of the normalized path
$$
 s\longmapsto \frac{(1-s)x+s g^{-1}y}{\|(1-s)x+s g^{-1}y\|},\qquad 0\le s\le1 .
$$
The sole forbidden case would be $y=-g x$. At such a point the
only positive label is $g g_0\ne g$, a contradiction. Replacing
$(x,y)$ by $(a x,b y)$ replaces $g$ by $a^{-1}b g$ and multiplies
the whole path by $a$. The projected paths therefore give continuous
planners on the quotient, with the required endpoints. This proves
$T_2\le d=D_2$. No multiplication with a homotopy unit on $X$ was
assumed.

## 4. Higher inputs and the circle convention

If $D_2=d$ then $T_2=d$ by the theorem, and
$$
 (r-1)d\le D_r\le T_r\le (r-1)T_2=(r-1)d .
$$
For the last inequality pull back the product of $r-1$ two-point
evaluation fibrations along the map taking consecutive pairs, then
concatenate the paths. Use the reduced product inequality of
[Basabe, González, Rudyak and Tamaki, Proposition 2.2](https://arxiv.org/pdf/1009.1851#page=4).
This proves the stated restriction on possible exceptions. For example
when $N=p$ and $m=p-1$, $p\lambda$ on $X$ is trivial by the
[frame argument in §4 of the two-point reduction](lens-sylow-v37.md).
That argument works also for $p=2$. A unitary frame on the cover gives
$\rho(ux)=u\rho(x)$, and $\rho(x)^{-1}\rho(y)e_1$ gives a difference
map into $S^d$. Composition with $S^d\to J$ proves $D_2=d$.
Thus the case $u=1$ is settled for every $r$. In particular the series in
[Minowa, Problem 7.5](https://arxiv.org/pdf/2612.15373#page=19) for
$X=L_p(p-1)$ equals $d z/(1-z)^2$, since $T_{p,r+1}(p-1)=rd$ for
$r\ge1$ and $\mathrm{cat}(X)=d$.
We have not proved that $D_r=(r-1)d$ forces $D_2=d$.

For $m=0$, $X$ is a circle. The displayed finite cover at the start
is still defined, although the scalar $S^1$ cover is no longer
universal. For two points $(x,y)\mapsto\overline x y$ is an explicit
difference map into $S^1$. For this finite cover the degree-one coordinate differences
over $\mathbb F_p$, for any $p\mid N$, have nonzero product in degree
$r-1$ by the term supported on the last $r-1$ factors. The generators
pull back from the classifying space since the scalar cover has
monodromy $\mathbb Z\to C_N$ given by reduction. Hence $D_r\ge r-1$.
Path lifting gives $D_r\le T_r=r-1$ by the
[topological group formula, Theorem 3.5](https://arxiv.org/pdf/1009.1851#page=6)
and the category of the $(r-1)$-torus. The same value holds for the
diagonal cover built from the universal cover, by the identical
degree-one argument with $\mathbb Z$ in place of $C_N$.
