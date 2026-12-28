# Simultaneous thresholds for short lattice directions

For a prescribed spanning pattern, the exponent at first appearance is
determined by the **dimension spanned by the positive contact normals**.
A new contact that necessarily has weight zero can cut the leading
coefficient in half without changing the exponent. An additional short
direction can even be forced. Both phenomena occur below $b^n=2$, in
dimensions four and five respectively.

[Section 4](#4-a-simultaneous-family-in-every-even-dimension) gives an
infinite family. Conditional on the presence of the cross edges of
$K_{a,a+1}$ in dimension $2a$, the number of extra short directions at
onset has a mixed binomial limit. Its variance as a fraction of all
possible extras has order $1/a$ despite there being order $a^2$ trials.

The statistic here counts **subsets**. We also compute the signed sum of
the two relevant subset terms in the last-minimum distribution. Deducing
a singularity of that distribution requires controlling *all* other
terms at the same value.

## 1. The local law

Take Haar probability on unimodular lattices in $\mathbb R^n$, $n\ge2$.
Write $x=b^n$ for the volume parameter. Fix a finite spanning set $S$ of
distinct primitive integer directions, each taken up to sign. Choose
representatives $v_i$. In a positive lattice basis, count the subsets of
primitive directions of length at most $b$ in the
$\mathrm{SL}_n(\mathbb Z)$-orbit of $S$. Denote the expected count by
$m_S(x)$, and the order of the stabilizer in this group by $a_S$.
It is finite since the columns span and there are finitely many signed
permutations. If a general linear orbit splits, add the two special
linear counts.

Let $G_0$ maximize $\log\det G$ over positive definite symmetric matrices
subject to $v_i^{\mathsf T}Gv_i\le1$. Set

$$
 x_*=(\det G_0)^{-1/2},\qquad
 P_i=G_0^{1/2}v_i v_i^{\mathsf T}G_0^{1/2},\qquad
 J=\{i:\operatorname{tr}P_i=1\}.
$$

In the $N=n(n+1)/2$ dimensional space of symmetric matrices use the
Frobenius inner product. Consider **all** decompositions

$$
 I=\sum_{i\in J} w_i P_i,\qquad w_i\ge0.
 \tag{1}
$$

Write $J_+$ for the union of their supports and $J_0=J\setminus J_+$.
A single decomposition with this whole support exists by averaging.
Put

$$
 E=\operatorname{span}\{P_i:i\in J_+\},\quad r=\dim E,\quad
 E_0=E\cap I^\perp,\quad F=E^\perp,\quad k=N-r.
$$

Define the bounded section $B$ and the cone $C$ by

$$
 B=\{u\in E_0:\langle P_i,u\rangle\le1/n\ (i\in J_+)\},\quad
 C=\{v\in F:\langle P_j,v\rangle\le0\ (j\in J_0)\}.
$$

Let $\Omega$ be the fraction of the unit ball of $F$ in $C$, equivalently
the standard Gaussian probability of $C$ in $F$. Use volume one in
dimension zero. Define

$$
 Z_n=\prod_{j=2}^n\zeta(j),\qquad
 \Gamma_n(z)=\pi^{n(n-1)/4}\prod_{j=1}^n\Gamma(z-(j-1)/2),\qquad
 D_n=\frac{\pi^{n^2/2}\,2^{-n(n-1)/4}}{\Gamma_n(n/2)Z_n}.
$$

**Theorem.** The count vanishes for $x\le x_*$. As
$t=\log(x/x_*)\downarrow0$ through positive values,

$$
 \begin{aligned}
 m_S(x_*e^t)&=\frac{D_n}{a_S}(2t)^\gamma
       \bigl(L_S+O(\sqrt t)\bigr),\\
 \gamma&=r-1+\frac{k}{2}=\frac{N+r}{2}-1,\\
 L_S&=\frac{\operatorname{vol}_{r-1}(B)}{\sqrt n}\,
       \Omega\,\frac{(2\pi)^{k/2}\Gamma(r)}{\Gamma(r+k/2)}>0 .
 \end{aligned}
 \tag{2}
$$

The factor in parentheses is real analytic in $\sqrt t$ at zero from
the right. When $J_0$ is empty it is real analytic in $t$ there.

In particular, adding constraints slack at $G_0$ or necessarily of
weight zero in the enlarged problem preserves the threshold and exponent
provided $G_0$ remains feasible. In the comparison of $a_Sm_S$ the only
change in the leading coefficient is the ratio of solid angles. Choosing
one sparse representation of (1) and declaring the unused contacts to
have weight zero would not justify this conclusion.

### Existence, support and positive angle

The semidefinite closure of the feasible set is compact. Indeed, the
columns contain a basis in which all diagonal entries are bounded by one,
and positivity bounds the remaining entries. A small scalar matrix is
strictly feasible. The maximum of the determinant is positive and unique
by strict concavity of the log determinant. In the coordinates

$$
 G=G_0^{1/2}(I+A)G_0^{1/2}
$$

the first variation of the objective is $\operatorname{tr}A$. If (1)
were impossible, separation from the closed finitely generated cone of
contact normals would give $\operatorname{tr}A>0$ with all contact
derivatives nonpositive. A short step would improve the optimum.
Conversely, (1) certifies the maximum by concavity. Its trace gives
$\sum w_i=n$.

Fix weights positive on $J_+$. The recession cone of $B$ is zero,
since nonpositive scalar products with these normals have weighted sum
zero on $E_0$ and hence all vanish. Also $B$ contains a neighborhood
of zero in $E_0$. If $J_0$ is nonempty, the convex hull of the
projections of $P_j$, $j\in J_0$, onto $F$ excludes zero. Otherwise a
convex combination of these $P_j$ would be a linear combination of the
$P_i$, $i\in J_+$. Subtract a sufficiently small positive multiple of the
latter combination from (1) and insert the former. This keeps all old
positive weights positive and makes at least one new weight positive,
a contradiction. Thus each projected normal is nonzero and separation
gives a point satisfying all the inequalities of $C$ strictly.
Consequently $\Omega>0$. One such contact gives $\Omega=1/2$ by
reflection, and no such contact gives $\Omega=1$.

### From Haar measure to the determinant level

We use the [matrix-cone normalization](haar-slice-v18.md#where-the-probability-comes-from).
For an oriented real frame $g$ the measure on determinant one is
$\delta(\det g-1)\,dg$, of quotient mass $Z_n$. Here and below
$\delta$ denotes the coarea measure including the inverse gradient
factor. In coordinates $g=\tau^{1/n}g_1$ with $\det g_1=1$, the smooth
Jacobian is $\tau^{n-1}$ times the one at $\tau=1$ by scaling. Integration
over $0<\tau\le1$ recovers precisely the cone definition after
multiplication by $n$. This determines the measure on the specified
level, even for Borel sets. Unfolding the sum over the integer group
counts each subset $a_S$ times.

Put $g=bY$, $G=Y^{\mathsf T}Y$, and take $dG$ in the independent
entries. Integration over positive orientations pushes $dY$ to

$$
 \kappa_n(\det G)^{-1/2}dG,\qquad
 \kappa_n=\frac{\pi^{n^2/2}}{2\Gamma_n(n/2)}.
$$

Indeed the polar parametrization by a rotation and a positive matrix
gives a smooth positive density. Right multiplication by $R$ of positive
determinant scales frame volume by $(\det R)^n$ and congruence scales
symmetric matrix volume by $(\det R)^{n+1}$, as follows by diagonal
scaling and orthogonal invariance. This forces the determinant power.
The Gaussian test $e^{-\operatorname{tr}G}$ gives the constant, since
the integral in $G$ with density $(\det G)^{-1/2}$ is $\Gamma_n(n/2)$
by Cholesky substitution $G=LL^{\mathsf T}$ with Jacobian
$2^n\prod_j L_{jj}^{n+1-j}$. These are smooth changes of coordinates
on the positive cone and thus also give the induced level measures.

Writing $\mathcal D$ for the feasible set, $dg=x^n dY$ and
$\delta(x\sqrt{\det G}-1)=2x^{-2}\delta(\det G-x^{-2})$ give

$$
 m_S(x)=\frac{2\kappa_n x^{n-1}}{a_SZ_n}
    \int_{\mathcal D}\delta(\det G-x^{-2})\,dG .
 \tag{3}
$$

At threshold the feasible level is a singleton of zero surface measure.
Above threshold set $h=2t$ and $f(A)=-\log\det(I+A)$. Passing to $f$
contributes $x^2$. The change to Frobenius volume $dA$ contributes
$x_*^{-(n+1)}2^{-n(n-1)/4}$, the power of two coming from the
off-diagonal coordinates. Thus (3) is

$$
 \frac{D_n e^{(n+1)t}}{a_S}
    \int_{G(A)\in\mathcal D}\delta(f(A)-h)\,dA .
 \tag{4}
$$

### The limiting section and its volume

Compactness and uniqueness force the entire feasible level into an
arbitrarily small neighborhood of $A=0$ as $h\downarrow0$. All slack
constraints can be discarded there. On the remaining cone,
$\operatorname{tr}A\le0$ and

$$
 f(A)=-\operatorname{tr}A+\tfrac12\|A\|^2+O(\|A\|^3).
$$

Hence $\|A\|=O(\sqrt h)$ and $-\operatorname{tr}A\le h$ by the scalar
logarithm inequality. The nonnegative quantities $-\langle P_i,A\rangle$
for $i\in J_+$ are each at most $h/w_i$, so the projection on $E$ is
$O(h)$ by spanning. Use the bounded variables

$$
 A=hu+\sqrt h\,v-\frac{hs}{n}I,\qquad
 u\in E_0,\quad v\in F,\quad s=-\operatorname{tr}A/h .
$$

Frobenius volume contributes $h^{r+k/2}/\sqrt n$. On any fixed bounded
box,

$$
 \frac{f(A)}h=s+\tfrac12\|v\|^2+O(\sqrt h),\qquad
 \partial_s(f(A)/h)=\frac1n\operatorname{tr}(I+A)^{-1}
                  =1+O(\sqrt h).
$$

Choose a box in $(u,v)$ containing both feasible and limiting sections,
then a larger bounded interval in $s$ bracketing
$1-\|v\|^2/2$ throughout that box. The scalar level equation has a unique
solution there for small $h$,
$s_h=1-\|v\|^2/2+O(\sqrt h)$ uniformly. Integrating out $s$ contributes
$h^{-1}(1+O(\sqrt h))$. The remaining inequalities are exactly

$$
 \langle P_i,u\rangle\le s_h/n\quad(i\in J_+),\qquad
 \langle P_j,v\rangle\le\sqrt h\,(s_h/n-\langle P_j,u\rangle)
 \quad(j\in J_0).
$$

Replacing their right sides by $(1-\|v\|^2/2)/n$ and zero changes volume
by $O(\sqrt h)$. Each discrepancy lies in a strip of that thickness in
a bounded box. For the first family use Fubini along the nonzero
$E_0$-projection $P_i-I/n$ (rank one and $n\ge2$). For the second use
the nonzero projections on $F$ proved above. The limiting fiber is empty
when $\|v\|^2>2$ by (1). Otherwise it is
$(1-\|v\|^2/2)B$ for $v\in C$ and empty off $C$.
Polar integration, or the beta integral with variable $\|v\|^2/2$,
gives

$$
 \int_{C\cap\{\|v\|^2\le2\}}
       (1-\|v\|^2/2)^{r-1}\,dv
   =\Omega\frac{(2\pi)^{k/2}\Gamma(r)}{\Gamma(r+k/2)} .
$$

For $k=0$ both sides equal one. This proves (2).

When the positive normals are independent, write
$H_{ij}=\langle P_i,P_j\rangle=(v_i^{\mathsf T}G_0v_j)^2$ on $J_+$.
A useful equivalent formula is

$$
 \frac{\Gamma(r)\operatorname{vol}_{r-1}(B)}{\sqrt n}
       =\frac{1}{\sqrt{\det H}\prod_{i\in J_+}w_i}.
 \tag{5}
$$

Integrate $e^{\operatorname{tr}X}$ on the cone in $E$ cut out by the
positive normals. Slicing at $s=-\operatorname{tr}X$ gives the left
side, while the independent coordinates $-\langle P_i,X\rangle$ with
Jacobian $\sqrt{\det H}$ give the right side.

### Convergence of the one-sided expansion

Here is a separate argument for analyticity, so that no differentiability
claim rests on an estimate for values alone. Use the polyhedral cone of
all contacts in $A$. Cut by coordinate orthants and triangulate each
full-dimensional pointed piece, for example by triangulating a compact
affine section. Boundaries have zero level measure for small $h>0$.
Indeed the radial derivative is positive along every nonzero feasible
ray near zero, by strict convexity of $f$ and nonnegative initial
derivative. Each proper face therefore meets the positive level in
dimension at most $N-2$.

In one simplicial cone write $A=X+Y$, where $X$ uses the generators
with strictly negative trace and $Y$ those with zero trace. All
coefficients are nonnegative. Zero trace implies orthogonality to every
positive normal by (1). Thus if there are $d$ negative-trace generators,
$d\ge r$. In these coordinates put

$$
 A=\rho^2 U+\rho V,\qquad
 -\operatorname{tr}U+\|V\|^2/2=1 ,
$$

with $U,V$ in the respective cones. The angular section is compact
because the generating vectors are independent and the linear terms in
$U$ have positive coefficients. The volume element is
$\rho^{N+d-1}d\rho\,d\sigma$ with a finite angular measure. Explicitly,
assign a set of directions $(N+d)$ times the volume over it up to
radius one. Weighted dilation scales volumes by $\rho^{N+d}$, proving
the formula first on radial intervals. Now
$f(\rho^2U+\rho V)=\rho^2 q(\rho,U,V)$ with $q$ analytic and
$q(0,U,V)=1$. The map $\rho\mapsto\rho\sqrt q$ has an analytic
inverse $R(z,U,V)$ with $z=\sqrt h$, $R(0)=0$, $R_z(0)=1$.
Compactness gives a common complex disk and uniform bounds by a finite
cover of analytic inverse charts, shrinking the disk before integrating
the power series. The radial level integral is
$R^{N+d-1}R_z/(2z)$. It is $z^{N+d-2}$ times an analytic function,
and summing the finite set of cones proves the assertion since $d\ge r$.

If there are no zero-weight contacts, use the product of the cone in $E$
and the full space $F$ directly, with $d=r$. The angular measure is
invariant under $V\mapsto -V$. Uniqueness gives
$R(-z,U,-V)=-R(z,U,V)$, so the factor after removing $z^{N+r-2}$
is even. This proves analyticity in $t$ in that case.

## 2. Two stars with a common extra direction

Let $m=3$ or $4$, $n=m+1$, and use coordinates $e_0,e_1,\ldots,e_m$.
Set $f_i=e_0-e_i$ and consider

$$
 S=\{e_i,f_i:1\le i\le m\},\qquad S'=S\cup\{e_0\}.
$$

These are the reduced incidence columns of $K_{2,m}$ and of that graph
with its two hubs joined. The branch weights are all $w=(m+1)/(2m)$.
The following table uses the same threshold and exponent for both
patterns. The ratio is a right-hand limit.

| $n$ | $x_*^2$ | $Q(e_0)$ | $r$ | $k$ | $\gamma$ | $a_S=a_{S'}$ | $m_{S'}/m_S$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | $64/27$ | $1$ | 6 | 4 | 7 | 48 | $1/2$ |
| 5 | $3125/1024$ | $4/5$ | 8 | 7 | $21/2$ | 384 | $1$ |

**Verification.** With $\mathbf 1$ the all-ones column, the branch sum
and its inverse quadratic form are

$$
 M=w\begin{pmatrix}m&-\mathbf 1^{\mathsf T}\\-\mathbf 1&2I_m\end{pmatrix},
 \qquad
 Q(a,z)=(a,z)^{\mathsf T}M^{-1}(a,z)
   =\frac{(2a+\sum_i z_i)^2+m\sum_i z_i^2}{m+1}.
$$

The scalar Schur complement before multiplying by $w$ is $m/2$,
giving $\det M=(m+1)^{m+1}/(4m^m)$. Both vectors in each branch
have squared length one. The extra vector has squared length
$4/(m+1)$. Thus $G_0=M^{-1}$ satisfies (1) for both patterns.
All $2m+1$ outer products are independent, as seen successively in
the $0i$, $ii$ and $00$ entries before conjugation. In dimension four
the extra normal necessarily has zero weight. In dimension five its
constraint is already slack.

For direct evaluation of (5), the matrix $H$ on the branches has two
equal diagonal blocks with entries $(1+m\delta_{ij})^2/(m+1)^2$ and
two equal off-diagonal blocks with entries $(1-m\delta_{ij})^2/(m+1)^2$.
Taking the sum and difference of the blocks gives eigenvalues

$$
 \frac{2m}{m+1}\quad(1),\qquad
 \frac{2m^2}{(m+1)^2}\quad(m-1),\qquad
 \frac{4m}{(m+1)^2}\quad(m).
$$

This determines each coefficient in (2) with no remaining polytope
integral.

For $S$ the minimal dependent subsets are precisely the unions of
two complete branches. Indeed any dependence has equal coefficients
on the two members of each branch and those common coefficients sum
to zero. Membership in exactly the same minimal dependent subsets
therefore identifies each pair when $m\ge3$. The intersection of
its pair planes over all pairs is the axial line. For $S'$ the
three-element circuits are exactly the pairs together with the axis.
Their intersection specifies the axis and recovers the pairs again.
A unimodular automorphism takes $e_0$ to $\pm e_0$, hence the relation
$e_i+f_i=e_0$ forces that same sign on all images. Conversely all
branch permutations and independent swaps, together with a common
sign, extend to integral automorphisms. Each swap has determinant
$-1$. Thus each positive stabilizer has order $m!2^m$, and each
general linear orbit is already a single special linear orbit.

**Exact patterns near the threshold.** At this critical form
$Q(a,z)\le1$ implies $\sum z_i^2\le1$. If it equals one then
$z_i=\pm1$ for a single leaf and $|2a+z_i|\le1$, giving exactly the
branches up to sign. Otherwise $a=0,\pm1$. Uniform positive definiteness
in a neighborhood reduces the check of all other integer vectors there
to a finite set, so they stay strictly longer. By localization, every
copy of $S$ then lies in a full set of short directions of type $S$ or
$S'$. Deleting one branch member from $S'$ leaves its partner outside
the span of all other columns, impossible in $S$. Thus $S'$ contains
just one copy of $S$. For sufficiently small positive $t$ the
probabilities of the two exact patterns are respectively
$m_S-m_{S'}$ and $m_{S'}$. In dimension four their leading terms are
equal. In dimension five the first probability vanishes identically
on that interval because the axis stays strictly short.

### What survives inclusion and exclusion

For $x<2$ each independent set of $n$ short vectors is a lattice
basis by Hadamard's inequality. In such a basis all other short
vectors have coordinates in $\{0,\pm1\}$ by Cramer's rule. Thus only
finitely many spanning types occur, and the full-rank indicator has
a finite expansion in their subset counts. Boolean inversion gives
the coefficient of a spanning type $U$ as

$$
 c(U)=\sum_{\substack{T\subseteq U\\ \operatorname{rank}T=n}}
                 (-1)^{|U|-|T|}.
$$

A spanning subset must touch every branch and either contain a full
branch or include the axis. This is also sufficient, since a complete
branch gives the axis. In $S$, each touched branch contributes
$-2+1=-1$ to the signed sum of choices and restricting to singletons
gives $-2$. In $S'$ the choices containing the axis contribute
$(-1)^m$ and those omitting it contribute $-c(S)$. Therefore

$$
 c(S)=(-1)^m-(-2)^m,\qquad c(S')=(-2)^m.
$$

In dimension four the pair contributes $7m_S-8m_{S'}\sim 3m_S$
to $\Pr(\lambda_n\le b)$. In dimension five it contributes
$-15m_S+16m_{S'}=m_S$ near the threshold. By the convergent expansions
these **paired terms** are respectively $C^6$ but not $C^7$, and
$C^{10}$ but not $C^{11}$ across their thresholds. This calculation
alone does not classify the other spanning types.

## 3. First correction for a single zero-weight contact

In dimension four the split is not exactly even to the next order.
With $x=x_*e^t$ and $t\downarrow0$,

$$
 \frac{m_{S'}(x)}{m_S(x)}
 =\frac12+\frac{23\,\Gamma(8)}{6\sqrt{6\pi}\,\Gamma(17/2)}
       \sqrt{2t}+O(t).
 \tag{6}
$$

Thus among lattices containing the six branches, **more than half**
also contain the axis for all sufficiently small positive $t$.
The interpretation as a conditional probability uses uniqueness of the
six-branch subset proved above.

**General calculation.** Suppose a pattern with no zero-weight contacts
gains one such contact, with normal $R$ of trace one. Keep the same
optimum and positive support, assume $r\ge3$, and write

$$
 \alpha=\|\operatorname{proj}_F R\|,\quad D=\operatorname{proj}_F R/\alpha,
 \quad W=F\cap D^\perp,\quad
 \beta(y)=1/n-\langle R,y\rangle\quad(y\in B).
$$

We know $\alpha>0$. Denote the average of $\beta$ on $B$ by
$\bar\beta$ and choose an orthonormal basis $B_l$ of $W$. Write

$$
 H_{d,j}=\int_{\|w\|^2\le2,\ w\in\mathbb R^d}
                (1-\|w\|^2/2)^j\,dw
       =\frac{(2\pi)^{d/2}\Gamma(j+1)}{\Gamma(j+1+d/2)} .
$$

Then the ratio of the two **stabilizer-weighted** counts $a_{S'}m_{S'}$
and $a_Sm_S$ is

$$
 \frac12+\sqrt{2t}\,\frac{H_{k-1,r}}{H_{k,r-1}}
  \left(\frac{\bar\beta}{\alpha}
     -\frac{2\operatorname{tr}(D^3)}{3r}
     -\frac1r\sum_l\operatorname{tr}(D B_l^2)\right)+O(t).
 \tag{7}
$$

To prove this, write $\rho=\sqrt h$ and parametrize the positive cone
in $E$ by $s(y-I/n)$, $s\ge0$, $y\in B$. Its volume element is
$s^{r-1}\,ds\,dy/\sqrt n$. For
$A=\rho^2s(y-I/n)+\rho v$, the level equation becomes

$$
 1=f(A)/\rho^2=s+\|v\|^2/2-\rho\operatorname{tr}(v^3)/3+O(\rho^2).
$$

The mixed quadratic term vanishes by orthogonality. All estimates hold
with one derivative on fixed bounded boxes by analyticity. In particular
the scalar Jacobian is $1+O(\rho^2)$. Put $q(v)=1-\|v\|^2/2$.
The root is $s=q(v)+\rho\operatorname{tr}(v^3)/3+O(\rho^2)$ and the
nonnegative-root restriction is implemented by

$$
 (s_+)^{r-1}=(q_+)^{r-1}+
 \rho\frac{r-1}{3}(q_+)^{r-2}\operatorname{tr}(v^3)+O(\rho^2).
$$

This error is uniform since the first derivative of the positive part
to power $r-1$ is locally Lipschitz for $r\ge3$.

Write $v=zD+w$, $w\in W$. The extra test is
$\alpha z\le\rho s\,\beta(y)$. On a fixed large box the left side
minus the right side is strictly increasing in $z$ for small $\rho$.
The endpoint moves from zero to $\rho q(w)\beta(y)/\alpha+O(\rho^2)$.
Integrating the leading term over the changed interval contributes
$\rho H_{k-1,r}\bar\beta/\alpha$ after averaging in $y$, with an
$O(\rho^2)$ error. The cubic correction needs only the original
half-space. Terms odd in $w$ integrate to zero. The remaining cubic is

$$
 z^3\operatorname{tr}(D^3)+3z\operatorname{tr}(Dw^2).
$$

Over $z\le0$ the integrals of $z^3(q(v)_+)^{r-2}$ and
$z(q(v)_+)^{r-2}$ are respectively
$-2(q(w)_+)^r/(r(r-1))$ and $-(q(w)_+)^{r-1}/(r-1)$ by direct
substitution. Reflection kills cross terms in $w$, and integration
by parts gives $\int w_l^2(q(w)_+)^{r-1}dw=H_{k-1,r}/r$ in each
orthonormal coordinate. This proves (7), since the full-domain cubic
correction vanishes by symmetry and the denominator has constant term
$H_{k,r-1}$ after the common factors are removed.

**Evaluation for the six branches.** In orthonormal coordinates after
applying $G_0^{1/2}$, the axis is a unit vector $a$ and each pair is
$a/2\pm\sqrt3\,b_i/2$ with $a,b_1,b_2,b_3$ orthonormal, by $Q$.
The branch symmetries preserve $B$ and act transitively on the
positive normals. Their scalar products with the centroid of $B$
are equal and have weighted sum zero, so the centroid is zero.
Thus $\bar\beta=1/4$. Orthogonality to the six normals makes the
axis-to-leaf entries of $v\in F$ zero and each leaf diagonal equal to
$-v_{00}/3$. Consequently

$$
 D=\operatorname{diag}(\sqrt3/2,-1/(2\sqrt3),-1/(2\sqrt3),-1/(2\sqrt3)),
 \quad \alpha=\sqrt3/2.
$$

The space $W$ consists of the three off-diagonal leaf coordinates,
giving $\operatorname{tr}(D^3)=1/\sqrt3$ and
$\sum_l\operatorname{tr}(D B_l^2)=-\sqrt3/2$.
The bracket in (7) is $23/(36\sqrt3)$. Using $k=4$ and $r=6$ gives
(6), with coefficient approximately $0.31707535$ on $\sqrt{2t}$.

## 4. A simultaneous family in every even dimension

Let $a\ge2$, $b=a+1$, $n=a+b-1=2a$, and $d=\binom a2$. In this
section $b$ denotes the larger part size, and the length cutoff is
$x^{1/n}$. Use the rank-$n$ integer lattice

$$
 \Lambda=\{(u,v)\in\mathbb Z^a\oplus\mathbb Z^b:
                 \sum_i u_i+\sum_j v_j=0\}.
$$

Take as a basis the differences with the last vertex in the second
part. The pattern $S$ consists of the $ab$ cross edges $e_i-e'_j$ of
$K_{a,b}$. The $d$ candidate extra directions are the edges $e_i-e_k$
within the smaller part. Again directions are unoriented.

**Theorem (conditional law at the common threshold).** Let $\mathcal A_a$
be the event that the short directions contain a copy of $S$ in a
Haar-random unimodular lattice, and let $L$ count *all* short primitive
directions. At the first appearance of this event,

$$
 x_*^2=\frac{n^n}{a^a b^b},\qquad
 \Pr(\mathcal A_a)=m_S(x),\qquad
 \gamma=\frac{3a^2}{2}+a-1 .
$$

The probability identity holds for $0<t=\log(x/x_*)$ sufficiently
small, with $a$ fixed. Under ordinary Haar probability **conditioned on**
$\mathcal A_a$ the excess $L-ab$ then converges in distribution as
$t\downarrow0$ to $M_a$, where

$$
 Z\sim N(0,1),\qquad
 M_a\mid Z\sim\operatorname{Binomial}\bigl(d,\Phi(Z/\sqrt a)\bigr).
 \tag{8}
$$

Here $\Phi$ is the standard normal distribution function. In particular
this statement about the number of directions requires no choice of
basis or weighting by multiplicity. If one selects a uniform marking of
the unique copy, the individual extra-edge indicators converge jointly
to independent Bernoulli variables **conditional on $Z$** with the
displayed common parameter. Without conditioning on $Z$ each marginal
is fair, but distinct edges are positively correlated.

There are two consequences in the subsequent limit $a\to\infty$,

$$
 \sqrt a\left(\frac{M_a}{d}-\frac12\right)
         \ \Longrightarrow\ N(0,1/(2\pi)),\qquad
 \lim_{a\to\infty}\frac{-\log\Pr(M_a=d)}{a\log a}=1 .
 \tag{9}
$$

The order of limits matters. These statements give no uniform
neighborhood in $t$ as $a$ varies.

### The critical form and all its short vectors

For $h=\sum_i u_i=-\sum_j v_j$ let

$$
 Q(u,v)=\frac{a\|u\|^2+b\|v\|^2-h^2}{n}.
$$

Write $p_i=e_i-\mathbf1/a$ and $q_j=e'_j-\mathbf1/b$ in the two
zero-sum real hyperplanes. In the orthogonal sum of a line and those
two hyperplanes, the cross edges have images

$$
 U_{ij}=\frac{1}{\sqrt n}(1,\sqrt a\,p_i,-\sqrt b\,q_j).
$$

Indeed the image of $(u,v)$ is
$(h,\sqrt a(u-h\mathbf1/a),\sqrt b(v+h\mathbf1/b))/\sqrt n$,
which has squared norm $Q$. The edge images have length one. As
$\sum_i p_i=0$ and $\sum_i p_i p_i^{\mathsf T}$ is the identity on
the first hyperplane, and likewise in the second part,

$$
 \frac{n}{ab}\sum_{ij}U_{ij}U_{ij}^{\mathsf T}=I .
$$

This embedding differs from the positive square root of the form only
by an orthogonal map. Hence (1) certifies the optimum. To compute its
determinant in the specified integer basis, omit $v_b=-h-\sum_{j<b}v_j$.
In $nQ$ the diagonal blocks are $aI+(b-1)J$ and $b(I+J)$, and the
off-diagonal block is $bJ$, with each $J$ the all-ones matrix of the
appropriate shape. The second block has determinant $b^b$ and inverse
$(I-J/b)/b$, so the Schur complement is $aI$. This gives $x_*^2$.

The additional directions have squared length $2a/n=1$. All the
edge outer products are independent, even for the complete graph.
In the reduced integer basis an off-diagonal entry first recovers
the coefficient of the corresponding edge between retained vertices.
The diagonal entries then recover the edges to the omitted vertex.
Congruence preserves independence. Thus **every** added direction has
necessarily zero weight, even if all $d$ are imposed at once.
We have $r=ab$ and $k=N-ab=a^2$, proving the stated exponent.

There are no further short directions at this form. If $|h|\ge n$,
Cauchy's inequality gives $nQ\ge h^2>n$. For $2\le |h|<n$ use
$\|u\|^2,\|v\|^2\ge|h|$ by integrality, giving
$nQ\ge |h|(n+1-|h|)>n$. For $|h|=1$ a short vector therefore has
both squared norms one and is a cross edge up to sign. For $h=0$ each
nonzero component has squared norm at least two, so only a difference
within the first part is possible for a nonzero short vector.
As in Section 2, localization and a uniform lower bound on the least
eigenvalue exclude any further directions for small positive $t$.

### Why the copy is unique

Every cut of $K_{a,b}$ has at least $a$ edges. If it separates some
but not all vertices in the first part, each vertex of the second
part has at least one edge across the cut. Otherwise a nontrivial
cut separates at least one second-part vertex from the entire first
part. Deleting fewer than $a$ columns thus leaves a connected graph
and the remaining columns span the rank-$n$ space, since edge sums
along paths give all differences. This property is preserved by any
change of lattice basis.

In the coordinates of a given copy, only the original $a$ short
directions at each second-part vertex have a nonzero entry there.
Any other copy must contain all $a$ of these directions. Otherwise
deleting those it contains would take fewer than $a$ columns and put
the remainder in a proper coordinate hyperplane. Doing this for each
second-part vertex forces the entire original $S$. Thus $S$ occurs
at most once as a subset, and $m_S=\Pr(\mathcal A_a)$ near onset.
A transposition in the first part has determinant $-1$ on the zero-sum
space and preserves $S$, so there is no orientation ambiguity for this
event. The proof uses no classification of all pattern automorphisms.
In particular, for $a=2$ the independent branch swaps of Section 2
are allowed.

### Projection gives a common Gaussian component

Index the extra edges by $f=\{i,k\}$ and put
$V_f=(0,\sqrt{a/n}(p_i-p_k),0)$. In symmetric matrix space let
$P_{ij}=U_{ij}U_{ij}^{\mathsf T}$ and $R_f=V_fV_f^{\mathsf T}$.
Write $H$ for the Gram matrix of the $P_{ij}$, $K$ for the
extra-to-cross Gram block and $D$ for the Gram matrix of the $R_f$.
Direct scalar products give

$$
 H_{ij,kl}=\frac{(a\delta_{ik}+b\delta_{jl}-1)^2}{n^2},\qquad
 K_{f,ij}=\frac14{\bf1}_{i\in f},\qquad
 D_{fg}=\frac14|f\cap g|^2.
$$

To project off the cross normals, it suffices to invert $H$ on the
vectors of the form $y_{ij}=y_i$. Summing over $l$ shows that its
action there and its inverse are

$$
 \frac{b}{n^2}\big(a^2 I+(b-1)J\big),\qquad
 \frac{n^2}{ba^2}\left(I-\frac{b-1}{an}J\right).
$$

The scalar product of two such repeated vectors is $b$ times the
scalar product of the row values. Thus the projection term is

$$
 (KH^{-1}K^{\mathsf T})_{fg}
       =\frac14\left(|f\cap g|-\frac2a\right).
$$

Since $|f\cap g|$ is zero or one for distinct edges and two on the
diagonal, the Gram matrix of the projections onto $F$ is

$$
 D-KH^{-1}K^{\mathsf T}=\tfrac12 I+\tfrac1{2a}J .
 \tag{10}
$$

In particular the correlation is the same for intersecting and
disjoint pairs of extra edges.

### From angles to conditional probabilities

For a fixed subset $T$ of extra edges let $S_T=S\cup T$.
Given $\mathcal A_a$, choose uniformly one of the $a_S$ positive
lattice bases mapping $S$ to the unique short cross subset. The
probability that every member of $T$ is short in that marking equals

$$
 \frac{a_{S_T}\,m_{S_T}(x)}{a_S\,m_S(x)}.
$$

Indeed the numerator counts bases mapping all of $S_T$ to short
directions in expectation, while the denominator counts all eligible
bases. Here $m_{S_T}$ always uses the specified special linear orbit.
The ratio tends by (2) to the solid angle of the selected inequalities
in $F$. For a standard Gaussian in $F$ the scalar products with the
projected normals have covariance (10). Thus they have the joint law
of $(Z_f-Z/\sqrt a)/\sqrt2$ for independent standard normals $Z,Z_f$.
Their nonpositivity tests conditional on $Z$ are independent and have
success probability $\Phi(Z/\sqrt a)$. All intersection probabilities
therefore converge, which by finite inclusion and exclusion determines
the full joint law. The count of extra directions is independent of
the marking, proving (8). The covariance between any two limiting
indicators is $\operatorname{Var}(\Phi(Z/\sqrt a))>0$.

**Mean and variance.** For the limiting extra fraction $F_a=M_a/d$,

$$
 \mathbb E F_a=\tfrac12,\qquad
 \operatorname{Var}(F_a)=\frac{1}{4d}+
  \left(1-\frac1d\right)\frac{\arcsin(1/(a+1))}{2\pi}.
$$

Indeed (10) gives correlation $1/(a+1)$ for each pair of Gaussian
coordinates. For two unit normals at angle $\theta$ the simultaneous
nonpositive tests occupy angle $\pi-\theta$ in their plane, hence give
probability $1/4+\arcsin(\cos\theta)/(2\pi)$. Summing the individual
variances and the distinct covariances gives the formula, also valid
for $d=1$. For example in dimension six the probability of all three
extras is $1/8+3\arcsin(1/4)/(4\pi)$, by the same pair formula and
invariance under simultaneous sign reversal.

### The two subsequent limits

Write $p_a=\Phi(Z/\sqrt a)$. The conditional variance bound
$\mathbb E[a(M_a/d-p_a)^2]\le a/(4d)\to0$ reduces the first limit to
$\sqrt a(p_a-1/2)\to Z/\sqrt{2\pi}$ almost surely.

For the second limit $\Pr(M_a=d)=\mathbb E[p_a^d]$. Fix
$0<\epsilon<1$ and set $y_\pm=\sqrt{2(1\pm\epsilon)\log a}$.
Monotonicity gives

$$
 \Pr(Z\ge\sqrt a\,y_+)\Phi(y_+)^d
 \ \le\ \mathbb E[p_a^d]\ \le\
 \Pr(Z\ge\sqrt a\,y_-)+\Phi(y_-)^d .
$$

For $u\ge1$ the normal tail is bounded above and below by positive
absolute multiples of $e^{-u^2/2}/u$, by integrating the density
against $z/u$ for the upper bound and just over $[u,u+1/u]$ for the
lower bound. Consequently the log of the first factor on the left is
$-(1+\epsilon)a\log a+o(a\log a)$ and
$-d\log\Phi(y_+)=O(a^{1-\epsilon}/\sqrt{\log a})$. On the right the
first term has log $-(1-\epsilon)a\log a+o(a\log a)$, while the second
is at most $\exp(-c_\epsilon a^{1+\epsilon}/\sqrt{\log a})$ for
some $c_\epsilon>0$. Letting $\epsilon$ decrease proves (9).
For comparison the probability for $d$ independent fair tests would
be $2^{-d}$.

### A relative estimate when the correlation varies

Here is more detail on the second limit in (9). This is a calculation
in the limiting Gaussian model, with the lattice limit already taken.
Write $\phi$ for the standard normal density, $\lambda=\phi/\Phi$,
$S(x)=ax^2/2-d\log\Phi(x)$ and $P_a=\Pr(M_a=d)$. Let $r>0$ solve
$\lambda(r)=ar/d=2r/(a-1)$. There is a unique such root since
$\lambda'(x)=-\lambda(x)(x+\lambda(x))<0$ on the positive axis. Then
$$
 P_a=\frac{\exp(-S(r))}{\sqrt{1+r^2+r\lambda(r)}}
       \left(1+\frac{1}{12a}+o(a^{-1})\right),\qquad
 -\frac{\log P_a}{a}=\log a-\frac12\log\log a+
                         1-\frac12\log(16\pi)+o(1).
 \tag{11}
$$
Indeed $r\to\infty$ and
$r^2/2=\log(a-1)-\log r-\log(2\sqrt{2\pi})-\log\Phi(r)$,
so $r^2\sim2\log a$. Integration by parts in the normal tail yields
$1-\Phi(r)\sim\phi(r)/r$ and hence $-d\log\Phi(r)\sim a$.
This gives the second assertion from the first.

For the first assertion start from $\sqrt{a/(2\pi)}\int e^{-S(x)}dx$.
The part $x<r/2$ is at most $\Phi(r/2)^d\le\exp(-a^{7/4+o(1)})$.
On the remainder put $u=(x^2-r^2)/2$, $x=x(u)$, $A=r/x$,
$R=A\Phi(r)/\Phi(x)$ and $G=(S(x)-S(r))/a$. The integral becomes
$$
 \frac{e^{-S(r)}}{r}\sqrt{\frac a{2\pi}}
 \int_{-3r^2/8}^{\infty} A e^{-aG}\,du .
$$
Here $0<A\le2$, $G'=1-e^{-u}R$, and $R$ decreases through one at
zero. Thus $G\ge u+e^{-u}-1$, which bounds the tails $|u|>1$
exponentially and gives $G\gg u^2$ on $[-1,1]$. On this last interval
$$
 R'=-R\left(x^{-2}+\frac{2}{a-1}e^{-u}R\right).
$$
Since $x\sim r$ uniformly there, $A,R\to1$ with their first four
derivatives tending to zero, by the formula and differentiation.
Write
$$
 G=bu^2/2+\kappa u^3+\tau u^4+O(u^5),\qquad
 A=1+pu+qu^2+O(u^3).
$$
Here $b=1+r^{-2}+\lambda(r)/r$ and
$(b,\kappa,\tau,p,q)\to(1,-1/6,1/24,0,0)$. Put $w=\sqrt a\,u$.
Taylor expansion of the exponential around $bw^2/2$ through the
quadratic term in the exponent difference has integrated remainder
$O(a^{-3/2})$ in $w$. Indeed both exponents are bounded below by
$c w^2$ and their difference is $O(|w|^3/\sqrt a)$, so all omitted
terms are bounded by $a^{-3/2}$ times a fixed polynomial in $|w|$
times $e^{-cw^2}$. Odd terms integrate to zero. Relative to the leading
Gaussian integral the coefficient of $1/a$ is
$$
 q/b-3(\tau+p\kappa)/b^2+15\kappa^2/(2b^3)\ \longrightarrow\ 1/12.
$$
As $r\sqrt b=\sqrt{1+r^2+r\lambda(r)}$, this proves (11).

The logarithmic assertion in (11) is already a consequence of
[Böröczky, Lugosi and Reitzner, Theorem 1.1 and equation (2)](https://arxiv.org/pdf/1808.01431#page=2).
For $a+d$ Gaussian points in dimension $a$, the expected number of
facets equals $2\binom{a+d}{a}P_a$. Their estimate applies since
$(a+d)/a\to\infty$. Taking logarithms and using Stirling gives the
displayed constant. See also the small-face exponent in
[Donoho and Tanner, (4.11)–(4.15)](https://arxiv.org/pdf/math/0607364#page=21)
at $\nu=a/(a+d)=2/(a+1)$. Our direct calculation records the relative
estimate at the moving saddle, without claiming priority for a Gaussian
asymptotic. It is important to track the moving correlation.
For example, formally substituting $\rho=1/(a+1)$ and $n=d$ into the
expression in [Theisen, Klusowski and Mahoney, Lemma 1](https://proceedings.mlr.press/v130/theisen21a/theisen21a.pdf#page=7)
gives $B_a=\sqrt a\,\Gamma(a)(4\pi\log d)^{(a-1)/2}d^{-a}$.
Stirling's formula and (11) give
$a^{-1}\log(B_a/P_a)\to(\log2)/2$. Hence one cannot extrapolate that
expression uniformly along this sequence solely from $d\rho\to\infty$.
This comparison makes no objection to its fixed-correlation use.

## 5. Comparison with earlier results

* At the level of individual lengths the coincidence also follows
  from [Ge and Dong, Theorem 5.7](https://arxiv.org/pdf/1904.07766#page=15)
  for a complete bipartite graph without removed edges. The conditional
  mixture in (8) is a familiar dichotomized Gaussian law
  [Macke, Opper and Bethge, supplement I.B](https://www.mackelab.org/pubs/Macke_Opper_2011_supplement.pdf#page=2).
  Compare [Delattre and Roquain, Section 3.2](https://arxiv.org/pdf/1210.2489#page=7)
  for the central limit theorem after reduction to equicorrelation.
  The lattice ingredients are the projection in (10), which eliminates
  the distinction between adjacent and disjoint edges, and the
  uniqueness needed to forget a marking.

* The contact equations are the familiar optimal-design conditions.
  [Suliman and Weinstein, Sections 3.2–3.3](https://arxiv.org/pdf/2302.05966#page=8)
  connect Lewis weights to graph effective resistance. In these
  coordinates the squared lengths of graph edges are the effective
  resistances for the chosen conductances.
* [Melo and Viviani, Lemma 4.0.5](https://arxiv.org/pdf/1106.3291#page=13)
  give simpliciality for the rank-one cones of simple unimodular
  matrices. The proof of (2) also allows dependent normals. Formula
  (5) uses independence only on the positive support.
* [Hashorva, Theorem 3.1](https://arxiv.org/pdf/0811.0662#page=4)
  exhibits a related split between an essential index set and a
  residual Gaussian probability for tails of Kotz type III elliptical
  vectors. Here the probability is the solid angle in the complement
  of the positive matrix normals on a determinant level.
* [Forrester, Section 2](https://arxiv.org/pdf/1604.07462#page=3)
  treats Haar volumes on the special linear group using determinant
  constraints. The normalization and change of coordinates in (3)–(4)
  specify the constants for the present lattice statistic.

* For the Gaussian part, [Kabluchko and Zaporozhets, Proposition 1.4](https://arxiv.org/pdf/1704.04968#page=7)
  give the orthant integral $g_j(r)$ and the two- and three-variable
  formulas. Here every prescribed $j$-edge inclusion probability tends
  to $g_j(1/a)$. Their Proposition 1.6 takes $r$ fixed, whereas (9)
  varies both arguments. [Theisen, Klusowski and Mahoney, Lemma 1](https://proceedings.mlr.press/v130/theisen21a/theisen21a.pdf#page=7)
  also treat equicorrelated orthant asymptotics. Our elementary bounds
  give the logarithmic rate needed here directly. The geometric step
  is the realization of these probabilities by the projected contact
  matrix (10) and the removal of multiplicity for Haar lattices.

These comparisons explain the ingredients. They do not establish
priority for the local law.

## 6. Formal verification scope

[SimultaneousGraph.lean](../../lean/GrossCrossings/Directional/SimultaneousGraph.lean)
proves the short-vector classification for the displayed integer
quadratic form (including all $m\ge3$ with the corresponding axial
bound), the branch and extra-vector tests, and the final signed
arithmetic given the coefficient formulas. The tabulated stabilizer
orders and the combinatorial derivation of the signs are paper arguments.

[SimultaneousSupport.lean](../../lean/GrossCrossings/Directional/SimultaneousSupport.lean)
proves the existence of a common positive choice given individual
witnesses, the exclusion of nontrivial nonnegative relations modulo
the positive span, and strict separation by a linear functional.
[SimultaneousSlice.lean](../../lean/GrossCrossings/Directional/SimultaneousSlice.lean)
proves convergence of the rescaled integral given the scalar limits,
a uniform bound and null boundaries. It also proves the exact halving
of an even Haar integral by a single nonzero linear inequality.
The change from lattice counts to determinant levels, the analytic
expansion and the full asymptotic laws remain paper proofs.

[SimultaneousMatrix.lean](../../lean/GrossCrossings/Directional/SimultaneousMatrix.lean)
checks the determinant and inverse of the two-star matrix, the two
threshold squares and its quadratic form.
[SimultaneousWeights.lean](../../lean/GrossCrossings/Directional/SimultaneousWeights.lean)
proves the outer product decomposition, uniqueness of the coefficients
including the axial zero, the lengths, and the integer short-vector
test directly for the metric.

[SimultaneousCorrection.lean](../../lean/GrossCrossings/Directional/SimultaneousCorrection.lean)
proves the scalar first and third moments used in (7), and simplifies
the resulting bracket for the given trace inputs.
[SimultaneousBipartite.lean](../../lean/GrossCrossings/Directional/SimultaneousBipartite.lean)
proves the normal equations and residual entry (10) in arbitrary
part size from the three displayed scalar product blocks. The
projection coefficient of $P_{ij}$ for an edge $f$ is
$({\bf1}_{i\in f}-1/a)/(a+1)$. The graph uniqueness argument and
probabilistic limits in (8)–(9) are on paper.
