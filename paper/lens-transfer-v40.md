# A finite transfer for raising the lens-space skeleton

**Research note for review, v40.** This gives a geometric replacement
for the repeated multiplication step following Lemma 3 of the
[finite-dimensional argument](lens-cellular-v36.md). It is a paper
proof. It makes no priority or complete formalization claim.

## Statement

Let $G=C_p$ with $p\ge2$. Model the sphere $\widetilde L=S^{2q-1}$
as the join of $q$ polygon boundaries, **each with $3p$ vertices**.
The generator rotates each polygon by three vertices. This is the
scalar action by $p$th roots of unity under the join homeomorphism
of [the local construction, §1](lens-local-v37.md). In any occupied
polygon a face uses one vertex or two consecutive vertices. A nonzero
multiple of three modulo $3p$ has cyclic distance at least three
from zero. Thus every closed simplex $F$ is vertex-disjoint from
$gF$ for $g\ne1$, and their realizations are disjoint. The orbit cells
of $L=\widetilde L/G$ have embedded closed simplex disks. Write
$\pi:\widetilde L\to L$ for the covering and use tildes for inverse images.

Suppose
$$
 2\le n\le k<m\le2n-2,\qquad q>k+1,\qquad
 A=L^{(n-2)},\quad K=L^{(k)},\quad Y=L^{(m)} .
$$
Point $S^n\subset\mathbb R^n\oplus\mathbb R$ at $e=(0,-1)=\infty$.

**Claim.** If $f:Y\to S^n$ equals $e$ on $L^{(k-1)}$, then $p[f]$
in $[Y/A,S^n]_*$ has a representative equal to $e$ on $K$.
The multiplication is repeated Borsuk addition.

## 1. A contraction upstairs with one extra dimension

Fix one preferred vertex in each polygon. For each nonempty face
$F$ of $\widetilde K$ let $u(F)$ be the preferred vertex of any
polygon unused by $F$. Such a polygon exists since $|F|\le k+1<q$.
On the barycentric subdivision move each barycenter to $u(F)$,
linearly, in decreasing order of $|F|$, moving faces of equal size
simultaneously. Extend affinely on each subdivided simplex at every time.

On a chain $F_1\subsetneq\cdots\subsetneq F_d$, during the move of
$F_i$ the support lies in
$$
 F_i\cup\{u(F_j):j\ge i\}.
$$
All added vertices are compatible with one another and use polygons
outside $F_i$. This face has at most $|F_i|+d-i+1\le |F_d|+1$
vertices. Finally move all preferred vertices to a single preferred
vertex in their common simplex. This last step uses at most $d+1$
vertices on the chain. The formulas agree on faces. The contraction
therefore takes every $j$-skeleton into the $(j+1)$-skeleton throughout.

Composing with $f\pi$ gives a homotopy on $\widetilde K$ from $f\pi$
to $e$, since $k+1\le m$. It fixes $\widetilde A$ at $e$, since
$n-1\le k-1$. In particular equality here is allowed at $k=n$.
The contraction need not commute with the deck action.

## 2. Starting with separated copies

On each closed $k$-cell of $K$, choose $p$ interior points $c_j$ and
a sufficiently small $\rho>0$ so that the closed images of
$x\mapsto (1-\rho)c_j+\rho x$ are pairwise disjoint. Define $f_j$
there by copying $f$ via the inverse affine map on image $j$ and
using $e$ elsewhere. This is continuous since $f=e$ on the boundary.
Varying $\rho$ from one gives a homotopy relative to the boundary,
by pasting on the moving closed image and the complement of its
interior. Thus $f_j\simeq f|_K$ relative to $L^{(k-1)}$.

Number the $p$ lifts of each $k$-cell independently. On lift $j$ use
$f_j\pi$, and on the lower skeleton use $e$. This gives a continuous
map $u:\widetilde K\to S^n$ with at most one value different from $e$
per orbit. Its orbit fold is the ordinary wedge fold of $(f_j)$ on
$K$, hence represents $p[f|_K]$. Reverse the shrinking homotopies
upstairs and append the contraction of §1 to obtain
$$
 H=(h,z):\widetilde K\times I\longrightarrow S^n,\qquad
 H_0=u,\quad H_1=e,\quad H|_{\widetilde A\times I}=e .
$$

### An alternative using disjoint balls in the target

The same starting step also works without shrinking cells. This
variant applies to the single join and to the first-factor cover
in the [primary comparison](lens-primary-v40.md). Let $\pi$ be a
$p$-sheeted covering of a finite $k$-skeleton $K$. Suppose
$f:K\to S^n$ is $e$ on the $(k-1)$-skeleton. Over each open $k$-cell
number the sheets from $1$ to $p$. These numberings need not agree
across boundaries.

In $\mathbb R^n\cup\{\infty\}$ choose $c_1,\ldots,c_p$ and $b>0$
so that the closed balls of radius $1/b$ about the $c_j$ are disjoint.
With the collapse $R_b$ of Section 3 put $T_j(v)=R_b(v-c_j)$,
fixing $\infty$. Each $T_j$ is pointed homotopic to the identity
via $R_{sb}(v-sc_j)$, $0\le s\le1$. This family is jointly
continuous at infinity because the translations are bounded and the
collapse can only increase the norm of a finite value.

On sheet $j$ use $T_j f\pi$, and use $e$ above the lower skeleton.
The result $u$ is continuous, as is the homotopy back to $f\pi$.
Indeed each branch is locally continuous over an open top cell.
At any point over the lower skeleton all finitely many branch
formulas agree at $e$ throughout the homotopy, so the intersection
of their inverse neighborhoods works for every choice of sheet.
At most one value on a fiber is different from $e$ at the separated
end. Its fold downstairs is exactly the fold of $(T_j f)_{j=1}^p$,
which represents $p[f]$. The reverse homotopy followed by a relative
nullhomotopy of $f\pi$ gives the required starting cylinder. Separation
in its interior still requires the next step.

## 3. Separating two lifts throughout the homotopy

Keep the height $z$ unchanged. Approximate $h$ uniformly by an ambient
$C^1$ map on vertex coordinates and time, for instance by polynomial
approximation on the compact domain. Keep the total horizontal error
below $1/2$, so normalization is defined even under straight interpolation.

For each closed simplex $F$ of $\widetilde K$ and $1\ne g\in G$, put
$\beta_F(x)=\sum_{v\in F}x_v$. Change the current approximation $a$ to
$$
 a'(x,t)=a(x,t)+\beta_F(x)U+\beta_{gF}(x)V,\qquad U,V\in\mathbb R^n .
$$
For $x\in F$ the increments at $x,gx$ are $U,V$ respectively.
Avoid the image of $(x,t)\mapsto-(a(x,t),a(gx,t))$ on the entire
coordinate space $\mathbb R^F\times\mathbb R$, inserting zeros outside
$F$. Its dimension is at most $k+2\le m+1<2n$. A $C^1$ image in
this range has dense complement by the Hausdorff dimension bound.
Hence $(U,V)$ can be chosen arbitrarily small. The error bound and
all preceding exclusions of simultaneous horizontal zeros on closed
simplices times $I$ are open conditions by compactness. After finitely
many steps the normalized $(a,z)$ cannot hit the north pole twice
on one orbit at the same time.

By compactness and finiteness of $G$, a common small open cap about
north contains at most one value per orbit at every time. Collapse
its exterior to $e$. Explicitly, in stereographic coordinates with
north at zero use $R_b(v)=v/(1-b\|v\|)$ for $b\|v\|<1$ and $e$
otherwise, fixing $e$. Choose $b>1$ large enough. The support of $R_b$ then
lies in the northern hemisphere. Varying the parameter from zero to
$b$ gives a pointed homotopy from the identity.

After this collapse the end and $\widetilde A\times I$ are exactly
$e$, since their original height is $-1$. To recover the original
start, first apply $R_b$ to $u$ through this pointed homotopy.
Then interpolate $h_0$ to $a_0$ with height $z_0$ fixed, normalizing
and applying $R_b$ throughout. Every original value $e$ stays $e$
after collapse, so these two preliminary paths preserve separation.
We now have a homotopy $D$ from $u$ to $e$ with at most one nonbase
value per orbit at every time. The continuous expression
$$
 e+\sum_{g\in G}\big(D(gx,t)-e\big)
$$
is sphere-valued and invariant. It descends to the required nullhomotopy
of the orbit fold on $K$ relative to $A$.

## 4. Addition, extension and scope

For clarity, the ordinary Borsuk addition used here needs only the
wedge description in [Lemma 2](lens-cellular-v36.md). One can also
verify that description by §3. For any finite tuple of maps on $Y$
or $K$ taking $A$ to $e$, approximate their horizontal components on
the cover and average over $G$ to keep them invariant. For each pair
of indices use small independent constant translations of the two
components. Over each lifted simplex the same image bound applies,
restricting the vertex weights to their affine hyperplane of sum one
and using at most one time variable. This restriction gives
dimension $\le m+1<2n$. Normalization and a common cap produce a tuple
in the wedge. For the componentwise homotopies relative to $A$, first
collapse the original maps through the pointed cap homotopy. Then
interpolate inside the fixed collapse as in §3, keeping $A$ at $e$.
If two wedge tuples are componentwise homotopic relative to $A$,
apply the procedure to the homotopies, restoring both wedge ends as
in §3. Thus inclusion of the wedge into the product induces a bijection
on these relative homotopy classes. Folding defines addition, natural
under restriction. Grouping the summands amounts to folding in stages.

Consequently any representative of $p[f]$ on $Y$ restricts on $K$
to a map homotopic relative to $A$ to the fold of §2. Append the
nullhomotopy of §3. The homotopy extension property of the finite
CW pair $(Y,K)$ extends this path from its given initial map on $Y$.
Since $A\subset K$, the extension fixes $A$. This proves the claim.

In the notation of v36, $n=2P$, $m=2P+2C-1$, $P\ge C+1$ and
$q\ge9P$. Thus $k+1\le m\le4P-3<q$ and $m\le2n-2$.
Starting with a representative infinite on $L^{(n-1)}$, the steps
$k=n,\ldots,n+s-1$ for $1\le s\le m-n=w+1$ produce $p^s[f]$
infinite through dimension $n+s-1$. This is the lens-factor input
to Lemma 6 and includes (1) of v36. The proof uses finite simplices,
approximation, dimension avoidance and homotopy extension. It uses
no cellular obstruction groups. The separate primary comparison for
$E$ on $L\times L$ and the product of bundle sections in v36 still
require their own arguments.
