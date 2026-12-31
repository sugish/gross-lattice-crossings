# A geometric primary comparison on a lens square

**Research note for review, v40.** This paper argument supplies the
primary splitting used in §3 of [the finite-dimensional construction](lens-cellular-v36.md).
It uses ordinary homotopies of sphere-valued maps, finite affine
sections and the orbit fold of [the transfer note](lens-transfer-v40.md).
It makes no priority or full formalization claim.

## 1. Statement and conventions

Use the parameters of v36. Thus $p$ is an odd prime, $P=p^b$ with
$b\ge1$, $n=2P\ge6$, and $n<m\le2n-2$. Let
$L=S^{2q-1}/C_p$, $X=L\times L$, and
$$
 K=X^{(n)},\qquad A=X^{(n-2)},\qquad Y=X^{(m)}.
$$
Use the [polygon join model](lens-local-v37.md) with $3p$ vertices
per polygon and the product cell structure. Write
$D=\lambda_1^\vee$, $B=\lambda_2$, $\xi=D\otimes B$, $V=P\xi$.
Thus the two line characters on the double sphere cover are $u^{-1}$
and $v$, respectively, for $(u,v)\in C_p^2$. A coefficient before a
line denotes a direct sum. All frames in this note are complex unitary.

For a space $M=L$ or $X$, let $A_M=M^{(n-2)}$ and $Y_M=M^{(m)}$.
As in v36, assume frames for $P\lambda^\vee$, $P\lambda$ and $V$
on the respective $Y_M\setminus A_M$. Write $S^n$ as the one-point
compactification of $\mathbb C^P$, pointed at $\infty$. A section
of the compactified bundle, infinite on $M^{(n-1)}$, is expressed in
the frame on $Y_M\setminus A_M$ and extended by infinity on $A_M$.
This is continuous by preservation of norms. Denote the resulting
scalar classes on $Y/A$ by $X_1,X_2,Z$, pulling the first two back
by the respective projections.

**Claim.** We can choose the three compactified sections on the full
bases, each homotopic to the zero section and infinite near the
respective $(n-1)$-skeleton, so that
$$
 [Z|_K]=[X_1|_K]+[X_2|_K]\quad\text{in }[K/A,S^n]_* . \tag{1}
$$
Consequently $E=Z-X_1-X_2$ on $Y/A$ admits a representative infinite
on $K$. We choose the representatives at the outset of v36. No
independence assertion about arbitrary initial sections is required.

We use ordinary Borsuk addition in dimension at most $2n-2$. A tuple
with at most one finite entry at each point represents the sum by
folding to that entry, or infinity if none exists. See v36, Lemma 2
and the transfer note, §4. Every homotopy of scalar maps on $K$
below is relative to $A$, with the same convention on covers.

## 2. Finite choices of sections

On the first copy of $L$ choose $2P$ sections $a_i$ of $\lambda^\vee$
and on the second choose $2P$ sections $b_i$ of $\lambda$. Use the
first $P$ of each initially and reserve the others for replacements.
On the sphere assign complex values to representatives of vertex orbits,
extend by the corresponding character on vertices, and interpolate by
real affine maps on each simplex. This defines equivariant functions
and therefore sections. We use their pullbacks to $X$ as well.

Make the following choices simultaneously within each list. Any $d$
distinct entries have no common zero on a face of dimension less
than $2d$, and at most one common zero on a $2d$-face, necessarily
in its interior. Indeed the vertices of each face belong to distinct
orbits, since a nonidentity rotation moves a closed face off itself.
For $d\ge1$ the vectors of values in $\mathbb R^{2d}$ at those
vertices can thus be prescribed independently for that face. Require
linear independence for at most $2d$ vertices and affine independence
for $2d+1$. Each condition is open dense by the nonzero minor test.
There are finitely many conditions. For $d=0$ the assertion simply
counts the point of a vertex.

In particular any vector of $s$ distinct first-list entries and $t$
distinct second-list entries has no zero below dimension $2(s+t)$
and only finitely many zeros through that dimension. They lie in
open product cells of dimensions $(2s,2t)$, by applying the two
conditions separately.

Use the bundle vectors
$$
 a=(a_i)_{i=1}^P,\qquad b'=(b_i)_{i=1}^P,\qquad
 c=(a_i\otimes b_i)_{i=1}^P
$$
for the three classes in §1. At a zero of $c$, for every index at
least one factor vanishes. Thus $c$ has no zero below dimension $n$.
At a zero of $c$ on $K$ exactly one factor vanishes at each index, since $P+1$
vanishing entries require dimension at least $n+2$.

For each of $a,b',c$ on its base $M$, write $v$ for the vector and
let $\rho_M(x)=[\operatorname{dist}(x,M^{(n-1)})-\delta]_+$ with
$\delta>0$ small enough that $v\ne0$ wherever $\rho_M=0$.
This is possible by compactness. The compactified homotopy
$$
 \frac{\tau v(x)}{1-\tau+\tau\rho_M(x)},\qquad 0\le\tau\le1,
$$
takes the value infinity at a zero denominator. The numerator is
then nonzero, giving continuity. These terminal sections have the
properties required in §1. Their finite zeros are precisely the
zeros of the input vectors.

## 3. Splitting into scalar maps

For $0<s<P$ use the bundle $F_s=sD\oplus(P-s)B$. We need a frame
of $F_s$ only on $K\setminus A$. In fact both $D$ and $B$ have a
unit frame there. On the barycentric subdivision of the lifted
product complex, for either character choose phases in $C_p$ at
the barycenters of cells of ranks $n-1,n$ on orbit representatives
and extend equivariantly. Cell stabilizers are trivial by face
separation. Use zero at lower ranks. Interpolate linearly. At a point
over $K\setminus A$ the barycentric chain has at least one and at most
two positive contributions of those ranks. Two phases in $C_p$ are
never opposite, so normalization gives the frame. This is the two-rank
case of [the local tag construction](lens-local-v37.md). Fix the same
ordered direct-sum frame for every subset of a given size $s$.

For $I\subset\{1,\ldots,P\}$, put $s=|I|$ and take the vector
$$
 c_I=((a_i)_{i\in I},(b_j)_{j\notin I}),
$$
in increasing order inside each block. For $0<s<P$ let $f_I$ on
$K\setminus A$ be its scalar expression in the chosen frame divided
by $\operatorname{dist}(x,A)$, extended by infinity on $A$. Since
$c_I$ is nonzero on $A$, the extension is continuous. For the two
extreme subsets define $f_{\{1,\ldots,P\}}=X_1|_K$ and
$f_\varnothing=X_2|_K$ using the actual scalar representatives of §2.
In particular the extreme terms use the projected denominators and
the original single-factor frames.

The zero sets of the $f_I$ are disjoint and their union is the zero
set of $Z|_K$ by §2. Each zero is in the interior of an $n$-cell.
Choose disjoint closed balls around them inside these open cells.
Shrink the balls so that at a zero indexed by $I$ every complementary
factor stays nonzero and the denominators for $Z$ and $f_I$ stay
positive. In the extreme cases the relevant projected point is in
an open $n$-cell of $L$, so the projected frame is defined nearby.

On each such ball the scalar expressions satisfy
$$
 Z(x)=M(x) f_I(x),\qquad M(x)\in GL_P(\mathbb C).
$$
Indeed tensoring each entry with its complementary nonzero factor,
permuting the entries back into coordinate order, changing frames
and correcting the positive denominators give this continuous complex
linear isomorphism. The first line already has character $u^{-1}$.
Tensoring with a fixed nonzero vector in the other line is complex
linear, including on the dual line. No extra conjugation or sign is
introduced. Contract the ball to its center in the argument of $M$,
then connect the constant matrix to the identity. For example the
complex affine pencil joining the two matrices is singular for only
finitely many parameter values, which a path can avoid.

Apply the same radial collapse of the transfer note, §3, to all
scalar maps, with a sufficiently large parameter. Outside the interiors of
the balls all values collapse to infinity. On each ball all other
$f_J$ collapse to infinity as well. Along the matrix homotopy the
boundary values remain nonzero, hence collapse to infinity uniformly.
All three assertions follow by compactness and finiteness. Thus the
collapsed $Z$ is homotopic on the balls, fixing their boundaries, to
the fold of the collapsed $f_I$. Since radial collapse is pointed
homotopic to the identity, we obtain
$$
 [Z|_K]=\sum_I[f_I]. \tag{2}
$$

## 4. Changing the list while fixing the lower skeleton

For fixed $0<s<P$, all the $f_I$ with $|I|=s$ have one class $u_s$.
Replace one occupied slot at a time by a previously unused reserve
entry of the same type. Use a fixed final list, for example the first
$s$ reserve entries of the first list and the first $P-s$ reserve
entries of the second, always in that order. Keep the frame of $F_s$
and the denominator $\operatorname{dist}(x,A)$ fixed throughout.

During one replacement the other $P-1$ slots have only finitely
many common zeros on $A$ by §2, since $\dim A=2(P-1)$. The old
entry $v$ and the new entry $v'$ are nonzero at all these points.
Choose a phase $\gamma\in S^1$ so that $v$ and $\gamma v'$ never
point in opposite directions there. Each point forbids one phase,
using the ratio of the two vectors in the same complex line.
Interpolate linearly from $v$ to $\gamma v'$, then rotate the phase
back to one. The whole vector stays nonzero on $A$ throughout.
Compactness gives a positive lower norm bound near $A$ uniformly
in time. Dividing by the fixed denominator and extending by infinity
therefore gives a homotopy relative to $A$. This proves the assertion
without exchanging unequal frames.

## 5. A transfer in one coordinate

Restrict the cover $S^{2q-1}\times L\to L\times L$ to $K$ and call it
$\pi_1:\widehat K\to K$. The pullback of $D$ is trivial, with a
unit section from the specified lift of the first coordinate.
Pull back a mixed vector, its frame off $A$ and its denominator.
Change one first-list entry to this unit section by the argument of §4.
The exceptional points on $\pi_1^{-1}A$ are finite because the cover
is finite. The replacement is nonzero everywhere. The vector at the
end therefore has no zeros on $\widehat K$, so radial collapse sends
its scalar map to infinity by a homotopy fixing $\pi_1^{-1}A$.
This proves $\pi_1^*u_s=0$ as a relative class. The pulled-back frame
is used throughout, even though the new entry uses a global unit
section of a trivial line.

We spell out why this implies $p u_s=0$ on $K/A$. First radially
collapse $f_I$ sufficiently to be infinite on $X^{(n-1)}$. This is
possible by the location of its zeros. The new representative $f$
still pulls back to a relatively null map. Apply §§2–4 of the
[transfer note](lens-transfer-v40.md), using this nullhomotopy in
place of its §1 contraction. Here are the details for product cells.

* On each closed $n$-cell, a convex product of simplices, put $p$
  copies of $f$ in disjoint small homothetic copies of the cell.
  Each copy is homotopic to $f$ relative to the boundary. Number the
  $p$ lifts independently over each cell and use the corresponding
  copy on each lift. On boundaries every value is infinity. This
  gives a map on $\widehat K$ with at most one finite value per orbit,
  whose fold represents $p u_s$. Undo the shrinkings upstairs, then
  use the relative nullhomotopy to infinity.
* Pull this homotopy $(h,z)$ back to the inverse image of $K$ in
  the product of the two spheres, using horizontal coordinates $h$
  and height $z$ with infinity at the south pole. Approximate only
  $h$ by ambient $C^1$ maps and average over the second deck group.
  This preserves uniform accuracy and gives invariance in the second
  coordinate. Two lifts to be compared may therefore be written as
  $(x,y)$ and $(gx,y)$ with the same second coordinate. For each
  pair of lifted faces $F,G$ of total dimension
  at most $n$ and each nonidentity first rotation $g$, add
  $\beta_F(x)U+\beta_{gF}(x)V'$ to the current approximation $a$,
  where $x$ is the first coordinate, $\beta_F$ sums the vertex
  weights on $F$, and $U,V'\in\mathbb R^n$. On $F\times G$ the
  two increments at $(x,y)$ and $(gx,y)$ are $U,V'$ respectively.
  The forbidden pair is $-(a(x,y,t),a(gx,y,t))$. Its image has dense
  complement, since the full coordinate domain of this $C^1$ map
  has dimension
  $$
     |F|+|G|+1\le n+3<2n .
  $$
  Here $|F|,|G|$ count vertices and the extra variable is time.
  Choose small perturbations preserving earlier exclusions on compact
  face products times the interval and keeping the total error below
  $1/2$. The result still descends to $\widehat K$.
* Normalize with the old height and collapse outside a common small
  north cap as in the transfer note, §3. The cap can be chosen by
  compactness since no two distinct first-coordinate lifts hit north
  at the same time. The terminal map and the map on $\pi_1^{-1}A$
  have original height $-1$, so the collapse fixes them at infinity.
  At the start, first collapse the original separated map through
  the pointed radial homotopy, then interpolate its horizontal part
  to the approximation inside the fixed collapse. Every original
  infinity stays infinite. Separation is thus maintained, and the
  continuous orbit fold gives a relative nullhomotopy of $p u_s$.

Finally $\binom Ps$ is divisible by $p$ for $0<s<P$ since $P$ is
a power of $p$. Equations (2) and $p u_s=0$ give (1). Restriction
of Borsuk addition is natural, so any representative of $E$ on $Y/A$
is relatively null on $K$. Homotopy extension for the finite CW pair
$(Y,K)$ makes it infinite on $K$, keeping $A\subset K$ fixed.

**Scope.** The argument replaces the Euler class comparison and its
primary obstruction step for the specified choices in v36. It still
uses the initial frames there, ordinary Borsuk addition, dimension
avoidance, and homotopy extension. The product of bundle sections and
the passage from a homotopy of poles to a difference map remain
separate steps.
