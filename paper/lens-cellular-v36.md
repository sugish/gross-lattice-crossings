# A finite-dimensional construction of cyclic difference maps

**Provisional alternative proof, research draft v36.** This is a paper
argument. The [formal scope and remaining inputs](lens-geometry-v38.md) are recorded separately. The construction uses choices
of cellular homotopies and a finite-dimensional perturbation. It gives an
existence proof and does not prescribe polynomial coordinates for the map.

Write $S(d)$ for the unit sphere of $\mathbb C^d$ and $L(d)=S(d)/C_p$
for the quotient by scalar $p$th roots of unity. Throughout, $p$ is an odd
prime. A difference map into $S(K)$ is a continuous map satisfying
$$
 D:S(q)\times S(q)\longrightarrow S(K),\qquad
 D(ux,vy)=u^{-1}v D(x,y)\quad(u,v\in C_p).
$$

**Theorem.** Choose integers $C\ge2$ and
$$
 b=\left\lceil\frac C{p-1}\right\rceil,\qquad
 a\ge b+2C-2,\qquad q=p^a,\qquad K=2q-C.
$$
There is a difference map into $S(K)$. Also $p\nmid\binom{2q}{q}$.
In particular $C$ can tend to infinity at fixed $p$.

We use only ordinary homotopies between maps or sections of
finite-dimensional sphere bundles. The main issue is that the bundles
used for individual terms of a sum need not be trivial on the base.
We choose frames on the part where each term is allowed to differ from
the point at infinity. A spare cell dimension permits a homotopy of one
factor at a time. This will also suffice to permute the factors.

## 1. Bundles, cells and dimensions

Put
$$
\begin{gathered}
 P=p^b,\quad Q=p^{a-b},\quad t=2Q-1,\quad n=2P,\quad
 w=2C-2,\quad m=n+w+1,\\
 r=2(P-C),\qquad N=tn+r=2K,\qquad
 L=L(q),\quad X=L\times L,\quad T=X^{(tn+w)}.
\end{gathered}
$$
Choose a finite smooth triangulation of $L$ and give all products the
product cell structure. Write $B^{(i)}$ for the $i$-skeleton. Products
here are finite regular cell complexes with their usual barycentric
subdivisions. We have
$$
\begin{split}
 &P\ge 1+b(p-1)\ge C+1,\qquad Q\ge p^{2C-2}>2C,\qquad r\ge2,\\
 &m=2P+2C-1\le 2n-2,\qquad m<2q-1,\qquad
 \dim X=4q-2=N+w,\\
 &tn+w\le 2tn-2,\qquad \dim X+2=4q<2N .
\end{split}
$$
For the last strict inequality use $q>C$. In particular $T$ is a
subcomplex of $X$.

Use the associated line $\lambda$ on $L$ with the convention
$(x,z)\sim(ux,uz)$. Write $\lambda_i$ for its two pullbacks, and put
$$
 \xi=\lambda_1^\vee\otimes\lambda_2,\qquad
 V=P\xi,\qquad W=(P-C)\xi .
$$
An integer before a bundle denotes direct sum. Thus $V$ has real rank
$n$, $W$ has real rank $r$, and $tV\oplus W=K\xi$.

For a real metric vector bundle $F$ write $S^F$ for its fiberwise
one-point compactification, with sections $0$ and $\infty$. These are
distinct from the unit sphere bundle of $F$. The canonical identification
$S^F\wedge_B S^{F'}=S^{F\oplus F'}$ is the smash product in each fiber
over $B$. It takes the two zero vectors to the zero vector. A factor at
infinity gives infinity. Our goal is a homotopy of sections from $0$ to
$\infty$ in $S^{K\xi}$. Section 6 converts such a homotopy into a unit
section using an ordinary dimension count.

**Lemma 1 (frames on a small complex).** If $A$ is a finite complex of
dimension at most $2C+1$ and $\mu$ is a complex line with
$\mu^{\otimes p}$ trivial, then $P\mu$ has a unitary frame.

*Proof.* Work in the Grothendieck ring of complex bundles on $A$, formed
by taking formal differences under direct sum, with tensor product as
multiplication. Put $z=[\mu]-1$. The bundle $(C+1)\mu$ has a nowhere-zero
section by extension over cells, since its unit sphere $S^{2C+1}$ is
$2C$-connected. This covers cells up to and including dimension $2C+1$.
Its alternating sum of exterior powers vanishes by splitting off a
trivial line, so $z^{C+1}=0$. Now $(1+z)^p=1$ gives
$$
 pz\left(1+\sum_{j=2}^{p-1}\frac{\binom pj}{p}z^{j-1}\right)=-z^p .
$$
The parenthesis is an integral unit by nilpotence. Hence $pz^k$ belongs
to the ideal $(z^{k+p-1})$ for $k\ge1$. Iteration gives
$Pz\in(z^{1+b(p-1)})=0$.

Equality of the two bundle classes of rank $P$ means they become
isomorphic after adding a common bundle. That bundle has a complement in
a trivial bundle by a finite partition of unity. To cancel one trivial
line from $F\oplus\mathbb C\cong\mathbb C^{s+1}$ with
$\operatorname{rank}_{\mathbb C} F=s\ge P$, make the isomorphism unitary.
The last unit vector gives a map $A\to S^{2s+1}$ homotopic to a constant
since $2s+1\ge 2P+1>2C+1$. Pulling back its orthogonal complement along the homotopy
shows $F$ is trivial. Repeat until all added lines have been removed.
This proves the frame assertion. $\square$

For $B=X$ or $L$ put
$$
 Y_B=B^{(m)},\qquad A_B=B^{(n-2)},\qquad U_B=Y_B\setminus A_B.
$$
In the barycentric subdivision of $Y_B$, keep the vertices corresponding
to cells of dimension at least $n-1$. The subcomplex spanned by these
vertices is a deformation retract of $U_B$. In each subdivided simplex,
discard the other barycentric coordinates and renormalize the retained
ones, interpolating linearly to this retraction. A chain of retained
cells has dimensions between $n-1$ and $m$, hence the subcomplex has
dimension at most $m-n+1=w+2=2C$. Lemma 1 and homotopy invariance of
vector bundles provide a unitary frame for $V$ on $U_X$ and for
$P\lambda^\vee$ and $P\lambda$ on $U_L$. Fix the frames once.

## 2. Addition and cellular obstructions

**Lemma 2 (addition by a wedge).** On a finite complex $B$ of dimension
at most $2d-2$, $d\ge2$, homotopy classes of sections of a bundle of
pointed $d$-spheres with structure group $O(d)$ form a commutative
monoid under fiberwise Borsuk addition. Its identity is the section at
infinity. The same construction works relative to a subcomplex on
which sections equal infinity. For an ordinary sphere as target it gives
an abelian group, and pullback of the fundamental cohomology class is
additive. For the ordinary construction see the
[account of Borsuk addition in the introduction to Motivic stable cohomotopy and unimodular rows](https://www.sciencedirect.com/science/article/abs/pii/S0001870823005583).
We include the argument for sections.

*Proof.* In each fiber the inclusion of a wedge of $s$ copies of $S^d$
in the product has relative cells in dimensions at least $2d$.
Consequently the inclusion induces a bijection on section homotopy
classes over $B$, also in the indicated relative problem. Indeed one can
deform a section of the product into the wedge over successive cells
by trivializing over each characteristic disk and using the vanishing
relative homotopy groups through degree $2d-1$. For uniqueness apply
the same argument on $B\times I$ with the ends fixed. The dimension is
then at most $2d-1$. Equivalently one may apply cellular lifting to the
mapping path fibration of the inclusion.

Represent a tuple of classes by a section of the wedge and fold to
one sphere. The bijection for all finite tuples proves independence,
associativity and commutativity, by folding in groups or in a different
order. In particular representatives which already take values in the
wedge can simply be folded. In the untwisted case the sum of the identity
of $S^d$ and a pointed reflection has degree zero, as seen by pulling
the fundamental class back along the fold. It is nullhomotopic by the
degree theorem. Precomposition gives an inverse for each class, including
classes on quotients by subcomplexes. The same description of the fold
proves additivity in cohomology. $\square$

Use this addition on the groups
$$
 \mathcal A_B=[Y_B/A_B,S^n]_* .
$$
All maps are pointed at $\infty$. Every class has a representative
equal to $\infty$ on $B^{(n-1)}$ by cellular approximation. Homotopies
between such representatives in $\mathcal A_B$ are only required to
fix $A_B$. That distinction is needed below.

**Lemma 3 (raising the skeleton).** Let $n\le k\le m-1$. If a
representative $f$ of $\alpha\in\mathcal A_B$ equals $\infty$ on
$B^{(k-1)}$, it has a cellular obstruction
$$
 o_k(f)\in H^k(Y_B,A_B;\pi_k S^n).
$$
If this class is zero then $\alpha$ has a representative equal to
$\infty$ on $B^{(k)}$. For the sum of several copies one may choose
a representative fixed at infinity on $B^{(k-1)}$ whose obstruction
is the corresponding multiple. At $k=n$ the class is pullback of the
orientation generator, using the degree identification
$\pi_n S^n=\mathbb Z$.

*Proof.* On each oriented $k$-cell take the class of its characteristic
disk with boundary collapsed under $f$. This cochain is a cocycle
because $f$ extends over the $(k+1)$-cells. In detail, collapsing
$B^{(k-1)}$ in the $k$-skeleton gives a wedge of $k$-spheres, and
the components of an attaching map into this wedge in dimension $k$
are its cellular incidence numbers. If the cocycle is a coboundary,
prescribe a homotopy from infinity to itself on the $(k-1)$-cells with
the corresponding signed cochain of elements of $\pi_k S^n$, keeping
the $(k-2)$-skeleton fixed. The obstruction on the boundary of each
$k$-cell times the interval is the old value minus this coboundary,
with the sign chosen by the orientation of the interval. Extend across
these cylinders with final value infinity and then use homotopy
extension over $Y_B$. We keep $A_B$ fixed since $k-2\ge n-2$.
For sums compress the tuple to the wedge relative to $B^{(k-1)}$ by
Lemma 2. On each $k$-cell the fold gives the ordinary sum in $\pi_k S^n$
because the wedge inclusion is an isomorphism on $\pi_k$ in this range.
At $k=n$ the construction is precisely the cellular degree cocycle.
$\square$

For any constant abelian group $M$ and $n\le k\le m-1$ there are
isomorphisms
$$
 H^k(Y_L,A_L;M)\cong H^k(Y_L;M)\cong H^k(L;M).
$$
The first follows from $\dim A_L=n-2$, and the second uses all cells
through degree $k+1$. The last group is killed by $p$, since the
$p$-sheeted cover $S^{2q-1}\to L$ has zero cohomology in these degrees.
Indeed the sum of a cochain over all lifts of each singular simplex
commutes with coboundaries and after pullback is multiplication by $p$.
Thus for every $\alpha\in\mathcal A_L$,
$$
 p^{w+1}\alpha\ \text{has a representative equal to }\infty
 \ \text{on }L^{(m-1)}. \tag{1}
$$
Apply Lemma 3 from $k=n$ through $k=m-1$, a total of $m-n=w+1$
steps. No information on the groups $\pi_k S^n$ is needed.

## 3. Scalar representatives for the three sections

**Lemma 4 (local frame and primary class).** Let $F$ be any of the
rank $n$ real bundles framed above on $U_B$. The zero section of $S^F$
on $B$ can be homotoped to a section $\sigma_F$ equal to infinity on a
neighborhood of $B^{(n-1)}$. On $Y_B$ its expression in the chosen
frame, extended by infinity on $A_B$, gives a class
$\alpha_F\in\mathcal A_B$. Its primary class maps to the ordinary
Euler class $e(F)|_{Y_B}$ under
$H^n(Y_B,A_B;\mathbb Z)\cong H^n(Y_B;\mathbb Z)$.

*Proof.* The two sections are homotopic over the $(n-1)$-skeleton by
$(n-1)$-connectivity of $S^n$. Extend the homotopy over $B$. Homotopy
extension for sections here follows by trivializing over each cell
disk and using the cylinder retraction onto the bottom and sides.
To make the section identically infinite near the skeleton, apply a
fiberwise radial homotopy from the identity to a map collapsing the
outside of a large ball to infinity. For example, at time $s$ use
$v/(1-s\|v\|)$ if $s\|v\|<1$, and infinity otherwise, fixing infinity.
The final section is infinite on a neighborhood by continuity.

Use the orientation of $\mathbb C^P$ and identify $S^n$ with its
one-point compactification. The Thom class in
$H^n(S^F,\infty(B);\mathbb Z)$ restricts in an oriented frame to the
orientation generator pulled back from $S^n$. Its pullback by
$\sigma_F$ in absolute cohomology is the Euler class, by homotopy to
the zero section. For the comparison on $Y_B$ one can first work
relative to the open neighborhood of $A_B$ where $\sigma_F=\infty$,
excise $A_B$, and use the frame there. Passing to the pair
$(Y_B,A_B)$ proves the claim. All frames are unitary, so the comparison
has sign $+1$. $\square$

Write $Z=\alpha_V$. Define $X_1,X_2\in\mathcal A_X$ by taking
$\alpha_{P\lambda^\vee}$ and $\alpha_{P\lambda}$ on $L$ and then pulling
back by the respective projections of pairs
$(Y_X,A_X)\to(Y_L,A_L)$. Let
$$
 E=Z-X_1-X_2,\qquad x=c_1(\lambda_1^\vee),\qquad y=c_1(\lambda_2).
$$
The image of the primary class of $E$ is the restriction of
$$
 (x+y)^P-x^P-y^P=0\quad\text{in }H^{2P}(X;\mathbb Z).
$$
Indeed $x=-c_1(\lambda_1)$, and the sign of the first factor is
already included in $x$. All three expressions use the complex
orientation and the Euler class of a sum of complex lines is the
product of their first Chern classes. Both $px$ and $py$ are zero.
All mixed coefficients are divisible by $p$ since $P$ is a power of
$p$. Lemma 3 therefore gives a representative of $E$ equal to infinity
on $X^{(n)}$.

## 4. The symmetric product on a truncated diagonal

We need a product of scalar classes with values in sections of the
possibly nontrivial bundle $S^{tV}$ on $T$. The next lemma constructs
exactly this operation. All homotopies of sections are over their
specified base.

**Lemma 5.** There is a symmetric operation
$$
 \Phi:\mathcal A_X^t\longrightarrow
 \{\text{homotopy classes of sections of } S^{tV}|_T\}
$$
additive in each variable for the addition of Lemma 2. It has the
following properties.

1. $\Phi(Z,\ldots,Z)$ is the class of the zero section.
2. If one entry has a representative infinite on $X^{(m-1)}$, the
   product represents the infinity section.
3. If at least $w+1$ entries are $E$, or if at least $Q$ entries are
   $X_i$ for a fixed $i$, the product represents the infinity section.

*Proof.* Choose a cellular approximation $d:L\to L^t$ to the diagonal,
with a homotopy from the diagonal. Use $d$ on each factor of $X$,
regroup the outputs into $t$ pairs, and denote the resulting map
$X\to X^t$ by $D_0$. Its restriction to $T$ is cellular and lands in
$(X^t)^{(tn+w)}$. Moreover for each input point the sum of the cell
dimensions in the first coordinates of the output is at most $2q-1$.
The same holds for the second coordinates.

For each entry choose a representative infinite on $X^{(n-1)}$.
Use the fixed frame of **$V$** on $U_X$ to turn every such scalar map
into a section of $S^V$ on $Y_X$, putting infinity on $A_X$. This is
continuous even for a homotopy of scalar maps relative to $A_X$,
since unitary changes of frame preserve distance to the point at
infinity in the round metric. In this step the same frame is used for
all entries, including the two classes pulled back from the factors.

Smash the sections externally in the ordered fibers over $X^t$.
Here is the precise extension convention on cells. On a product cell
with factor dimensions $d_1,\ldots,d_t$ and total dimension at most
$tn+w+1$, if some $d_i<n$, put infinity on its closure. Otherwise
$$
 d_i\le tn+w+1-(t-1)n=m
$$
for each $i$, so the smash is defined on the closure. These rules
agree on faces because a low-dimensional factor is infinite. The
finite closed cells therefore give a continuous section on that
skeleton, of the compactification of $\bigoplus_i\mathrm{pr}_i^*V$.
For total dimension at most $tn+w$, each dimension in a potentially
nonconstant cell is at most $m-1$.

Pull back along $D_0|_T$. The chosen homotopy from the diagonal to
$D_0$ identifies the resulting sum of bundles with $tV|_T$. Specifically,
$V$ is associated to the finite cover $S(q)^2\to X$ by a unitary
representation. Transport along a path uses the lift of that path to
the cover and leaves the representation vector unchanged. This
transport varies continuously in families, respects concatenation and
depends only on homotopy of paths relative to the endpoints. Use
transport back to the diagonal to define $\Phi$.

**Independence of representatives.** Change one representative at a
time through a homotopy relative to $A_X$. On the skeleton of total
dimension at most $tn+w$, the varying factor must have dimension at
least $n-1$ and the others at least $n$ to contribute. Thus the varying
dimension is at most $n+w=m-1$ and every other dimension is at most
$n+w+1=m$. The same closed-cell construction gives the required
homotopy. We never change two representatives at the same time here.

**Additivity.** For two choices in one variable, compress their pair
to the wedge relative to $X^{(n-1)}$ on $Y_X$ as in Lemma 2. The two
projections still represent their original classes. After applying
the frame, smashing with the other entries and transporting, the two
resulting sections still lie in the fiberwise wedge. Folding them
is exactly the product formed with the folded representative. Lemma 2
applies on $T$ since $\dim T\le2tn-2$. The zero scalar class, represented
by the constant map at infinity, gives the identity of this monoid.

**Symmetry.** For a permutation $\rho$ connect $D_0|_T$ to
$\rho D_0|_T$ by going back along the chosen homotopy to the diagonal
and then forward along its permuted copy. Use cellular approximation
on $T\times I$ relative to the two ends. This homotopy now lands in
$(X^t)^{(tn+w+1)}$, precisely the extra dimension allowed above.
The transport between the ends is unchanged, because the two
homotopies agree up to homotopy relative to the ends. Pulling the
external smash along this cellular homotopy compares the products
after transport back to the same diagonal bundle. The only remaining
change is a permutation of the $t$ identical $V$ summands. A path
in $U(t)$ from the permutation matrix to the identity acts on the
multiplicity space of $tV$ and gives a bundle homotopy fixing infinity.
This proves symmetry without a sign.

**Values.** For $Z$ the conversion by the frame returns the actual
section $\sigma_V$ restricted to $Y_X$. Therefore the product agrees
on $T$ with the pullback of the external smash of the full sections
$\sigma_V$ on $X$. Homotoping those sections to zero proves (1).
The bound $m-1$ on all contributing dimensions proves (2).
If $w+1$ entries are $E$, the sum of the dimensions needed for a
non-infinite value is at least $tn+w+1$. If $Q$ entries are $X_i$,
use the representatives pulled back from the corresponding factor of
$L\times L$. They require at least $Qn=2q$ dimensions in that one
coordinate, exceeding $2q-1$ by construction of $D_0$. This proves
(3). $\square$

## 5. The binomial coefficients and the remaining summand

**Lemma 6.** The zero and infinity sections of $S^{tV}|_T$ are
homotopic.

*Proof.* Substitute $Z=X_1+X_2+E$ in every argument of Lemma 5.
By additivity and symmetry a term with multiplicities $k,l,j$ has
coefficient $\binom{2Q-1}{k,l,j}$. We use only addition of sections
in the target monoid. By Lemma 5 the only cases to check satisfy
$$
 k,l<Q,\qquad 1\le j\le w<Q,\qquad k+l+j=2Q-1.
$$
Here $j=0$ is impossible and $k,l>0$. Write
$\alpha=Q-k$, $\beta=Q-l$. Then $\alpha+\beta=j+1$ and
$1\le\alpha,\beta\le j$.

For $h=\lfloor\log_p j\rfloor$ and $h<i\le a-b$, the two least
nonnegative residues of $k,l$ modulo $p^i$ sum to
$2p^i-(j+1)\ge p^i$. The factorial valuation formula, or Kummer's
carry count, gives
$$
 v_p\binom{2Q-1}{k,l,j}\ge v_p\binom{k+l}{k}
 \ge a-b-h .
$$
One must also count the $j$ extra dimensions consumed by $E$. Put
$s=w+1-j$. Since $a-b\ge w$ and $h\le j-1$, the coefficient
is divisible by $p^s$. By additivity we may put this multiple on one
$X_1$ argument. The first $s$ steps in the proof of (1) give a
representative of $p^s X_1$ infinite through dimension $n+s-1$,
by pulling back from $L$. Consequently the required total dimension
is at least
$$
 tn+s+j=tn+w+1.
$$
Thus the term is the infinity section. All terms have this value,
and Lemma 5(1) proves the assertion. $\square$

**Lemma 7.** The zero and infinity sections of $S^{K\xi}$ on $X$
are homotopic.

*Proof.* Deform the zero section of $S^W$ to a section $\sigma_W$
infinite on $X^{(r-1)}$ by the same connectivity argument as in
Lemma 4. Take a cellular approximation $X\to X\times X$ to the
diagonal, and use transport along the chosen homotopy to identify
the sum pulled back from the two factors with $tV\oplus W$.
On $(X\times X)^{(N+w)}$ smash the homotopy of Lemma 6 in the first
factor with $\sigma_W$ in the second. On cells of second dimension
less than $r$ use infinity. Else the first dimension is at most
$N+w-r=tn+w$, so the homotopy is defined there. These formulas agree
on faces. Its initial section is the external smash of the zero
section of $tV$ and $\sigma_W$, which pulls back to a section homotopic
to zero. Its final section is infinity. $\square$

See also the [coordinate-face alternative](lens-geometry-v38.md#an-explicit-zero-set)
to this step. It fixes the zero set of the residual vector in advance.

## 6. From opposite poles to a unit section

**Lemma 8.** Let $F$ be a smooth real metric bundle of rank $d$ on
a closed smooth manifold $M$ with $\dim M+2<2d$. If the zero and
infinity sections of $S^F$ are homotopic through sections, then $F$
has a continuous unit section.

*Proof.* Identify $S^F$ with the unit sphere bundle of $F\oplus\mathbb R$
by the formula
$$
 v\longmapsto
 \left(\frac{2v}{1+\|v\|^2},\frac{1-\|v\|^2}{1+\|v\|^2}\right).
$$
Zero is the north pole and infinity the south pole. Let $H=(h,z)$ be
a homotopy from north to south. We can take it smooth with the endpoints
fixed. Indeed make it constant in collars of the endpoints, embed the
vector bundle in a trivial Euclidean bundle, approximate the coordinate
functions uniformly by smooth ones, and use a smooth cutoff in the
collars to retain the prescribed ends. Orthogonal projection and
normalization of a sufficiently close approximation give the desired
smooth homotopy.

Choose finitely many smooth sections $s_1,\ldots,s_J$ spanning $F$
at every point, using local frames and a partition of unity. For
parameters $A,B\in\mathbb R^J$ in a small open ball about zero put
$$
 h_{A,B}(x,u)=h(x,u)+
 u(1-u)\sum_{i=1}^J(A_i+uB_i)s_i(x).
$$
Compactness lets us normalize $(h_{A,B},z)$ for all these parameters.
The perturbation fixes the endpoints, but need not fix any interior
portion of the collars.

For $0<u,v<1$ with $u\ne v$ consider the section of the pulled-back
$F\oplus F$ given by
$$
 (x,u,v,A,B)\longmapsto
 (h_{A,B}(x,u),h_{A,B}(x,v)).
$$
Its derivative in the parameter variables alone surjects onto
$F_x\oplus F_x$. The two rows $(1,u)$ and $(1,v)$ are independent,
the time factors are nonzero, and the $s_i(x)$ span each fiber.
Hence this section is transverse to the zero section. This is the
finite-dimensional setting of the
[parametric transversality theorem in Torres, Notes on Differential Topology, §9](https://web.ma.utexas.edu/users/gdavtor/notes/diff_top_notes.pdf#page=19),
with no boundary in the time domain. Here the dimension count can be
seen directly. The zero manifold has dimension $\dim M+2+2J-2d<2J$. Projection to the
parameter ball has image of measure zero by
[Sard's theorem, MIT 18.965, Lectures 10–11, Theorem 12.3](https://ocw.mit.edu/courses/18-965-geometry-of-manifolds-fall-2004/10813941582d898eeabd93f7cc0d46f4_lecture10_11.pdf#page=2).
The open condition $u\ne v$ causes no compactness requirement for
this application of Sard's theorem. Choose parameters outside the
image and denote the normalized homotopy by $H'$.

Thus for each $x$ there is at most one interior time at which $H'$
is at either pole. By compactness choose $0<\varepsilon<1/2$ so that
$H'(x,\varepsilon)$ is never south and $H'(x,1-\varepsilon)$ is never
north. On the closed interval $I_\varepsilon=[\varepsilon,1-\varepsilon]$
define the two open subsets of $M$
$$
 U=\{x:H'(x,I_\varepsilon)\text{ misses north}\},\qquad
 V'=\{x:H'(x,I_\varepsilon)\text{ misses south}\}.
$$
They cover $M$. On $U$ time $\varepsilon$ avoids both poles, and
on $V'$ time $1-\varepsilon$ avoids both. On the overlap every time
in $I_\varepsilon$ works. A partition of unity subordinate to these
two sets interpolates the two times to a continuous choice. Evaluate
$H'$ at that time and normalize the nonzero $F$ component. $\square$

Apply Lemma 8 with $M=X$ and $F=K\xi$ of real rank $N$, using Lemma 7
and $\dim X+2<2N$. A unit section pulls back to a map on the principal
$C_p^2$ cover $S(q)\times S(q)$. Our associated bundle convention gives
exactly $D(ux,vy)=u^{-1}v D(x,y)$. Finally $q=p^a$ has a single nonzero
base-$p$ digit equal to one, so doubling has no carries for odd $p$.
Equivalently $(1+z)^{2q}\equiv(1+z^q)^2\bmod p$, giving
$\binom{2q}{q}\equiv2\bmod p$. This proves the theorem.

## 7. Consequence for topological complexity

Let $T_p(m)$ denote reduced topological complexity of $L(m+1)$.
The difference map descends to $g:L(q)\times L(q)\to L(K)$.
Its diagonal lifts to $S(K)$ since simultaneous scalar multiplication
fixes $D$. This lift is null by dimension. The restriction of $g$
to the first axis induces inversion on $\pi_1$ by equivariance, hence
is an isomorphism there. It is a $(2q-1)$-equivalence because the
universal covers are spheres of dimensions $2q-1$ and $2K-1$ with
$K>q$. The reduced category of $L(K)$ is $2K-1$ by
[García-Calcines and Vandembroucq, Lemma 14](https://arxiv.org/pdf/1106.4943#page=19).
Their [Theorem 3(b)](https://arxiv.org/pdf/1106.4943#page=6) applies
with connectivity parameter one, since
$$
 4q-2\le (2q-1)+(2K-1)-1.
$$
It gives $T_p(q-1)\le2K-1$. By
[Farber and Grant, Theorem 12](https://arxiv.org/pdf/0706.2497#page=8)
the unreduced value at $m=q$ is $4q+2$, so $T_p(q)=4q+1$. Hence
$$
 T_p(q)-T_p(q-1)\ge 2C+2 .
$$
In particular one may take
$C=\lfloor(p-1)(a+2)/(2p-1)\rfloor$ when this is at least two,
since $2C+\lceil C/(p-1)\rceil\le a+2$ then holds. This gives a
linear lower bound in $a$ using only the finite-dimensional argument
above. No claim of optimality is intended.
