# Nearly hexagonal planes at every large prime

**Lemma.** Fix $0<\eta<1/10$. For every sufficiently large prime $p$
there are $\gg_\eta h(-16p)$ different unoriented primitive integral
planes with a basis of Gram matrix

$$
 J=\begin{pmatrix}d&u\\u&e\end{pmatrix},\qquad
 de-u^2=4p,\qquad d\equiv3\pmod4,\qquad
 0<2u<d,\qquad e<d,
$$

$$
 \left|\frac d{\sqrt p}-\frac4{\sqrt3}\right|<\eta,\qquad
 \left|\frac e{\sqrt p}-\frac4{\sqrt3}\right|<\eta,\qquad
 \left|\frac ud-\frac12\right|<\eta .
$$

Here primitive means $\gcd(d,2u,e)=1$. The minimum is $e$ and the
first basis vector is primitive. The planes occur as saturated planes
in distinct Gross lattice types $Y$, with $d_Y=e$. There are
$p^{1/2+o(1)}$ different values of $d$. The neighborhood is fixed
before $p$ tends to infinity.

## 1. The component of the CM packet

Put $K=\mathbb Q(\sqrt{-p})$ and
$\mathcal O=\mathbb Z[2\sqrt{-p}]$, of discriminant $-16p$.
Use the [form and ideal correspondence, Cox, Theorem 7.7](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=149).
A proper ideal class gives the oriented plane with norm
$N(x)/N(I)$ on $I$. Passing to inverse classes if the opposite
orientation convention is used gives the same packet. Take $I$
integral of odd norm. Such a representative exists by primitivity
of the form and a change of basis putting an odd value first.
Every odd value of this plane is congruent to $N(I)$ modulo four,
since $N(a+2b\sqrt{-p})=a^2+4pb^2$. Thus the sign
$\chi_{-4}(N(I))$ is intrinsic. It is multiplicative and both signs
occur. Indeed choose a prime $\ell\equiv3\bmod 4$ with
$(-p/\ell)=1$ by reciprocity, CRT and Dirichlet's theorem. If
$u^2\equiv-4p\bmod\ell$, the form
$[\ell,2u,(u^2+4p)/\ell]$ is primitive and gives the negative sign.
This selects exactly $h(-16p)/2$ proper classes.

We explain why the shapes in this half are equidistributed with
normalized hyperbolic measure on the modular surface. The order
has conductor two or four. We use
[Einsiedler, Lindenstrauss, Michel and Venkatesh, §§4.1–4.2 and Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
for the split quaternion algebra over $\mathbb Q$. Their theorem
on homogeneous toral sets allows this order and does not impose
splitting at any fixed prime.

Embed $K$ by multiplication on columns in the basis
$(1,2\sqrt{-p})$. In $G=\mathrm{PGL}_2$ use the anisotropic torus
$T=(\operatorname{Res}_{K/\mathbb Q}\mathbb G_m)/\mathbb G_m$ and the packet
$T(\mathbb Q)\backslash T(\mathbb A)g$ in
$G(\mathbb Q)\backslash G(\mathbb A)$, with $g_f=1$ and
$g_\infty=\operatorname{diag}(1,2\sqrt p)^{-1}$.
The Lie algebra generator for $2\sqrt{-p}$ is the matrix with rows
$(0,-4p)$ and $(1,0)$. Its Killing square is a fixed nonzero
constant times $p$. Thus the tensor in their (12) has $p$-adic norm
$p$ for large $p$, norm one at odd primes other than $p$ with
the standard lattice norms, and bounded nonzero size at two.
At infinity conjugation by $g_\infty^{-1}$ makes the generator a
scalar multiple of the fixed rotation by $\pi/2$. The product
discriminant therefore tends to infinity.

For clarity, a finite idele $t_f$ of $K$ gives the ideal
$I=K\cap t_f\widehat{\mathcal O}$. The stabilizer of the finite
standard lattice up to local scalars in the torus is the image of
$\widehat{\mathcal O}^{\times}$. Ideles of $\mathbb Q$ give principal
fractional ideals in $\mathcal O$, so dividing by this
stabilizer and the archimedean torus gives exactly the proper ideal
classes, with equal mass. If $\gamma$ has columns an oriented basis
of $I$, then $\gamma^{-1}t_f\in\mathrm{GL}_2(\widehat{\mathbb Z})$.
The inverse of the resulting real frame, up to a rotation, is
$g_\infty^{-1}\gamma$, giving precisely the indicated norm shape.

On the adelic quotient restrict to the clopen set
$\chi_{-4}(\det)= -1$ using the quadratic idele class character.
This is well defined on the projective group because it kills
squares. For $I$ prime to two take $t_2=1$. Then at the odd primes
the valuation of $\det t_f$ is the valuation of $N(I)$, and the
infinite determinant is positive. The sign is unchanged under local
order units because their norms at two are $1\bmod4$. In particular
the restricted measure has mass $1/2$ **before** projection to level
one.

By Theorem 4.6 every vague limit of the packet probabilities has
mass one and is invariant under the real $\mathrm{PSL}_2$. This
gives tightness, and restricting to the indicated clopen set and
doubling preserves convergence along each convergent subsequence
as well as real invariance. Quotienting by the compact open subgroup
$\mathrm{PGL}_2(\widehat{\mathbb Z})$ at the finite places gives the frame space
$\mathrm{PSL}_2(\mathbb Z)\backslash\mathrm{PSL}_2(\mathbb R)$.
Indeed a finite adelic lattice has a rational basis of either
orientation, which clears its finite component and leaves exactly
the integral orientation-preserving changes of basis. This is the
level-one strong approximation step. The only invariant probability
there is normalized Haar measure. Forgetting
rotation proves the claim. This argument uses no uniform estimate
for varying test functions.

## 2. Marking a longer odd vector

Choose a small open patch inside the standard fundamental domain
near the hexagonal corner, with positive area and boundary of
measure zero. After a sign choice its reduced bases $x,y$ have
$Q(x)=a$, $Q(y)=c$, $\langle x,y\rangle=b$ with
$0<2b<a<c$ and $b/a,c/a$ as close to $1/2,1$ as desired.
Since $ac-b^2=4p$ this gives $a/\sqrt p$ close to $4/\sqrt3$.
Use $x$ as the second basis vector. For the first take $y$ if
$c$ is odd and $x-y$ otherwise. In the latter case $a$ is odd by
primitivity, $d=a+c-2b$ and $u=a-b$, so $d-2u=c-a>0$.
In either case $d>e=a$, $d$ is odd and $d\equiv3\bmod4$ by
Section 1. All three approximations follow by continuity. Forgetting
orientation loses at most a factor of two.

The [completion equations (4) and (5)](fixed-planes.md) at $k=1$
hold with $q=(u,1)^t$ since $d\equiv-1\bmod4$ and
$de-u^2=4p$. Hence the plane is saturated in an actual Gross
lattice. Vectors off it have norm at least $p$, so the vectors of
norm less than $p$ generate exactly the plane for large $p$.
This proves both the minimum assertion and the distinctness of
the types.

For fixed $d$, the congruence $u^2\equiv-4p\bmod d$ permits
at most $2^{\omega(d)}$ choices of $0<2u<d$, since $d$ is odd
and $d<p$. Each $u$ determines $e$. The
[class number and order estimates](typical-pairs.md) give
$h(-16p)\asymp h(\mathrm{disc}(K))=p^{1/2+o(1)}$.
Since $2^{\omega(d)}=p^{o(1)}$, the asserted count of distinct
leading values follows.

## 3. A check using only fundamental discriminants

For producing the witness one may also allow $d\equiv0\bmod4$ when
$p\equiv3\bmod4$. This weaker variant follows from
[Harcos and Michel, Theorem 2, (1.4)](https://users.renyi.hu/~gharcos/rankinselberg.pdf#page=3)
on the full modular surface. We use only the full ideal class
group and a coset of index two, both of index $o(|D|^{1/23042})$
at fundamental discriminant $D$.

For $p\equiv3\bmod4$ take $D=-p$ and multiply the norm
polynomials by four. The resulting planes have content four,
$u$ even and both diagonal entries divisible by four. The
completion uses $q=0$. Put the longer reduced vector first and
center as above. For fixed $d=4c$ the reduced middle coefficient
of the primitive form satisfies $b^2\equiv-p\bmod 4c$ and
$|b|<c$. The number of roots is at most $4\cdot2^{\omega(c)}$,
including the factor at two.

For $p\equiv1\bmod4$ take $D=-4p$. For each primitive form,
any two odd values have product congruent to one modulo four by
the binary determinant identity $Q(v)Q(w)=\langle v,w\rangle^2
+p\det(v,w)^2$. The common sign is a character by ideal norm
multiplicativity, surjective by the same prime construction with
$u^2\equiv-p\bmod\ell$. Start with the $h(D)/2$ negative classes
and take all three index-two sublattices. For a fixed patch of
hyperbolic mass $v$ as in Section 2, these give
$(3v/2+o(1))h(D)$ visits counting multiplicity. Indeed summing a
continuous compactly supported test over the three neighbors gives
a continuous test of three times the integral. On oriented
unimodular frames the correspondence uses the three cosets of
the stabilizer of a line modulo two, then rescales the chosen
sublattice to covolume one. It commutes with the real group action,
so its averaged measure is Haar. Approximation gives the assertion
for the patch.

Discard the all-even sublattices. Their Gram matrices divided by
two are integral of determinant $p$, so give primitive forms of
discriminant $-4p$ with the same shape. Indeed the index-two
basis with columns $x,2y$ has even pairing, and an integral Gram
matrix of determinant $p\equiv1\bmod4$ cannot have both diagonals
even. Given such a divided matrix $B$, recovering the original
overlattice of $2B$ requires adjoining a vector $w/2$ with
$w\ne0\bmod2$ and $B(w)$ even. There is exactly one such line
modulo two. Thus the discarded visits are bounded by
$(v+o(1))h(D)$ from the full packet. In the remaining visits
there is an odd value, necessarily three modulo four. They are
primitive since an odd common factor would have square dividing
$4p$. A given oriented plane arises at most three times, by the
three possible index-two overlattices and the fact that the
original forms of discriminant $-4p$ have only the proper
automorphisms $\pm I$. Section 2 now applies to these survivors.
