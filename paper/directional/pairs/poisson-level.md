# A moving ramified level in the Gross plane model

The level contains primes ramified in the quadratic field. It also
records the allowable **generators** of a cyclic group. A theorem for
a fixed modular surface, or a theorem for varying split level on
$Y_0(N)$, would leave both points to check.

## 1. Result and external input

Let $p$ be prime, $p\nmid 2k$, and write $k=\kappa s^2$ with $\kappa$
squarefree. Use either available content $g$ in
[the plane correspondence](layer-atoms.md#1-plane-classes-and-the-two-delays).
The second row, $g=4$, applies only for odd $k$ with $kp\equiv3\bmod4$.
Put $d=\kappa p$, $E=\mathbb Q(\sqrt{-d})$ and
$X=\mathrm{PGL}_2(\mathbb Q)\backslash\mathrm{PGL}_2(\mathbb A)$.
Use Haar **probabilities** $\mu$ on $X$ and $\nu_{p,k,g}$ on
[the translated torus](layer-atoms.md#3-checking-the-orbit-against-the-arithmetic-labels),
before imposing any square test or height restriction.

Let $K(n)$ denote the image of the principal subgroup of
$\mathrm{GL}_2(\widehat{\mathbb Z})$ modulo $n$. For a fixed basis of
the real Lie algebra, let $\mathcal D_j(\Phi)$ be the sum of sup norms
of derivatives under right translation through order $j$, including
the function itself.

**Proposition (using Venkatesh's Theorem 7.1 as stated).**
There are absolute $\delta,\beta>0$ and an integer $j$ such that,
for every smooth, compactly supported, right $K(4k)$-invariant test,
$$
 \left|\nu_{p,k,g}(\Phi)-\mu(\Phi)\right|
 \ll (\kappa p)^{-\delta}(8ks)^{4\beta}\mathcal D_j(\Phi).
 \tag{1}
$$
This gives the estimate (U) in
[the simultaneous limit argument](poisson-planes.md) with
$A=6\beta$, or $4\beta$ for squarefree $k$. Thus it covers
$k=p^{o(1)}$ and also $k\le p^\eta$ for some absolute $\eta>0$.
In the latter statement take $\eta<1/3$ and $\eta A<\delta$.
Convergence to a Poisson process also requires the many-mark limit
on the geometric side and $\omega(k)\to\infty$.

**Scope of this citation.** The source is
[Venkatesh, *Sparse equidistribution problems, period bounds and subconvexity*,
§7.1, equations (7.1)–(7.2) and Theorem 7.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=55).
It states a power saving with a level-sensitive norm and explicitly
omits the proof. The argument below verifies the reduction to that
statement. It uses no GRH and extracts no numerical exponent from it.
[ELMV, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
suffices for a fixed $k$ but supplies no such estimate for changing
tests.

## 2. The change of frame

The ground field $\mathbb Q$ is totally real of narrow class number
one. The parameter $d$ is positive and squarefree even when $k$ has
square factors. In [Venkatesh's notation](https://arxiv.org/pdf/math/0506224#page=47)
the matrix for $\sqrt{-d}$ is $-J$ where
$$
 J=\begin{pmatrix}0&-1\\d&0\end{pmatrix},\qquad
 D_\infty=\operatorname{diag}(1,\sqrt d).
$$
We use $J$ instead. This precomposes the embedding with conjugation
of $E$ and preserves the full torus probability. Write $\lambda_d$
for the resulting probability translated on the right by $D_\infty$
at the real place only.

In the plane construction the order basis is $1,\alpha$ with
$\alpha=a+b\sqrt{-d}$, where
$$
 (a,b)=(0,2s)\quad(g=1),\qquad
 (a,b)=(1/2,s/2)\quad(g=4).
$$
Its real column matrix and its change of basis into the $J$ model are
$$
 B_\infty=\begin{pmatrix}1&a\\0&b\sqrt d\end{pmatrix},
 \qquad P=\begin{pmatrix}0&-b\\1&a\end{pmatrix}.
$$
Indeed the columns of $P$ are $e_2$ and $(aI+bJ)e_2$. Hence the
multiplication embedding in the order basis is $P^{-1}\iota_J P$.
The plane packet uses $B_\infty^{-1}$ as its real right translate.
Removing $P^{-1}$ on the left of the adelic frame and using
$$
 P B_\infty^{-1}
 =\frac{1}{\sqrt d}D_\infty R,\qquad
 R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
$$
gives the exact identity
$$
 \nu_{p,k,g}(\Phi)=\lambda_d(\Psi),\qquad
 \Psi(x)=\Phi\bigl(x(P_f,R)\bigr),\qquad \mu(\Psi)=\mu(\Phi).
 \tag{2}
$$
Here $P_f$ uses the same rational matrix at all finite places.
Thus square factors and the nonmaximal order occur in a finite
translation. The real change costs only a fixed rotation.

## 3. Cost of the translation

Use $C=P$ for $g=1$ and $C=2P$ for $g=4$. Both choices are integral
with determinant $2s$. For $u\equiv I\bmod 8ks$,
$$
 C^{-1}(u-I)C=\frac{\operatorname{adj}(C)(u-I)C}{2s}
             \equiv 0\bmod 4k.
$$
The statement is entrywise over $\widehat{\mathbb Z}$, including the
primes above $2$ and those dividing both $d$ and the test level. Thus
$\Psi$ is right $K(8ks)$-invariant. Its support is compact for each
$k$. We need no uniform bound on the size of this support.
Conjugation by $R$ gives $\mathcal D_j(\Psi)\ll_j\mathcal D_j(\Phi)$.

Apply [Venkatesh, §2.10](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=25)
to the lift with trivial central character. The starred seminorm is
bounded by the pre-Sobolev expression built from the largest **local
principal** subgroups fixing the test. Their product contains the
principal subgroup modulo $Q=8ks$. The full general linear group
index is at most $Q^4$. Consequently
$$
 S^*_{\infty,j,\beta}(\Psi)
 \ll_j Q^{4\beta}\mathcal D_j(\Phi).
$$
The level is allowed to vary in Theorem 7.1. Substitution in that
theorem and (2) proves (1), since $N_{\mathbb Q}(d)=\kappa p$.

## 4. Conditioning and the population

The square condition $E_g$ of
[the projective marking](layer-atoms.md#2-a-projectively-well-defined-marking)
is clopen of level dividing $4k$. Its probability is $1/c_g$ under
both measures, with $c_1=2^{\omega(k)+1}$ and $c_4=2^{\omega(k)}$.
For $\mu$ this follows from the unit determinant square classes under
finite right translation. For $\nu_{p,k,g}$ it follows from the
[proper-class count](fixed-planes.md#2-counting-proper-classes).
The full adelic main term in (1) matters. In spectral language the
only nontrivial quadratic determinant character trivial on the
torus is the field character, by quadratic reciprocity for ideles
(the norm subgroup theorem). Its conductor is divisible by $p$.
At $p$ the test has full compact invariance, so that character cannot
contribute. In particular no component depending on the ramification
at the primes of $k$ has to be added.

Multiplication by $1_{E_g}$ costs no real derivatives. Passing to the
conditional means multiplies the error by $c_g=k^{o(1)}$. The
empirical sample is uniform on proper classes before the cusp cut.
After the cut each unoriented plane occurs with two orientations,
by [strict reduction](fixed-planes.md#3-from-labels-to-pairs)
since $4e<4p/k<p$ for $k>4$. All its completions are retained
together. There is no extra weighting by a choice of generator or
by the number of short representatives.

For clarity, the fixed-$k$ estimate on discarded classes in the plane
correspondence is unnecessary here. On each fixed compact set of
unmarked shapes the second squared minimum is $O(\sqrt{kp})$,
hence below $p/k$ once $k^3=o(p)$. Apply (1) to smooth compact
cutoffs of unmarked shape times $1_{E_g}$ and then exhaust the
modular surface. The discarded conditional probability tends to zero,
and the retained population is nonempty eventually. This argument
does not require an effective lower bound on class numbers.
The determinant identity forces $4k^3<p$ for any retained plane, so
there is no unrestricted extension past this scale.

The [process argument](poisson-planes.md) applies the same estimate
to real smoothings of bounded functions of all the marks. The
normalization there is $\pi 2^{\omega(k)-1}(h_\sigma-p/k)/(2\sqrt{kp})$.
The denominator $2\sqrt{kp}$ is the covolume of the actual plane,
also when its content is four. The estimate here does not assume
independence between the marks.

## 5. Transferring comparisons over the whole surface

Here is a uniform comparison for **all** shapes including the cusp.
It uses one feature stronger than a bound on each fixed compact
set. In (1) the implied constant is independent of the support.
The argument works with any smooth comparison having this property,
with error at most $C\mathcal E\mathcal D_j$ before conditioning.
One may take
$$
 \mathcal E=(\kappa p)^{-\delta}(8ks)^{4\beta}
 \quad\text{or an upper bound}\quad C p^{-\delta} k^A.
$$

Write $M=2^{\omega(k)-1}$ with $\omega(k)\ge2$. The labels form a
torsor under the group $\Sigma=U/\{\pm1\}$ of order $M$. To use an
arbitrary function of **named** labels choose one label uniformly
as origin, then label the rest by multiplication in $\Sigma$.
This convention is unnecessary for a statistic invariant under
simultaneous translation of the labels. Use it in both populations.
The Haar population chooses a unit-area lattice $\Lambda$ by invariant
probability on shapes and a uniform order-$N$ point as origin, with
$N=2k$ for $g=1$ and $N=k$ for $g=4$. This is the pushforward of
$\mu$ conditioned on $E_g$, by the projective marking and transitivity
on primitive columns. The arithmetic population chooses uniformly
among the retained unoriented planes of this content. Put
$$
 Z_\sigma=\pi M\,\operatorname{dist}(X_\sigma,0)^2
$$
on the unit-area torus. In the arithmetic population these are the
normalized first excesses of Section 4.

Let $F$ be any real function, bounded in absolute value by $B$,
of the weak ordering of the $M$ named values and their comparisons
to $\ell$ deterministic real thresholds. Ties can be recorded
separately. Neither the function nor the thresholds need be fixed as
$k$ varies. For $H\ge4$, $4H<\sqrt p/k^{3/2}$, $0<\varepsilon<1/10$,
the comparison is
$$
\begin{aligned}
 |\mathbb E_{\rm arith} F-\mathbb E_{\rm Haar} F|
 \ll B\big[&
 H^{-1}+ c_g\mathcal E\,\varepsilon^{-j}\\
 &+M^2(H^4\varepsilon+H^3 k^{-1/2})
   +M\ell H(\varepsilon+N^{-1})\big].
 \tag{3}
\end{aligned}
$$
The $M^2$ term drops out when the statistic uses thresholds alone.
The comparison applies when the population is nonempty. Below we
also give a sufficient asymptotic condition for this.

### Population and truncation

Write $\nu^*=c_g1_{E_g}\nu_{p,k,g}$ and $\mu^*=c_g1_{E_g}\mu$.
Let $Y$ be the reciprocal squared shortest length of the unit-area
lattice. In a standard reduced shape $z=x+iy$ with
$|x|\le1/2$ and $|z|\ge1$, the lattice is
$y^{-1/2}(\mathbb Z+z\mathbb Z)$ up to isometry, and $Y=y$.
In particular the second squared minimum of the original plane is
$2\sqrt{kp}\,(y+x^2/y)$. Our bound on $H$ ensures retention for
$Y\le H$.

Use a smooth probability kernel on the real group supported in a
ball at the identity where both operator norms of a determinant-one
lift and its inverse are at most $e^\varepsilon$. It may be chosen
invariant under conjugation by rotations with derivatives through
order $j$ of $L^1$ norm $O_j(\varepsilon^{-j})$, by scaling a radial
bump in a rotation-invariant Lie algebra norm. Write $S_\varepsilon$
for averaging by right translation against this kernel. A bounded
function supported on $Y\le 2H$ becomes a smooth function in the
real variable supported on $Y\le 3H$. Differentiating the kernel
bounds the derivative norm by its sup norm input times
$O_j(\varepsilon^{-j})$, independent of $H$. The finite invariance
is unchanged. The height and each squared distance change by factors
in $[e^{-2\varepsilon},e^{2\varepsilon}]$, by applying the operator
bounds to every representative and taking minima.

With a fixed small kernel, smooth $1_{Y\le H/2}$ to get a function
between $1_{Y\le H/4}$ and $1_{Y\le H}$. Since
$\mu^*(Y>H/4)\ll H^{-1}$ by hyperbolic area, the smooth comparison
gives $\nu^*(Y>H)\ll H^{-1}+c_g\mathcal E$. Thus the number of retained
unoriented planes is
$$
 \frac{h(\Delta_g)}{2c_g}
 \left(1+O(H^{-1}+c_g\mathcal E)\right),\qquad
 \Delta_1=-16kp,\quad \Delta_4=-kp .
 \tag{4}
$$
Here $h$ counts proper primitive classes. In particular the population
is nonempty when the relative error tends to zero. Conditioning on
retention changes the expectation of a bounded statistic by at most
$2B\,\nu^*(Y>H)$.

### Bands containing all unstable decisions

On $Y\le2H$ the torus diameter is $O(\sqrt H)$. In the **unscaled**
squared distances put a band of width $C H\varepsilon$ about each
comparison boundary, using thresholds $t/(\pi M)$ for the $Z$-test
at $t$. Let $\mathcal B$ be the union of the required bands
restricted to $Y\le2H$. Use a fixed sufficiently large absolute $C$.
We estimate its probability only under $\mu^*$, uniformly in each
shape of this height. We may work with the additional random origin
and average it out before applying the smooth estimate.

For a single threshold, choose one shortest representative of
each qualifying primitive point. These are distinct points of
$\Lambda/N$. The cells about them of area $1/N^2$ have diameter
$O(\sqrt H/N)$, by the reduced basis. Their union lies in a planar
annulus of squared-radius width $O(H(\varepsilon+1/N))$, even if the
inner disk is empty. The area is of the same order or smaller. Since
the number $J_2(N)$ of primitive points is at least $N^2/\zeta(2)$,
this gives the desired bound for a single comparison.

For two distinct labels the distances are those of
$X+T+Y'$ and $X+T-Y'$ for independent primitive points $X,Y'$ of
orders $u,v$, where $3\le u\le v$ and $uv\ge k$. Here $2T=0$.
Indeed, decompose the uniform origin into independent prime-power
components and group them by equality or opposition of the two
signs. Both groups are nonempty since labels are taken modulo
overall sign. When $N=2k$ with $k$ odd, the common order-two
component is $T$. Otherwise $T=0$, including when $k$ is even,
since the signs on the component of order $2^{1+v_2(k)}$ are then
distinct. Negating the second representative if necessary swaps
the two groups.

Use representatives in a centered reduced cell. For either point
each possible nearest lattice vector has length $O(\sqrt H)$.
There are $O(H)$ choices, by counting
$O(1+\sqrt{H/y})$ rows and $O(1+\sqrt{Hy})$ points per row.
Fix choices $\lambda_+,\lambda_-$ for the two vectors. The difference
of squared distances with these choices is affine in $Y'$, with
gradient
$$
 2(2X+2T-\lambda_+-\lambda_-).
$$
Its length is at least $2b$ where
$b=\operatorname{dist}(2X,\Lambda)>0$. For fixed $X,T$ the
qualifying $Y'$ lie in a strip of width $O(H\varepsilon/b)$.
The corresponding cells of $\Lambda/v$ broaden the strip by
$O(\sqrt H/v)$ inside a disk of radius $O(\sqrt H)$.
Dividing the resulting count by $J_2(v)$ gives probability
$O(H^{3/2}\varepsilon/b+H/v)$.

Indeed $2X$ is uniform of exact order $u'=u/\gcd(u,2)>1$, since
multiplication by two has equal fibres onto the primitive points of
this order by prime-power reduction. The spacing of $\Lambda/u'$
is at least $1/(u'\sqrt{2H})$. A disk of radius $a$ contains no
nonzero representatives below this spacing and at most $O(Hu'^2a^2)$
otherwise, by packing. Thus $\Pr(b\le a)\ll Ha^2$ and
$\mathbb E(1/b)\ll\sqrt H$. Summing over the $O(H^2)$ possible
nearest-vector pairs and using $v\ge\sqrt k$ gives
$O(H^4\varepsilon+H^3/\sqrt k)$ for the selected labels.
A union bound over at most $\binom M2$ pairs and $M\ell$ threshold
tests bounds $\mu^*(\mathcal B)$ by the last two terms of (3).

### Smooth comparison and consequences

Set $\overline F=S_\varepsilon(1_{Y\le2H}F)$. On $Y\le H$ any
change of a comparison during averaging puts the **translated**
point in $\mathcal B$. Hence everywhere
$$
 |F-\overline F|\le 2B\left(1_{Y>H}
       +S_\varepsilon 1_{\mathcal B}\right).
$$
Here the same origin is transported with the frame. One may average
both sides over the finite origins. This produces functions on the
projective marked space, independent of the choice of square root.
The smoothed functions multiplied by $1_{E_g}$ and extended by zero
are of level $K(4k)$ and rotation invariant. Compare both smooth
terms under $\nu^*,\mu^*$, paying a total of
$O(Bc_g\mathcal E\,\varepsilon^{-j})$. Right real invariance of
$\mu^*$ gives $\mu^*(S_\varepsilon1_{\mathcal B})=\mu^*(\mathcal B)$.
The two tail bounds and (4) now prove (3).

Suppose $k\to\infty$, $k\le p^\eta$, $\eta A<\delta$, $\eta<1/3$.
Take $\varepsilon=k^{-\gamma}$ and $H=k^\alpha$, with
$$
 0<\gamma<\frac{\delta/\eta-A}{j+1},\qquad
 0<\alpha<\min\left(\frac{\gamma}{4},\frac16,
                         \frac{1/\eta-3}{2}\right).
$$
If $B,1+\ell=k^{o(1)}$, then $M,c_g=k^{o(1)}$ too and (3) saves a
fixed power of $k$. In particular it is $o(M^{-C})$ for every fixed
$C$. This includes total variation on the finite comparison data
by taking indicator tests. It also applies to bounded tests weighted
by a fixed smooth nonnegative compactly supported function of shape
of positive integral, with normalization by its expectation in each
population. Its variation under the kernel adds $O(B\varepsilon)$,
and its normalizing expectation tends to the positive Haar value.

For example the [finite corrections for ordered distinct tuples](poisson-expansion.md)
of fixed size $r$ use a sum of at most $M^r$ products of interval
indicators with deterministic coefficients of modulus at most one.
Use $B=M^r$ and the $O(r)$ interval endpoints. The arithmetic
transfer costs $o(M^{-1})$, with the random-origin convention for
arbitrary label weights. A geometric expansion uniform on compact
sets of shapes can therefore be integrated against the fixed smooth
weight. To integrate that expansion over the full surface one must
also bound its **geometric** remainder in the cusp. Equation (3)
compares the full statistics, and does not by itself supply such a
bound for the separate terms of an expansion.
