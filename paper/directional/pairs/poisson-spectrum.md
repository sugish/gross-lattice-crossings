# Audit of a spectral estimate for ramified moving levels

**Status.** This is a separate derivation for independent checking.
The [shorter argument](poisson-level.md) uses Venkatesh's Theorem 7.1
as stated and has no numerical exponent. The powers below are
intermediate audit targets. In particular the numerical ranges in
Section 7 are not being used as inputs to that argument.

The main checks here are the probability normalization of the torus,
the principal level at ramified primes, and the continuous spectrum.
We use no mixing or independence assertion for two torus packets.
This is one period of a function that can see *all* the admissible
generators at once.

## 1. Estimate to audit

Use $k=\kappa s^2$, $p\nmid 2k$ prime, $d=\kappa p$ squarefree,
$E=\mathbb Q(\sqrt{-d})$, $D=|\operatorname{disc} E|$ and the
primitive character $\chi=\chi_{-D}$. Thus $p\mid D$ and
$d\le D\le 4d$. Use the measures, matrix $P$, and real derivative norm
of [the change of frame](poisson-level.md#2-the-change-of-frame).
Put $q=4k$. Take $\Phi$ smooth and compactly supported on $X$,
right invariant by $\mathrm{SO}_2(\mathbb R)$ and by an open compact
group $U_f$ between $K(q)$ and $K= \mathrm{PGL}_2(\widehat{\mathbb Z})$.
Here $U_f$ is a product of local subgroups. Set $V=[K:U_f]$.

The proposed estimate, for every $\epsilon>0$ and a sufficiently
large absolute $j$, is
$$
\begin{aligned}
 |\nu_{p,k,g}(\Phi)-\mu(\Phi)|
 &\ll_\epsilon (qD)^\epsilon\mathcal D_j(\Phi)
 \bigg[
 V^{1/2}\left(
 q^{37/32} D^{-25/512}
 + q^{189/128} D^{-1/12}
 \right)
 + q^{3/2}D^{-25/512}\bigg].
 \tag{S}
\end{aligned}
$$
The last summand allows for all Eisenstein series at principal level.
Constants may be ineffective because of lower bounds for $L$-values.

Write the period using the embedding with
$J=\left(\begin{smallmatrix}0&-1\\d&0\end{smallmatrix}\right)$,
that is, $\sqrt{-d}\mapsto J$. The torus is translated by
$$
 h=(P_f,\operatorname{diag}(1,\sqrt d)R),\qquad
 R=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right).
$$
Expand $\Phi$ at its **original** level, then evaluate each vector
at the translated torus. This keeps the conductor and the dimension
bounds at $q$. In a local matrix coefficient we instead translate
the vector by $h_v$. Such a finite vector has principal invariance
at $8ks$, as shown in [Section 3 of the change of frame](poisson-level.md#3-cost-of-the-translation).
Its norm is unchanged.

## 2. Spectral conventions and characters

We use [Wu, *A Note on Spectral Analysis for GL₂*, Theorem 1.3 and
Lemma 3.24](https://arxiv.org/pdf/1609.08742#page=3), with trivial
central character. Smooth compact support allows the ordinary
pairing with Eisenstein series. Normal convergence on compact sets
permits integration over the compact torus for each fixed set of
parameters. No uniform pointwise bound for the unsmoothed spectral
expansion is being assumed.
Wu sums over compact isotypic components. We change to pure tensor
bases only inside each finite-dimensional space of principal
invariants of real weight zero, at fixed representation and spectral
parameter. Projection to $U_f$-invariants is a product of orthogonal
projections at the finite places. Thus it also admits such bases.

The discrete terms consist of the characters $\psi\circ\det$ with
$\psi^2=1$ and the cuspidal spectrum. The continuous terms use flat
sections of normalized induction from
$(\xi|\cdot|^{it},\xi^{-1}|\cdot|^{-it})$, where $\xi$ is unitary
and trivial on the positive real factor. Over $\mathbb Q$ these
$\xi$ are Dirichlet characters viewed as idele class characters.
Use $t\ge0$ and $dt/(2\pi)$, with orthonormal bases in the compact
picture. The Haar measure of the maximal compact in that picture is
one. The Tamagawa mass of $X$ in the period formulas is two. Changing
that fixed mass to one in Plancherel changes only absolute constants.

For a nontrivial determinant character to survive the period it
must be trivial on all idele norms from $E$. Thus the only candidate
is $\chi\circ\det$. Indeed, for any quadratic $\psi\ne1,\chi$ a
prime splitting in $E$ with $\psi(r)=-1$ exists by Dirichlet's
theorem applied to the simultaneous character classes. At that
place the local norm is surjective. But $\chi$ is ramified at $p$
and $p\nmid q$, so $\chi\circ\det$ has no vector at the test level.
This leaves precisely the constant term $\mu(\Phi)$.

In the cuspidal spectrum use decomposable orthonormal vectors in the
$U_f$-fixed subspace of each representation $\pi$ and the rotation
fixed line at infinity. Write $1/4+t^2$ for the Laplace eigenvalue,
allowing exceptional parameters, and $T=2+|t|$. The same letter $T$
is used for the continuous parameter. By
[Miyauchi–Yamauchi, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2107.08130#page=2),
the finite conductor $N_\pi$ divides $q^2$. At $r^n\Vert q$ the
conductor exponent of an essentially square-integrable representation
is at most $2n$. For a principal series each inducing character has
exponent at most $n$. In particular $\operatorname{rad}(N_\pi)\le q$,
and the conductors of the continuous $\xi$ divide $q$.

## 3. Torus periods and the discriminant factor

Put $[T_E]=\mathbb A_E^\times/(E^\times\mathbb A^\times)$.
For a unit cuspidal vector or a unit compact-picture section, denote
the probability integral of the corresponding form at $th$,
$t\in[T_E]$, by $W$. All $L$-functions in the estimates below are
finite parts. The bounds needed before subconvexity are
$$
\begin{aligned}
 |W_{\rm cusp}|^2
 &\ll_\epsilon (qDT)^\epsilon D^{-1/2}
 |L(1/2,\pi)L(1/2,\pi\otimes\chi)|,\\
 |W_{\rm Eis}|^2
 &\ll_\epsilon (qDT)^\epsilon D^{-1/2}
 |L(1/2+it,\xi)L(1/2+it,\xi\chi)|^2.
 \tag{P}
\end{aligned}
$$

We detail the use of [Wu, *Subconvex bounds for compact toric
integrals*, Theorem 2.2 and (2.3)](https://arxiv.org/pdf/1604.01902#page=7)
for the cusp forms, and [Proposition 2.23](https://arxiv.org/pdf/1604.01902#page=23)
for Eisenstein series. In both formulas take the torus character
$\Omega=1$. If a required local toric functional does not exist
for the split quaternion algebra the cuspidal period is zero, by
fixing the other components of a pure tensor. Otherwise the
Waldspurger formula applies to that algebra. For the continuous
formula use the induced representation above, with the two inducing
characters inverse to one another. At any fixed $t$ we can extend
the translated compact-picture vector to a decomposable flat
section through that vector. For comparison see
[Blomer–Brumley–Khayutin, Lemmas 10.3 and 10.5 including footnote 5](https://arxiv.org/pdf/2212.06280#page=46).
As their footnote points out, the second inducing character in
Wu's Section 2.9 must use $\xi^{-1}$ to give trivial central
character. Section 8 below also derives the needed continuous
bound by unfolding directly.
Their global mixing hypotheses are not used here. Their statements
are for a different level subgroup, so we use the period formulas
on the individual vectors.

**Torus mass.** The local measure is the quotient of multiplicative
Tate measures for the standard rational additive character and its
composition with trace. At a finite prime $r$ the image of the units
of the maximal order has mass $D_r^{-1/2}$, where $D_r=r^{v_r(D)}$.
Indeed the self-dual additive volume of the local integers is the
inverse square root of the norm of the local different, and the
local zeta factors cancel the proportions of units. Rational units
have mass one. The total mass $m_E$ on $[T_E]$ is comparable to
$L(1,\chi)$, by [Wu, (2.2)](https://arxiv.org/pdf/1604.01902#page=6).
One can see the dependence on $D$ directly. The maximal-order unit
quotient and real compact subgroup give $h(E)$ ideal classes with
stabilizer of size $|\mathcal O_E^\times|/2$, and the real local
volume is absolute. Thus
$m_E\asymp h(E)D^{-1/2}/|\mathcal O_E^\times|\asymp L(1,\chi)$
by the class number formula. Both squared periods must be divided
by $m_E^2$.

**Factors.** Before this division the cuspidal formula (2.3) gives,
up to absolute constants,
$$
 \frac{L(1/2,\pi)L(1/2,\pi\otimes\chi)}
      {L(1,\pi,\mathrm{Ad})}
 \ \alpha_\infty\prod_r\widetilde\alpha_r .
$$
We used quadratic base change. The Eisenstein numerator is the
absolute square of the corresponding product in (P) by
$L(z,\xi\circ N_{E/\mathbb Q})=L(z,\xi)L(z,\xi\chi)$.
Its denominator is $|L(1+2it,\xi^2)|^2$. The local integrals
$\alpha_v$ are integrals of unit matrix coefficients of the
translated vectors over $E_v^\times/\mathbb Q_v^\times$. At infinity
the torus is compact, and the remaining archimedean factors in
(2.3) and Proposition 2.23 are fixed. We need no exponential decay
in $t$.

In both formulas the finite adjustment at $r$ is
$$
 \widetilde\alpha_r=
 \alpha_r
 \frac{L_r(1,\chi)L_r(1,\pi,\mathrm{Ad})}
      {\zeta_r(2)L_r(1/2,\pi_E)}.
 \tag{L}
$$
For Eisenstein series use the local principal series at the given
parameter in (L). Its adjoint factor is
$\zeta_r(1)L_r(1+2it,\xi^2)L_r(1-2it,\xi^{-2})$.
This is the normalization in Proposition 2.23.

The inverses of the global denominators and $m_E$ cost at most
$(qDT)^\epsilon$ after adjusting $\epsilon$. For the cuspidal
adjoint value use [Hoffstein–Lockhart, Theorem 0.2](https://www.math.columbia.edu/~goldfeld/CoeffMaassForms.pdf#page=5)
on the underlying primitive Maaß form, allowing an ineffective
constant. For $m_E$ use Siegel's theorem. For the primitive Dirichlet
character inducing $\xi^2$ use the classical bound
$|L(1+2it,\xi^2)|^{-1}\ll_\epsilon(qT)^\epsilon$.
For clarity, the zero-free region and the logarithmic derivative
formula give this last estimate by integration from
$\sigma=1+1/\log(3qT)$ to $1$. At the starting point the reciprocal
is $O(\log(3qT))$ by the Euler product. On the segment the
nonexceptional zeros contribute $O(\log(3qT))$ to the real part
of the logarithmic derivative. Each positive zero term is bounded
by a constant times its value at the starting point, by the
zero-free region for ordinates within one and by direct comparison
for the others. An exceptional real zero $\beta$ costs at most
$1+1/((1-\beta)\log(3qT))$ multiplicatively, absorbed by the
ineffective Siegel bound. For the trivial character the pole near
$t=0$ causes no growth of the reciprocal.

## 4. The local estimate, including common ramification

We now show
$$
 \left|\prod_r\widetilde\alpha_r\right|
 \ll_\epsilon(qD)^\epsilon D^{-1/2}.
 \tag{F}
$$
At $r\nmid qD$ the translated vector is spherical and the embedding
uses a maximal local order. The unramified factor is one. For a
direct check at an inert prime the entire torus is in the maximal
compact with mass one and the Euler quotient in (L) is one. At a
split prime diagonalize the torus over $\mathbb Z_r$. With normalized
Satake parameters $a,a^{-1}$, put $b=\sqrt r(a+a^{-1})$. The
spherical coefficient $f_n$ at distance $n$ satisfies
$f_0=1$, $f_1=b/(r+1)$ and $r f_{n+1}+f_{n-1}=b f_n$ for $n\ge1$
by the Hecke neighbor relation. Hence
$$
 \alpha_r=1+2\sum_{n\ge1} f_n
   =\frac{(r-1)(r+1+b)}{(r+1)(r+1-b)},
$$
the reciprocal of the quotient in (L). The series converges since
the Satake absolute values are strictly below $\sqrt r$.

For the finitely many primes dividing $qD$ the Euler quotient in
(L) is bounded by an absolute constant per prime. Indeed
[Blomer–Brumley, Theorem 1](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p18-p.pdf#page=3)
allows $\theta=7/64$ at every place. The inverse local factors at
$1/2$ are bounded using $\theta<1/2$, the adjoint factors at one
using $2\theta<1$. The continuous local principal series is tempered.
There are three cases.

* At $r\mid D$ the local torus is compact with two valuation
  classes over the image of its maximal-order units. Thus
  $|\alpha_r|\le 2D_r^{-1/2}$ by unitarity. This applies even
  at a prime dividing both the representation conductor and $D$.
* At an unramified inert prime the same argument gives
  $|\alpha_r|\le1$.
* At a split prime the diagonalizing matrix can be taken integral
  with unit determinant for odd $r$. The two eigenvalues of $J$
  differ by a unit there. At a split $2$ one can use columns
  $(1,\pm\sqrt{-d})^t$, with determinant of valuation one. Thus
  after diagonalizing, the vector is invariant by a principal
  group of exponent $n_r\le v_r(8ks)+1$ (the extra one is needed
  only at two). Its compact span has dimension at most $r^{4n_r}$.
  By [Venkatesh, (9.1)](https://arxiv.org/pdf/math/0506224#page=56)
  and unitarity, on the valuation-$a$ annulus the matrix coefficient
  is bounded by
  $$
    \min\{1,C r^{4n_r-c|a|}\}
  $$
  for absolute $C,c>0$. We may take a complementary-series
  threshold strictly between $7/64$ and $1/2$. The two signs of $a$
  are related by inversion. Each annulus has measure one. Summing
  the trivial bound up to a constant times $1+n_r$ and a geometric
  tail thereafter gives $|\alpha_r|\ll 1+n_r$.

The product of the absolute constants per bad prime and the factors
$1+n_r$ costs at most $(qD)^\epsilon$ by the divisor bound. The
ramified volumes give $D^{-1/2}$ **once** in the squared period.
This proves (F) and completes (P).

## 5. Individual spectral bounds

We keep separate the two terms in
[Wu, *Explicit Burgess-like subconvex bounds*, Theorem 2.1](https://arxiv.org/pdf/1712.04365#page=5).
In his notation take the ground field $\mathbb Q$, the twist
$\chi$ of conductor $D$, and $\theta=7/64$. Use his original
archimedean test choice (A). The central character is trivial.
The conductor, its radical, the common ramified radical, and the
part of the representation conductor supported on primes of $D$
are bounded respectively by $q^2,q,q,q^2$. There is no coprimality
assumption. With $T^B$ for a fixed archimedean power, Theorem 2.1
therefore gives
$$
\begin{aligned}
 |L(1/2,\pi\otimes\chi)|
 &\ll_\epsilon (qD)^\epsilon T^B D^{1/2}
 \left[
 q^{\,2(3/4)+1/16+2(1/8)}D^{-(1-2\theta)/8}
 + q^{\,2(7/6)+1/12+\theta/3}D^{-1/6}\right]\\
 &=(qD)^\epsilon T^B D^{1/2}
 \left[q^{29/16}D^{-25/256}+q^{157/64}D^{-1/6}\right]
\end{aligned}
$$
where the final line denotes the same upper-bound expression.
Convexity gives $|L(1/2,\pi)|\ll_\epsilon q^{1/2+\epsilon}T^B$.
Combining with (P) and enlarging $B$ gives
$$
 |W_{\rm cusp}|\ll_\epsilon(qD)^\epsilon T^B
 \left[q^{37/32}D^{-25/512}+q^{189/128}D^{-1/12}\right].
 \tag{C}
$$

For the continuous spectrum use convexity for $L(1/2+it,\xi)$ and
[Wu, *Burgess-like subconvexity for GL₁*, Theorem 1.1](https://arxiv.org/pdf/1604.08551#page=3)
for $L(1/2+it,\xi\chi)$. The analytic conductors are at most a
constant times $qT,qDT$, respectively. Since
$(1-2\theta)/16=25/512$, (P) yields
$$
 |W_{\rm Eis}|\ll_\epsilon(qD)^\epsilon T^B q^{1/2}D^{-25/512}.
 \tag{E}
$$
This argument only uses upper bounds on the conductors of products.

## 6. Summing the spectrum

Here is a coarse counting argument that keeps the volume dependence
linear. The quotient of $X$ by $U_f$ and real rotations is a
union of congruence surfaces of total hyperbolic area $O(V)$.
Indeed, choosing an oriented rational basis for the finite lattice
reduces the finite part to $K$. The ambiguity is
$\mathrm{PSL}_2(\mathbb Z)$ acting on the finite set $K/U_f$.
Each orbit gives the surface of its stabilizer, with index equal
to the orbit size. All the stabilizers contain the image of
$\Gamma(q)$. In particular all cusp widths divide $q$.
Cuspidality on $X$ implies zero constant Fourier mode at each of
these cusps. In a cusp frame the integral over
$\mathbb Q\backslash\mathbb A$ is the average over a real period
$q$, by using a finite unipotent subgroup of step $q$ and the
Chinese remainder theorem.

For $Y\ge 2$ the total dimension of cusp modes with Laplace
eigenvalue at most $Y^2$ is
$$
 \ll V Y^4\log(2qY).
 \tag{W}
$$
Use the usual hyperbolic area on each component for this dimension
argument. In each cusp the mass of any such normalized eigenfunction
above height $qY$ is bounded by $(2\pi Y)^{-2}$ times its Dirichlet
energy there, by the one-dimensional Poincaré inequality along a
period. The sum over cusps is at most $1/(4\pi^2)$. Below that
height use a union of copies of the standard modular fundamental
region. At $z=x+iy$ in one copy the multiplicity of a unit hyperbolic
ball under the covering map to the component is $O(1+y)$ uniformly.
It suffices to count modular translates within distance two. For
large $y$ only translations can occur, and on the remaining compact
region proper discontinuity suffices.

On a unit ball in the upper half-plane local elliptic regularity
and $H^2$ point evaluation give
$|u(z)|^2\ll\|u\|_{L^2(B)}^2+\|\Delta u\|_{L^2(B)}^2$.
Apply this to an arbitrary unit linear combination of the modes on
that component. The right side is $O((1+y)Y^4)$ by the multiplicity
bound. Taking the supremum over the combinations bounds the sum
of the squared values of an orthonormal basis by the same expression.
Integration with $dx\,dy/y^2$ up to $qY$ gives the logarithm and,
using the mass bound, (W). This also counts small exceptional
eigenvalues and all old vectors.

There are at most $q$ choices for $\xi$. In the compact induction
model at $r^n\Vert q$ the dimension of principal invariants is
at most $|\mathbb P^1(\mathbb Z/r^n)|=r^n(1+1/r)$, by restriction
to the finite flag space. Hence the total continuous multiplicity
at each $t$ is $O_\epsilon(q^{2+\epsilon})$.

Finally apply Plancherel and Cauchy–Schwarz, inserting the weights
$(1+\lambda)^a$ on the spectral coefficients of $\Phi$ and
$(1+\lambda)^{-a}$ on the periods, with $\lambda$ the Laplace
eigenvalue. The first norm is bounded by
$\|(1+\Delta)^a\Phi\|_2\ll_a\mathcal D_{2a}(\Phi)$.
For the second norm use (C), (E), (W) and the continuous
multiplicity bound. On dyadic blocks $T\asymp Y$ the squares have
an archimedean cost at most $Y^{2B+4-4a}\log(2qY)$, so a fixed
large $a$ suffices. Taking square roots costs $V^{1/2}$ for (C)
and $O_\epsilon(q^{1+\epsilon})$ for (E). This gives (S).

## 7. Numerical implications to check separately

* **All tests.** For $U_f=K(q)$ one has
  $V=q^3\prod_{r\mid q}(1-r^{-2})$. The powers of $q$ in the two
  cuspidal terms of (S) become $85/32$ and $381/128$. Thus the
  estimate would suffice for $k\le p^{1/60}$ with room for
  $2^{\omega(k)+1}=k^{o(1)}$ and fixed real smoothing. It also
  implies (U) with $A=8/3$ and $\delta=3/64$. Indeed for
  $k\ge p^{9/512}$ the latter bound is trivial. Below that
  threshold use $D\ge p$, $85/32<8/3$ and
  $(381/128-8/3)(9/512)<1/12-3/64$.
* **Tests of the full marking.** There is an extra stabilizer for
  the actual population. For $g=1$ the lower triangular
  unipotents modulo $q$ fix $v_1=e_2$. For $g=4$ conjugate them
  by a matrix that sends $e_2$ to $v_4=(-1/2,1)^t$ modulo $k$,
  taking the identity modulo four. This exists by the Chinese
  remainder theorem since $k$ is odd in this row. The entire
  subgroup preserves the determinant square condition and the
  orbit in [equation (4) of the marking](layer-atoms.md#2-a-projectively-well-defined-marking).
  Its inverse image in $K$ is a product of local subgroups and
  has index $V\le q^2$, since the subgroup has order $q$ modulo
  scalars. Shape cutoffs and real convolution preserve this
  invariance. The corresponding powers would be $69/32$ and
  $317/128$. At $k\le p^{1/45}$ the first exponent has margin
  $25/512-(69/32)/45=7/7680>0$, and the second has margin
  $1/12-(317/128)/45>0$. These margins concern the smooth
  comparison only. All constants depending on the fixed
  smoothing must be kept fixed while taking the arithmetic limit.

The natural condition $4k^3<p$ on nonempty layers is much weaker.
No claim about sharpness of any spectral exponent, uniformity near
that geometric boundary or an effective starting prime follows here.

## 8. Direct check of the continuous period

This calculation gives the second line of (P) by unfolding. It
also checks where the discriminant enters when the compact-picture
norm is one. Compare [Wu, §2.9](https://arxiv.org/pdf/1604.01902#page=22).

Conjugate $J$ by the rational rotation $R$ of the change of frame.
The new embedding and right translation are
$$
 t(x,y)=\begin{pmatrix}x&-dy\\ y&x\end{pmatrix},
 \qquad h'=(RP_f,\operatorname{diag}(\sqrt d,1)),
$$
up to a central scalar. Indeed $R\operatorname{diag}(1,\sqrt d)R$
is the negative of the stated matrix. Use an induced section $f_z$
with upper triangular transformation factor
$\xi(a/b)|a/b|^z$ on diagonal entries $a,b$. Thus $z=1/2+it$
is the unitary line. The bottom rows $(y,x)$ identify the rational
points of this projective torus with
$B(\mathbb Q)\backslash\mathrm{PGL}_2(\mathbb Q)$, where $B$ is the
upper triangular group. The nonsplit rational algebra ensures the
determinant never vanishes for $(y,x)\ne(0,0)$ over $\mathbb Q$.
For $\Re z>1$ unfold the Eisenstein sum against torus measure.
With local quotient Tate measures this gives
$$
 m_E W(z)
 =\prod_v I_v(z),\qquad
 I_v(z)=\int_{\mathbb Q_v^\times\backslash E_v^\times}
        f_{z,v}(t(x,y)h'_v)\,dt_v .
$$
Here the section is decomposable with unit compact-picture vectors,
spherical and normalized at almost all places.

At $r\nmid qD$ take the spherical section with value one at identity.
For an inert prime $I_r=1$. For a split prime write
$u=(x+\rho y)/(x-\rho y)$ with $\rho^2=-d$, and normalize
$x-\rho y=1$. Then $\det t=u$ and
$\max(|x|_r,|y|_r)=\max(1,|u|_r)$ at these odd primes.
The valuation-$n$ annulus contributes
$(\xi(r)r^{-z})^{|n|}$, where $\xi(r)$ denotes the local value on a
uniformizer. The geometric series on both sides of zero, together
with the inert calculation, gives
$$
 \prod_{r\nmid qD} I_r(z)=
 \frac{L^{(qD)}(z,\xi)L^{(qD)}(z,\xi\chi)}
      {L^{(qD)}(2z,\xi^2)} .
$$
The superscript removes factors at primes dividing $qD$.
At split bad places the integrals converge locally uniformly for
$\Re z>0$ by the same annular decay with constants allowed to depend
on the fixed local data. All other bad integrals are compact.
Thus this product identity continues to the unitary line by the
usual continuation of Eisenstein series, with exceptional spectral
parameters of measure zero immaterial. Putting back the missing
Euler factors there costs $O_\epsilon((qD)^\epsilon)$.

At a finite bad prime let $w_r$ be the translated unitary section
at the given spectral parameter. The norm of its restriction to
the compact group is one by unitarity. A useful local identity is
$$
 \int_{\mathbb Q_r^\times\backslash E_r^\times}
       |w_r(t(x,y))|^2\,dt_r
 \ll D_r^{-1/2}.
$$
To see this, use representatives with
$\max(|x|_r,|y|_r)=1$, up to the rational units of volume one.
Here and below omit the zero-determinant lines, of measure zero.
In these coordinates the measure before dividing by units is
$$
 c_r \zeta_{E_r}(1)D_r^{-1/2}
       \frac{dx\,dy}{|x^2+dy^2|_r},
$$
where $\mathbb Z_r^2$ has coordinate volume one and
$c_r=[\mathcal O_{E_r}:\mathbb Z_r[\sqrt{-d}]]^{-1}$.
The index is at most two since $d$ is squarefree. The lower row is
primitive. Complete it to a compact matrix $u_0$. Unitary induction
gives
$|w_r(t(x,y))|^2=|x^2+dy^2|_r |w_r(u_0)|^2$.
The last squared value is independent of the choice of upper row.
The normalized primitive-row measure is the pushforward of compact
Haar measure, giving the assertion after cancellation.

For nonsplit primes Cauchy–Schwarz and the torus volumes in Section 4
now give $|I_r|\ll D_r^{-1/2}$. At a split prime use the same
parameter $u$ as before. Even at two the bottom-row norm is at least
$\max(1,|u|_r)$ by the two equations $x-\rho y=1$, $x+\rho y=u$.
If $n=v_r(8ks)$, the sup norm on the compact group is at most
$r^{2n}$ by principal invariance and the unit norm. Thus the
integrals over $|v_r(u)|>8n+4$ sum absolutely to $O(1)$, by the
factor $r^{-|v_r(u)|/2}$. The remaining annuli have total measure
$O(1+n)$ and the local squared norm just computed bounds their
integral by $O(\sqrt{1+n})$.

At infinity the bottom row of $t(x,y)h'_\infty$ has squared length
$x^2+dy^2$ and the determinant is $\sqrt d$ times this quantity.
Real rotation invariance makes the absolute value of the section
$d^{1/4}$. The real local torus has fixed volume. Accordingly the
finite bad integrals and the real integral together cost
$$
 \ll_\epsilon (qD)^\epsilon D^{-1/2}d^{1/4}
 \ll_\epsilon (qD)^\epsilon D^{-1/4}.
$$
Dividing by $m_E$ and using the same lower bounds as in Section 3
recovers (P) for the continuous spectrum.

## 9. A second audit using the prime part of the quadratic twist

This is an alternative to Section 5 over $\mathbb Q$. Its numerical
consequences are recorded separately for checking. It reuses (P),
the dimension estimates and Plancherel, so it is not an independent
test of those steps.

### Why a coprime estimate can be used here

The finite level $q=4k$ and the field discriminant may share many
primes. The prime $p$ itself divides $D$ exactly once. Factor the
primitive idele class character by the Chinese remainder theorem as
$$
 \chi=\chi_0\chi_p,\qquad
 \operatorname{cond}(\chi_p)=p,\qquad
 \operatorname{cond}(\chi_0)=D/p\mid q .
$$
The factors are quadratic, with the real signs determined by parity.
The factor at $p$ is nontrivial because the original character is
primitive. Equivalently $\chi_p$ corresponds to the prime
discriminant $(-1)^{(p-1)/2}p$.

Let $\pi'=\pi\otimes\chi_0$. Multiplication by
$\chi_0\circ\det$ preserves cuspidality and trivial central character.
A $K(q)$-fixed vector remains $K(q)$-fixed after twisting. Indeed
determinants of the principal lifts are one modulo $q$ and the
central ambiguity is a square. At good primes the determinants are
units and the twisting character is unramified. Real rotations act
as before and the Laplace eigenvalue is unchanged. The conductor
argument in Section 2 applies anew, giving
$$
 N'=N_{\pi'}\mid q^2,\qquad (N',p)=1 .
$$
One uses the **primitive Maaß form of $\pi'$** for the $L$-value
estimate, irrespective of whether the original test vector is old.
The period and its local factors still belong to the original
$\pi$. The identity used here is the representation identity
$L(1/2,\pi\otimes\chi)=L(1/2,\pi'\otimes\chi_p)$, with the
finite Euler factors included.

### Two classical estimates

Apply [Blomer–Harcos, *Addendum to Hybrid bounds for twisted
L-functions*, Theorem 2′](https://real.mtak.hu/19824/1/hybridbounds_addendum.pdf#page=1)
in its Maaß case. In their notation the level is $N'$, the primitive
character modulus is $p$, the argument is $1/2$ and the spectral
parameter $\mu$ is the parameter of
[the original paper, (1.2)](https://www.renyi.hu/~gharcos/hybridbounds.pdf#page=1).
The two common-divisor factors in the addendum are $(N',p)^{1/8}$
and $(N',p)^{1/4}$, both one by the preceding step. Thus
$$
\begin{aligned}
 |L(1/2,\pi\otimes\chi)|
 &\ll_\epsilon (qpT)^\epsilon T^{7/2}
 \big((N')^{1/4}p^{3/8}+(N')^{1/2}p^{1/4}\big)\\
 &\ll_\epsilon (qpT)^\epsilon T^{7/2}
 \big(q^{1/2}p^{3/8}+q p^{1/4}\big).
\end{aligned}
$$
With convexity on $\pi$ and $D\ge\kappa p$, (P) gives, for an
absolute archimedean exponent $B$,
$$
 |W_{\rm cusp}|\ll_\epsilon(qp)^\epsilon T^B\kappa^{-1/4}
 \big(q^{1/2}p^{-1/16}+q^{3/4}p^{-1/8}\big).
 \tag{C'}
$$

For the continuous term the primitive character associated to
$\xi\chi$ has conductor $a\mid qp$ and $p\mid a$, since $\xi$ is
unramified at $p$. In particular it is nonprincipal. Use the
$r=2$ case of [Burgess, *On Character Sums and L-Series II*](https://academic.oup.com/plms/article-abstract/s3-13/1/524/1531374),
also stated in [Punch, equation (1)](https://arxiv.org/pdf/2610.22939#page=1).
This case requires no cubefree hypothesis. For that primitive
character $\rho$, the partial sums through $x$ have modulus
$\ll_\epsilon x^{1/2}a^{3/16+\epsilon}$. Partial summation on the
critical line, using this bound to $a^2$ and the bound $a$ from
periodicity thereafter, gives
$$
 |L(1/2+it,\rho)|\ll_\epsilon T a^{3/16+\epsilon}.
$$
The logarithm from the first integral has been absorbed into
$\epsilon$. Combining with convexity for $\xi$ gives
$$
 |W_{\rm Eis}|\ll_\epsilon (qp)^\epsilon T^B
                 \kappa^{-1/4} q^{7/16}p^{-1/16}.
 \tag{E'}
$$
Here $q^{7/16}=q^{1/4}q^{3/16}$, and
$p^{-1/16}=p^{3/16}p^{-1/4}$.

### Numerical scope of this alternative

The summation in Section 6 applied to (C') and (E') gives the bound
to check in place of (S),
$$
\begin{aligned}
 |\nu_{p,k,g}(\Phi)-\mu(\Phi)|
 \ll_\epsilon (qp)^\epsilon\mathcal D_j(\Phi)\kappa^{-1/4}
 \Big[ V^{1/2}
 \big(q^{1/2}p^{-1/16}+q^{3/4}p^{-1/8}\big)
       +q^{23/16}p^{-1/16}\Big].
 \tag{S'}
\end{aligned}
$$
With $V\le q^3$ or the narrower $V\le q^2$ of Section 7 this yields
the following **strict sufficient inequalities to audit** for a
fixed exponent $\eta$ in $k\le p^\eta$.

| Test space | Arbitrary $k$ | Squarefree $k$ |
|---|---:|---:|
| Principal level $K(4k)$ | $\eta<1/32$ | $\eta<1/28$ |
| Full orbit of admissible labels | $\eta<1/24$ | $\eta<1/20$ |

For instance, on the full orbit the three costs, before the common
$\epsilon$ loss and $\kappa^{-1/4}$, are
$q^{3/2}p^{-1/16}$, $q^{7/4}p^{-1/8}$ and
$q^{23/16}p^{-1/16}$. For squarefree $k$ subtract $1/4$ from
each level exponent since $\kappa=q/4$. In each cell the strict
inequality leaves room to absorb $\epsilon$ and $c_g=k^{o(1)}$
before choosing the smoothing width in
[the whole-surface comparison](poisson-level.md#5-transferring-comparisons-over-the-whole-surface).
No endpoint case is inferred from these estimates.
