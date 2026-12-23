# Changing the window changes the second transition

How far apart can the two [shape transitions](poisson-window-shape.md) be?
For centrally symmetric convex windows of fixed area and bounded diameter,
the coefficient of $\log r/\theta$ in the separation can take **every
value from $3/2$ to $3$** and no value outside this interval. The disk
and square give the two endpoints. Ellipses show how the disk exponent
changes when a preferred direction becomes visible.

| Window of area $\pi$ | Leading edge factor $R_{r,K}$ | Coefficient of $\log r/\theta$ |
|---|---|---|
| Disk | $8\sqrt{2/\pi}\,r^{-3/2}$ | $3/2$ |
| Fixed ellipse with semiaxes $a,a^{-1}$, $a>1$ | $16r^{-2}/(\pi\sqrt{1-a^{-4}})$ | $2$ |
| Square | $32r^{-3}$ | $3$ |

**Scope.** Sections 1–4 are geometric identities and estimates.
Section 5 deduces a result for the full planar Haar model using the
paper estimates for the disk, with the changes in their proofs specified
there. Section 6 gives the center displacement for the two extremal
prime lists. Section 7 treats the separate question of large counts
in ordinary sampling. The angle is part of the Haar sample throughout.
A transfer to arithmetic planes would also have to control that angle.

## 1. The chord integral and a distance moment

Let $K=-K$ be a compact convex body of area $\pi$, with Euclidean
diameter $D$ and $K\subset R\mathbb B$ for the unit disk $\mathbb B$
and a fixed $R\ge1$. Write $e_\phi=(\cos\phi,\sin\phi)$ and
$h=h(\phi,v)$ for the length of the chord on
$v e_\phi^\perp+\mathbb R e_\phi$, zero for a missing chord. Use
$$
 \langle f\rangle=\frac1\pi\int_0^\pi\int_{\mathbb R}
 f(\phi,v)\,dv\,d\phi .
$$
For independent uniform $X_1,X_2$ in $K$ and $q>1$,
$$
 \langle h^q\rangle
 =\frac{q(q-1)}{2\pi}\int_{K^2}|x-y|^{q-3}\,dx\,dy
 =\frac{\pi q(q-1)}2\,\mathbb E|X_1-X_2|^{q-3}.             \tag{1}
$$
This is the planar chord identity in
[Li, Wan and Zhang (2026), (1.2) and (1.4)](https://arxiv.org/pdf/2611.34385#page=2).
For a direct normalization check use $y=x+\rho e_\phi$ in the double
integral, $\rho\in\mathbb R$, $0\le\phi<\pi$, with Jacobian $|\rho|$.
On each chord the remaining integral of $|s-t|^{q-2}$ over its square
is $2h^q/(q(q-1))$. In particular $\langle h^3\rangle=3\pi$ by the
[Poincaré–Hadwiger formula, Lutwak, Xi, Yang and Zhang (2025), (1.12)](https://arxiv.org/pdf/2502.08082#page=5).

For $z>0$ put $\ell=\min(1,h/z)$. For $r>3$ let
$$
 K_{r,K}(b)=\frac1\pi\left\langle\int_0^b z^2\ell^r\,dz\right\rangle .
$$
Splitting at $h$ gives $K_{r,K}(\infty)=r/(r-3)$. Beyond the last
possible full chord there is an exact power law. For $b\ge D$,
$$
 K_{r,K}(\infty)-K_{r,K}(b)=R_{r,K}(D/b)^{r-3},\qquad
 R_{r,K}=\frac{D^{3-r}\langle h^r\rangle}{\pi(r-3)}
 =\frac{r(r-1)}{2(r-3)}\,\mathbb E U^{r-3},\quad
 U=\frac{|X_1-X_2|}{D}.                                     \tag{2}
$$
Here and below $D$ denotes the window diameter. The disk note also
uses that letter for a product, which we write as $Qr/(r-3)$.

If $\Pr(U>1-h_0)\sim C h_0^\gamma$ as $h_0\downarrow0$, then
$$
 R_{r,K}\sim \tfrac12 C\Gamma(\gamma+1)r^{1-\gamma}.           \tag{3}
$$
Indeed put $n=r-3$ and integrate the survival function against
$n x^{n-1}\,dx$. After $x=1-t/n$, the integrand multiplied by $n^\gamma$
converges to $Ct^\gamma e^{-t}$. It is dominated for $n\ge2$ by a
constant times $t^\gamma e^{-t/2}$ on $[0,n]$, since the assumed
power upper bound extends over $0<h_0\le1$ by increasing its constant.

## 2. The ellipse crossover

Take $K=A\mathbb B$ with $A=\mathrm{diag}(a,a^{-1})$, $a\ge1$.
The difference of two independent disk points has uniform direction
independent of its length. This special case of
[Götze, Gusakova and Zaporozhets (2017), Corollary 1.6](https://arxiv.org/pdf/1711.06578#page=3)
gives the exact quotient, since $D=2a$,
$$
 \frac{R_{r,K}}{R_{r,\mathbb B}}
 =\frac1\pi\int_0^\pi(1-\delta\sin^2\phi)^{n/2}\,d\phi,\qquad
 n=r-3,\quad\delta=1-a^{-4}.                                \tag{4}
$$
If $n\delta\to c<\infty$, this tends to
$\pi^{-1}\int_0^\pi\exp(-c\sin^2\phi/2)\,d\phi$ by dominated
convergence. If $n\delta\to\infty$, the quotient is asymptotic to
$\sqrt{2/(\pi n\delta)}$. By symmetry restrict to $[0,\pi/2]$ and put
$t=\sqrt{n\delta}\,\phi$. The integrand tends to $\exp(-t^2/2)$ and
is bounded by $\exp(-2t^2/\pi^2)$ using $\sin\phi\ge2\phi/\pi$.
With the [disk constant](poisson-window-shape.md#a-thinner-region-just-beyond-two)
this gives the ellipse entry in the table. In particular a varying
$\delta\sim c_0 r^{-\beta}$, $c_0>0$, $0<\beta<1$, gives exponent
$2-\beta/2$ for the edge factor.

The choice of length matters. If one measures shortest vectors by
$|A^{-1}v|$, transforming both the lattice and its marked points by
$A^{-1}$ gives the disk law exactly by Haar invariance. The table
uses the original **Euclidean** shortest length.

## 3. Square and uniform bounds

For a square, divide each absolute coordinate difference by the side
length. Their deficits $x,y$ from one are independent with densities
$2x,2y$ on $[0,1]$. Thus
$U^2=((1-x)^2+(1-y)^2)/2$. The event $U>1-h_0$ implies
$x+y<4h_0$ by $2x-x^2\ge x$ and its counterpart for $y$. Substituting
$(x,y)=h_0(s,t)$ and applying dominated convergence on that bounded
triangle gives
$$
 \lim_{h_0\downarrow0}h_0^{-4}\Pr(U>1-h_0)
 =\int_{s,t\ge0,\ s+t<2}4st\,ds\,dt=\frac83 .
$$
Equation (3) gives $32r^{-3}$. The full rectangle distance density
is classical, see Ghosh (1951), Theorem 2, reproduced by
[Bäsel (2012), p. 11](https://arxiv.org/pdf/1208.6228#page=11).

**Sharp bounds for the family.** Uniformly in the stated class as
$r\to\infty$,
$$
                    r^{-3}\ll R_{r,K}\ll_R r^{-3/2}.           \tag{5}
$$
For the upper bound, symmetry puts $K$ inside the disk of radius
$D/2$. Enlarge the domain of both points in the positive moment
integral. With $U$ normalized by the common diameter the cost relative
to the disk is at most $(D/2)^4\le R^4$. For the lower bound let
$x_1,x_2$ be endpoints of a diameter. Each
$(1-1/r)x_i+r^{-1}K$ lies in $K$ and has relative area $r^{-2}$.
For the two points in the respective copies $U\ge1-2/r$.
Now use (2). Neither bound needs smoothness or a unique diameter.

## 4. Fixed bodies realizing every intermediate exponent

For $1\le p<\infty$ consider the convex, centrally symmetric body
$$
             E_p=\{(x,y): x^2+y^2+|y|^p\le1\}.
$$
Rescale it to area $\pi$ to obtain $K_p$. The law of $U$ is unchanged
by this dilation. All these bodies have a common diameter bound since
$\tfrac12\mathbb B\subset E_p\subset\mathbb B$.
For **each fixed** $p$ one has $R_{r,K_p}\sim A_p r^{-\alpha_p}$ with
$0<A_p<\infty$ and
$$
 \alpha_p=
 \begin{cases}
    1+2/p & 1\le p<2,\\
    3/2+1/p & 2\le p<\infty .
 \end{cases}                                                  \tag{6}
$$
Together with the disk this fills the range in (5). Results on the
diameter of a large sample, such as
[Schrempp (2017), Theorem 1](https://arxiv.org/pdf/1709.03706#page=5),
concern a maximum over many dependent pairs. Here we only need an
endpoint estimate for one independent pair and prove it directly.

**Proof.** Work in $E_p$ with diameter two. Write $\epsilon$ for
the relative distance deficit. On $U>1-\epsilon$ both radii
$\rho_i$ exceed $1-2\epsilon$. Since
$|y_i|^p\le1-\rho_i^2$, both points are close to the horizontal
poles. They must be close to opposite poles, so we can write the pair,
up to exchange, as $\rho_1 e_{\phi_1},-\rho_2 e_{\phi_2}$ with
$|\phi_i|\ll_p\epsilon^{1/p}$. The exact relation
$$
 4U^2=(\rho_1+\rho_2)^2-2\rho_1\rho_2(1-\cos(\phi_1-\phi_2))
$$
gives $|\phi_1-\phi_2|\ll\sqrt\epsilon$ as well. Put
$\rho_i=1-\epsilon b_i$. Uniformly on this region
$$
 \frac{1-U}{\epsilon}
   =\frac{b_1+b_2}2+\frac{(\phi_1-\phi_2)^2}{8\epsilon}+o(1).
$$
Membership in $E_p$ is equivalent to
$2b_i-\epsilon b_i^2\ge(1-\epsilon b_i)^p|\sin\phi_i|^p/\epsilon$.

For $1\le p\le2$ set $\phi_i=\epsilon^{1/p} t_i$.
The limiting domain has $b_i\ge0$, $2b_i\ge|t_i|^p$ and
$$
   (b_1+b_2)/2+\mathbf1_{\{p=2\}}(t_1-t_2)^2/8<1 .
$$
The radial and angular Jacobian is
$\rho_1\rho_2\,\epsilon^{2+2/p}$. For $p>2$ set instead
$\phi_1=\epsilon^{1/p}t$ and $\phi_2=\epsilon^{1/p}t+\sqrt\epsilon\,q$.
The limit is $b_i\ge0$, $2b_i\ge|t|^p$ and
$(b_1+b_2)/2+q^2/8<1$, with Jacobian
$\rho_1\rho_2\,\epsilon^{5/2+1/p}$.
In each case the rescaled events lie in a fixed box by the preceding
bounds. The limiting region has positive volume and null boundary,
the latter by taking sections in the $b_i$ variables. Thus
$\Pr(U>1-\epsilon)\sim C_p\epsilon^{1+\alpha_p}$ where $C_p$ is
twice that four-dimensional volume divided by $|E_p|^2$.
The factor two accounts for the exchange of poles. Apply (3) to get
$A_p=C_p\Gamma(2+\alpha_p)/2$.

## 5. From the kernel to the Haar moment

Choose $K$ before sampling the lattice and marks.
Use the [whole-surface assumptions](poisson-fiber-law.md#1-result)
with the rotation included. More precisely choose a unimodular lattice
with Haar probability, independent uniform points of prescribed pairwise
coprime exact orders $N_i\ge3$ given the lattice, and an independent
common two-torsion shift given the lattice. Count the signed sums up
to overall reversal landing in the image of $uK$ on the torus.
Symmetry makes this well defined. Let $Y_K$ denote that count,
$M=2^{m-1}$, $u=(\pi M)^{-1/2}$ and $z=s/u$ for the Euclidean
shortest length $s$. Assume
$$
 \frac{w}{m\log m}\to d_*,\quad w=2^{r-1},\quad
 (1+d_*)\log(1+d_*)-d_*\log d_*=\log 2,
$$
and set
$$
 Q=\frac6{\pi^2 M}\prod_i\left(1+\frac{w-1}{\psi(n_i)}\right),\quad
 n_i=N_i/\gcd(2,N_i),\quad\psi(n)=n\prod_{p\mid n}(1+1/p).
$$

**Corollary of the paper estimates.** Uniformly for these windows and
for $b$ in a fixed bounded subset of $[0,\infty)$,
$$
 \begin{aligned}
 H_K&=\mathbb E(Y_K)_r=1+Q r/(r-3)+O_R(e^{-cm}),\\
 B_K(b)&=\mathbb E[(Y_K)_r\mathbf1_{\{z\le b\}}]
             =QK_{r,K}(b)+O_R(e^{-cm}) .                       \tag{7}
 \end{aligned}
$$
Here $c>0$ can depend on $R$ and the cutoff bound. These are
ordinary expectations of *falling factorials*. The event probability
for the unweighted count appears separately in Section 7.

**Ordinary shapes.** We give the details because merely enclosing $K$
in a disk loses the main term. For $s\ge M^{-1/8}$ use the
[ordinary-region proof](poisson-inner-window.md#2-shape-and-frequency-bookkeeping).
All upper bounds for discarded tuples apply by inclusion in $Ru\mathbb B$.
This disk has squared-radius parameter $R^2$ in the permitted interval
$[0,B\log m]$ for fixed $B>0$ and large $m$. In particular one can
bound the discarded contribution by subtracting the regular-tuple
main term for that disk from its total ordinary moment, both with
exponential accuracy. The small mass where $s<M^{-\epsilon/2}$ and
the proportion of exceptional matrices cost exponentially little
even times $(R^2)^r=\exp(o(m))$.

On regular tuples with $s\ge M^{-\epsilon/2}$ retain the
[conditional grids and smoothing](poisson-critical.md#6-the-sieve-on-a-regular-tuple).
Their smoothed joint law is Haar on the product torus. Off an event
of probability at most $M^{-4r}$ the displacement of every point is
at most $d=O(M^{-1/2-\epsilon}/s)$. For every unit normal the
supporting strip of $K$ has width twice its support value and
orthogonal extent at most $2R$. Its area bound implies
$c_R\mathbb B\subset K$ with $c_R=\pi/(4R)$. Hence the contracted
and enlarged sets $(1\pm d/(u c_R))uK$ sandwich the test under this
perturbation. Both lie below the injectivity radius, and their areas
are $M^{-1}(1+O_R(M^{-\epsilon/2}))$. Multiplying the $r$ factors
gives $M^{-r}(1+O_R(e^{-c'm}))$ on every conditional grid used in
the sieve. Its centered expansion applies unchanged with reference
$M^{-r}$. Summing gives the ordinary term one. No ordinary shape
enters a bounded length cutoff.

**Discarded cusp tuples.** In the [normal estimate](poisson-normal.md#3-frequency-and-shape-bounds)
use the enclosing disk and the frequency scale $\rho=rRu$.
The displayed statement there restricts the radius, so we record
the dependence in its proof. The matrix count of §2 is independent
of the radius. In §3 the cutoffs have product comparable to
$\rho^{-2}$, the loss $(C_R r^2)^r$ is $\exp(o(m))$, and the mass
of a bin is $O(\rho^2 J^2)$. The cutoff logarithm is still $O(m)$.
For $s/u>Z=e^{\eta m}$ the first bin parameter is
$\gg Z/(Rr)$, retaining an exponential saving. In §4 the vertical
coordinate bound is $Rus$, so $rH Rus<1/4$ as before. This proves
the same exponential bound for tuples in multiple fibers or beyond
$Z$ in the cusp, for each fixed sufficiently small $\eta>0$.

**Single fiber.** In a reduced basis the direction $\phi$ of the
short vector is uniform modulo $\pi$, independently of shape.
Changing its sign reverses both coordinates and preserves the test.
Fix the angle and shear. At centered vertical coordinate $v_0$ the
horizontal test, when the section exists, is an arc of length
$\ell(z,\phi,v_0/(us))$. Its center can depend on the angle and
height. The [horizontal estimates](poisson-fiber-law.md#4-horizontal-concentration-inside-a-fiber)
are uniform over all such arcs. Convexity makes the chord length
concave on the projected interval, so all its positive superlevel
sets are intervals. The vertical arc comparison therefore gives
$$
 us\int_{\mathbb R}\ell(z,\phi,v)^r\,dv+
 O_R(us e^{-cm}+e^{-\Omega(m\log m)})
$$
for the expected fraction of successful distinct tuples in a central
fiber of free signs. For a zero-width section the main term vanishes,
and the arc discrepancy also covers a singleton. The factor $us$ in
the horizontal error follows by first testing $|v_0|\le Rus$.
The two end estimates for the number of free signs in
[§3 of the same proof](poisson-fiber-law.md#3-the-two-tails-of-the-free-sign-count)
only change by a constant in this vertical bound.

Multiplying by $Mw^j$ for $j$ free signs, integrating against
$6s\,ds/\pi$ and averaging over $\phi$ gives $QK_{r,K}(b)$ exactly
for the main term through $b\le Z$ after restoring the end weights.
For the unrestricted calculation the omitted geometric integral
beyond $Z$ is bounded by $(2R)^{r+1}Z^{3-r}/(r-3)$ before normalization.
As $Q\le\exp(o(m))$, choosing $\eta$ sufficiently small absorbs
$Z^3$ in the integrated error. This proves (7).

## 6. Location of the second window

At the first transition $B_K(D)/H_K=1-H_K^{-1}+o(1)$ by (5) and
(7). To retain the ordinary contribution while passing the diameter,
condition the tuple-weighted sample on $z>D$. For fixed $t\ge0$
let $b_t=D\exp(t/(r-3))$ and $\Lambda_K=QR_{r,K}$. Equations (2)
and (7) give the exact leading ratio
$$
 \frac{B_K(b_t)-B_K(D)}{H_K-B_K(D)}
 =\frac{\Lambda_K(1-e^{-t})+O_R(e^{-cm})}
        {1+\Lambda_K+O_R(e^{-cm})}.
$$
When $\Lambda_K\to L$ this gives exponential weight $L/(1+L)$
and the remaining mass at infinity, including the endpoint conventions.

Take either order list $(4,3,5,\ldots,p_m)$ or $(3,5,\ldots,p_{m+1})$
with $p_1=2$. Write $\mu$ for the interpolated zero of
$\log(Qr/(r-3))$ in $m$ at fixed $r$ and
$\theta=\log 2-\log(1+d_*)$. The
[uniform score expansion](poisson-fiber-score.md#3-the-integer-transition)
gives $\log Q=-\theta(m-\mu)+o(1)$ for $|m-\mu|=O(\log r)$,
as explained in the [disk calculation](poisson-window-shape.md#removing-the-upper-cutoff-gives-a-second-transition).
For $K$ fixed during each interpolation, let $\nu_K$ solve
$\log(QR_{r,K})=0$ with the same interpolation. The scores decrease
near the crossing. Equation (5) brackets this zero between
$\mu-O_R(\log r)$ and $\mu$, so
$$
 \mu-\nu_K=-\frac{\log R_{r,K}}{\theta}+o(1),\qquad
 \tfrac32\log r-O_R(1)\le\theta(\mu-\nu_K)\le3\log r+O_R(1).
$$
If $R_{r,K}\sim A r^{-\alpha}$, the separation is
$(\alpha\log r-\log A)/\theta+o(1)$. If $m-\nu_K\to d$, the
exponential weight tends to $1/(1+e^{\theta d})$. These statements
allow integer rounding without assuming convergence of its phase.
They apply also to a sequence $K=K_r$ in the bounded family.
They do not require an exponent to exist for every sequence.

## 7. The threshold law under ordinary sampling

First consider only the deterministic kernel. For $0<t\le1$ and $a\ge0$,
$$
 \left\langle\int_0^{a/t} z^2\mathbf1_{\{\ell\ge t\}}\,dz\right\rangle
 =\frac{\pi}{t^3} F_K(a),\qquad
 F_K(a)=\frac1{3\pi}\langle\min(a,h)^3\rangle .
$$
Indeed $z\le h/t$ is the threshold test. In particular $F_K(D)=1$,
and the unnormalized mass is $\pi/t^3$ once the length cutoff
reaches $D/t$. The density of the scaled length is
$g_K(a)=a^2\langle\mathbf1_{\{h\ge a\}}\rangle/\pi$ for $a>0$
by integration in the opposite order. It is supported on $[0,D]$
and bounded by $8R^3/\pi$. Also
$\langle\int_0^\infty z^2\ell^4\,dz\rangle=4\pi$.
Thus the mass and fourth-moment bound are independent of shape,
while the length profile can vary with shape.

**Haar consequence using the [dyadic tail argument](poisson-dyadic-tail.md).**
Take the first $m$ odd primes, in its first critical window, and write
$b_j$ for the probability of $j$ free signs. Let $A,V$ be the mean and
variance under probabilities proportional to $w^j b_j$. For fixed
$C>0$, $|k-A|\le C\sqrt V$, $2^{k-1}<n\le2^k$ and $t=n/2^k$,
the same estimates give
$$
 \Pr(Y_K\ge n)=(1+o(1))\,\frac6{\pi^2}\frac{b_k}{M2^k}\,t^{-3},
 \qquad
 \Pr(tz\le a\mid Y_K\ge n)=F_K(a)+o(1).
$$
Both errors are uniform over the stated class of windows and band,
the second also over $a\ge0$. The first estimate is relative and
the second absolute. The jump across $2^k$ therefore has the same
leading ratio $8\,2^{-r}$.

Here are the changes to the proof, including the inputs which need
more than chord integration.

* For an upper bound on ordinary shapes use the enclosing disk in
  the ordinary estimate at order $r+1$. Replacing $u$ by $Ru$ in
  [the frequency bound](poisson-dyadic-tail.md#3-three-inputs-and-their-ranges)
  leaves both cutoff scales unchanged up to fixed factors and costs
  only $\exp(o(m))$, which is absorbed since $k/m\to\theta>0$.
  The far cusp and mixed-fiber bounds are exactly the discarded
  estimates of Section 5. The free-sign weights are unchanged.
* Replace $us$ by $Rus$ in the necessary vertical test for two
  external rows. Its product bound therefore gains at most a factor
  $R^2$. The estimates for $j<k$ and for double counting at $j\ge k$
  retain their savings. For $j>k$ the fourth-moment bound just
  computed applies, with the horizontal error integrated only over
  the enlarged vertical test. Its cost is still exponentially small
  for sufficiently small $\eta$ in $Z=e^{\eta m}$.
* For $j=k$ use the same two comparisons with
  $t_- = t-\xi$ and $t_+=\min(1,t+\xi)$, $0<\xi<1/4$. At length
  fraction one every point on the circle is covered, even for a
  translated chord. The vertical superlevel tests are intervals
  as in Section 5. With the extra restriction $tz\le a$ the two
  main integrals are $\pi t_\pm^{-3}F_K(a t_\pm/t)$ for
  $Z\ge 8R$. This follows because $D/t_\pm\le8R$.
  The difference from $\pi t^{-3}F_K(a)$ is $O_R(\xi)$ uniformly
  in $a$: above $4R$ all three distribution functions equal one,
  and below it the displayed bound on $g_K$ applies. Take $m$ to
  infinity before sending $\xi$ to zero. Without the extra
  restriction all three profile factors equal one.

The [variable jump coefficient](poisson-dyadic-rate.md) also applies
on a possibly smaller interval about $\theta$ for each fixed $R$.
Use the exponent from the discarded cusp estimate in Section 5 to
choose that interval. In the finite expansion for $j=k+d$ the
angle-averaged main term at gate $h$ and cutoff $B$ becomes
$6u^4 h^{-3}F_K(hB)$. The integrated change between two gates is
bounded by $6u^4$ times the change of their inverse cubes in absolute
value by monotonicity. For the retained range of $d$, the upper
cutoff eventually satisfies $t2^{-d}Z\ge2R$. For the atom use the
Lipschitz bound on $F_K$ above, and for the restricted result replace
the disk cutoff $4$ by $4R$. Orientation averaging is essential for
the common leading constant.

**Verification boundary.** The
[Lean kernel](../../../lean/GrossCrossings/Directional/SignFiberDyadicKernel.lean)
proves the threshold integral for arbitrary bounded nonnegative chords
in terms of their cubic integral. It specializes to the disk, including
the normalized CDF, radial coefficient and fourth moment. The planar
chord identity, the asymptotics for varying shapes, and the deduction
of the Haar conclusions here are paper arguments. No statement here
transfers angle-dependent tests to moving Gross lattices.
The [convex bounds](../../../lean/GrossCrossings/Directional/SignFiberChordBounds.lean)
prove the lower estimate and disk comparison. Their last upper estimate
takes the disk chord identity as input. The [numerical checks](check_poisson_chord.py)
use finite sums and separate quadratures.
