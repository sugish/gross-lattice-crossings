# Shrinking minima and growing moments on Gross lattice shapes

Two applications of effective shape equidistribution require relative
accuracy on small sets. The first is a joint law of two successive
minima of the actual Gross lattice. The second averages a signed-sum
experiment over those same shapes, with fresh independent torsion
points sampled **after** the lattice is chosen.

## 1. Arithmetic measure and input

Let $p\ge7$ be prime. Choose a geometric supersingular isomorphism class
$[E]$ uniformly, or with probability proportional to $1/|\mathrm{Aut}(E)|$.
Write $\nu_p$ for the resulting shape law of
$$
 L=(2p)^{-1/3}\Lambda_E,\qquad
 \Lambda_E=\{2z-\mathrm{trd}(z):z\in\mathrm{End}(E)\},
$$
using the reduced norm as squared length. The Gram determinant before
rescaling is $4p^2$. We count classes with their multiplicities under
the shape map. Uniform sampling of distinct order types is a separate
question.

Here is the precise external input from
[Pham, Theorem A, (1.3)–(1.8), v1](https://arxiv.org/pdf/2611.18167v1#page=3).
Set $G=\mathrm{SL}_3(\mathbb R)$, $\Gamma=\mathrm{SL}_3(\mathbb Z)$,
$K=\mathrm{SO}_3(\mathbb R)$, $Y_0=\Gamma\backslash G$ and
$X=Y_0/K$. At $y=\Gamma g$ use the column lattice $g^{-1}\mathbb Z^3$.
Write $\mu$ for Haar probability and its projection to $X$. There are
absolute $d\in\mathbb N$, $d\ge1$, and $\kappa>0$ such that for either
choice of $\nu_p$ and every compactly supported test $f$ on $X$ with
smooth lift $\widehat f$ to $Y_0$,
$$
 |\nu_p(f)-\mu(f)|\ll p^{-\kappa}N_d(f),\qquad
 N_d(f)^2=\sum_{\deg D\le d}
 \|\mathrm{ht}^{\,d} D\widehat f\|_{L^2(Y_0,\mu)}^2. \tag{1}
$$
Here $D$ ranges over monomials in a fixed basis of right-action
derivatives, and
$$
 \mathrm{ht}(y)=\sup_{0\ne Z\in\mathfrak{sl}_3(\mathbb Z)}
                   \|g^{-1}Zg\|^{-1}.
$$
The fixed Lie algebra norm is equivalent to the operator norm. All
power ranges below use the same $d,\kappa$ as (1). They give no
specific numerical exponent without quantitative values for that input.

## 2. Height cutoff and smoothing

Let $s=\lambda_1(L),t=\lambda_2(L),w=\lambda_3(L)$ be **lengths** and put
$D_0(L)=1/(s^2t)$. We claim
$$
 \mathrm{ht}\ll D_0,\qquad
 \mu\{D_0>H\}\ll H^{-2}\log(2H) \quad(H\ge2).                 \tag{2}
$$
Indeed $g^{-1}Zg$ preserves $L$ by mapping it into $L$.
For $Z\ne0$ it has a nonzero image on at least one of three independent
vectors of length at most $w$. Its operator norm is at least $s/w$.
Minkowski's second theorem gives $stw\ll1$, proving the first bound.
Also $t\ll s^{-1/2}$, so $D_0\gg s^{-3/2}$. The set $D_0\le H$ is
compact by continuity of the minima and Mahler's criterion.

For the second bound choose a shortest vector $v$ and a shortest vector
independent of it. In their plane use the saturated lattice. Its basis
$v,z$ obtained by reducing a second generator modulo $v$ satisfies
$|z|=t$ and $2|v\cdot z|\le s^2$. Indeed the projection height of $z$
over $v$ is at least $\sqrt3\,|z|/2$ since $s\le|z|$. A multiple of
projection index at least two has greater length, and index one is
minimized by reduction. This basis is an ordered primitive frame in $L$.
By [Strömbergsson–Södergren, Theorem 2.5](https://arxiv.org/pdf/2211.05454#page=7)
its counting measure averaged over $L$ has Lebesgue density
$1/(\zeta(3)\zeta(2))$ on ordered pairs. The angular restriction has
cosine interval of length $s/t$. Integrating this upper count, for fixed
sufficiently large constants $c_1,c_2$, gives
$$
 \mu\{D_0>H\}\ll
 \int_0^{c_1}s^3\min(c_2s^{-1},H^{-2}s^{-4})\,ds
 \ll H^{-2}\log(2H)
$$
by splitting at $s=H^{-2/3}$. In particular, dyadic summation gives
$$
 \left(\int_{D_0\le 2H}\mathrm{ht}^{\,2d}\,d\mu\right)^{1/2}
 \ll H^{d-1}\log(2H),                                      \tag{3}
$$
including $d=1$.

**Comparison lemma.** Let $F_-,F,F_+$ be Borel functions on $X$ with
values in $[0,B]$. For $0<\delta\le1/10$ suppose
$$
 F_-(yh)\le F(y)\le F_+(yh)
 \quad\text{whenever }\ \|h\|_{\rm op},\|h^{-1}\|_{\rm op}\le e^\delta.
$$
Here and below evaluation on $Y_0$ denotes the right $K$-invariant lift.
For $H\ge2$ we have
$$
 \mu(F_-)-B\,\mathcal E\le\nu_p(F)\le\mu(F_+)+B\,\mathcal E,
 \qquad
 \mathcal E\ll \log(2H)\left(H^{-2}
                   +p^{-\kappa}\delta^{-d}H^{d-1}\right).    \tag{4}
$$

*Proof.* Use a nonnegative smooth probability kernel $\phi_\delta$ on
$G$ supported in the stated neighborhood, invariant under conjugation
by $K$. Take a fixed nonnegative radial smooth bump in an $\mathrm{Ad}(K)$-invariant ball
in the Lie algebra, rescale by $\delta$ and use exponential coordinates
with Haar normalization. Choose the initial ball small enough for the
support condition. For
$S_\delta U(y)=\int_G\phi_\delta(h)U(yh)\,dh$ this gives a smooth
right $K$-invariant function when $U$ is a bounded right $K$-invariant
Borel function. Differentiating $S_\delta U(y\exp(vZ))$ after the
change $h\mapsto\exp(vZ)h$ puts all derivatives on the kernel. Their
$L^1$ norms of order $j$ are $O_j(\delta^{-j})$ by the coordinate
rescaling, since the normalization cancels the volume factor.

With $\chi=\mathbf1_{\{D_0\le H\}}$ use the minorant
$S_\delta(\chi F_-)$ and the majorant
$B-S_\delta(\chi(B-F_+))$. The two convolutions have support in
$D_0\le e^{3\delta}H\le2H$, since moving from $y$ to $yh$ applies
$h^{-1}$ to the lattice and changes each minimum by at most a factor
$e^\delta$ in either direction. By (3) their norms in (1) are
$O(B\delta^{-d}H^{d-1}\log(2H))$. Apply (1) only to those compactly
supported convolutions. The constant $B$ integrates exactly. Haar
invariance removes the smoothing in the two Haar integrals, leaving
a cutoff loss at most $B\mu(D_0>H)$ on each side. This proves (4)
without a separate arithmetic cusp bound. $\square$

Taking $H=(p^\kappa\delta^d)^{1/(d+1)}$ when this is at least two gives
$$
 \mathcal E\ll \eta_p\,\delta^{-2d/(d+1)},\qquad
 \eta_p=p^{-2\kappa/(d+1)}\log(2p).                           \tag{5}
$$

## 3. Joint law at shrinking thresholds

**Theorem.** For $0<a\le b$ with $ab^2\le1$, put
$$
 J(a,b)=\frac{a^4(3b^2-2a^2)}{2\zeta(3)}.
$$
Uniformly when $\eta_p/J(a,b)\to0$,
$$
 \nu_p\{\lambda_1\le a,\ \lambda_2\le b\}
 =J(a,b)\left[1+
 O\!\left(\left(\frac{\eta_p}{J(a,b)}\right)^{(d+1)/(3d+1)}\right)
 \right].                                                    \tag{6}
$$
In particular $a=p^{-\alpha},b=p^{-\beta}$ work for
$\alpha\ge\beta\ge0$ and $2\alpha+\beta<\kappa/(d+1)$.
The corresponding squared norms in $\Lambda_E$ have thresholds
$(2p)^{2/3}a^2,(2p)^{2/3}b^2$.

*Proof.* The [joint Haar calculation](three-minima.md) uses the
primitive reduced pairs of Section 2. We recall the boundary detail
needed for smoothing. The expected count divided by four is
$$
 \frac{8\pi^2}{4\zeta(3)\zeta(2)}
       \int_0^a s^3\int_s^b t\,dt\,ds=J(a,b).
$$
It always bounds the Haar joint probability from above. Each qualifying
lattice gives at least four sign choices, and each pair gives a qualifying
lattice. If $ab^2<1$, all qualifying pairs lie in the same plane, since
a vector of length at most $a$ together with two of length at most $b$
cannot span three dimensions. In that saturated plane the reduced
basis is unique up to the two signs off the ties $s=t$ and
$2|v\cdot z|=s^2$, null sets by frame integration. Thus equality holds.
At $ab^2=1$ the same equality follows by squeezing from below.

In (4) use the joint indicator with both thresholds changed by factors
$e^{\pm\delta}$ and $B=1$. The lower Haar value equals
$e^{-6\delta}J(a,b)$, and the upper value is at most
$e^{6\delta}J(a,b)$ even if the larger thresholds cross the determinant
boundary. Use (5) and take
$\delta=(\eta_p/J(a,b))^{(d+1)/(3d+1)}$. Then $\delta\to0$ and
$p^\kappa\delta^d\to\infty$ since $J(a,b)\le1$. This gives (6).
$\square$

## 4. Independent marks and growing moments

Given $L$, take independent uniform points $x_i$ of exact order $q_i$
in $\mathbb R^3/L$, where $q_1,\ldots,q_m$ are the first $m$ odd primes.
Use **zero translation**. Put $M=2^{m-1}$ and $(4\pi/3)u^3=x/M$ with
$x>0$. Write $Y_u$ for the number of sign labels modulo simultaneous
reversal for which $\sum_i\sigma_i x_i$ has a lift of norm at most $u$.
Let $(Y_u)_r$ denote the falling factorial. Expectations with a
subscript $\nu_p$ or $\mu$ include both the indicated lattice law and
the independent draws given the lattice.

**Theorem.** Suppose $m\to\infty$ along primes $p\to\infty$ and for
some fixed $\varepsilon>0$,
$$
 m\le \left(\frac{\kappa}{d+1}-\varepsilon\right)\log_2 p.    \tag{7}
$$
Let $r$ be an integer with $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$.
Then
$$
 \frac1m\log\mathbb E_{\nu_p}(Y_u)_r
 \longrightarrow G_\lambda=\max\{0,\log\lambda+1-\log2\}.     \tag{8}
$$
If $\lambda<2/e$, for some $c>0$,
$$
 \mathbb E_{\nu_p}(Y_u)_r=x^r+O(e^{-cm}).                     \tag{9}
$$
These conclusions hold uniformly for $x$ in a fixed compact subinterval
of $(0,\infty)$.

*Proof.* On the shape space take
$F_u(L)=\mathbb E[(Y_u)_r\mid L]$. The residue vectors in any lattice
basis run independently over $\mathbb F_{q_i}^3\setminus\{0\}$. A
basis change permutes each set. The test is Borel by enumerating all
integer translates and averaging finitely many inputs. The map $h^{-1}$
takes the sample bijectively to the corresponding sample on $h^{-1}L$
and preserves its conditional probabilities. For each choice of inputs
it sends every hit at $u$ to a hit at $e^\delta u$. The inverse gives
the lower comparison. Since $(j)_r$ is nondecreasing on nonnegative
integers, (4) applies with $F_\pm=F_{e^{\pm\delta}u}$.

We use two inputs proved separately in this project.

* The [fixed-lattice bound](three-threshold.md) gives
  $\sup_L\mathbb E[Y_u^r\mid L]\le
  \exp((G_\lambda+2\log2+o(1))m)$. Only this weaker consequence of
  the exponent bound there is needed. It supplies $B$ for all three
  tests since $(j)_r\le j^r$ and we may take a fixed larger radius
  parameter $x$ by monotonicity.
* The [Haar moment law](three-law.md) gives (8) under $\mu$ at each
  fixed radius parameter, and (9) under $\mu$ uniformly on compact
  intervals of parameters when $\lambda<2/e$.

Take $\delta=e^{-c_0m}$ for sufficiently small fixed $c_0>0$.
By (7), $p^\kappa\delta^d\to\infty$ and
$$
 \log(B\mathcal E)
 \le G_\lambda m -2\varepsilon\log p
       +\frac{2dc_0}{d+1}m + o(m)+O(\log\log p).
$$
Thus (4) sandwiches the arithmetic expectation between the two
Haar expectations at $xe^{\pm3\delta}$ with additive error at most
$\exp((G_\lambda-c_1)m)$ for some $c_1>0$. Both Haar expectations
have exponent $G_\lambda$ by monotonicity between fixed parameters
bracketing the compact interval. This proves (8), including the
boundary $\lambda=2/e$. Below it, the displaced main terms satisfy
$(xe^{\pm3\delta})^r=x^r+O(e^{-c_2m})$ for some $c_2>0$, since
$r=O(\log m)$. This gives (9). $\square$

## 5. Relative accuracy for rare scores

There is also a transfer where the probability itself can be much smaller
than every power of $p^{-1}$. Write
$$
 B_2=\prod_{i=1}^m\frac{q_i^2-1}{q_i^3-1},\qquad A_m=u^6 B_2 .
$$
Under (7) and for fixed $x>0$, the [three-dimensional majority constants](poisson-plane-majority.md)
satisfy
$$
 \Pr_{\nu_p}(Y_u=M)\sim
 \frac{\mathbb E_{\nu_p}[(Y_u)_r\mathbf1_{\{Y_u>M/2\}}]}{(M)_r}
 \sim C A_m,\qquad
 \Pr_{\nu_p}(Y_u>M/2)\sim C_{1/2}A_m                         \tag{10}
$$
for **every** integer sequence $r\to\infty$, $r\le M$.

Indeed each of the three conditionally averaged tests is bounded by
$B_2$ on every lattice, even at radius $e^\delta u$. Lifting to all $2^m$ signs, a strict majority
forces each coordinate to flip between two hits. The difference gives
a lift of $2x_i$ of length at most $2e^\delta u$. Multiplying by $q_i$
puts it in $L$, so all $x_i$ belong to the subtorus spanned by lattice
vectors of length at most $2q_m e^\delta u$. Here we used odd order to
recover $x_i$ from $2x_i$. Eventually the length bound is below one,
so this span has dimension at most two. Its saturated sublattice
extends to a lattice basis, giving the claimed conditional bound by
independence. Each statistic is monotone in the hit count.

Now (5) with $\delta=e^{-c_0m}$ as above gives
$B_2\mathcal E=o(B_2 M^{-2})=o(A_m)$. At each fixed dilation
$u\mapsto e^{\pm h}u$ the Haar equivalents in (10) are multiplied by
$e^{\pm6h}$. Squeeze first with fixed $h>0$, then let $h\downarrow0$.
The small factor $B_2$ in the conditional bound is what makes this
relative estimate possible.

The same argument gives a **full** factorial equivalent in the higher
range
$$
 r-\log_2 m-2\log_2\log m\longrightarrow+\infty,\qquad r\le M.
$$
In this range
$\mathbb E_{\nu_p}(Y_u)_r/(M)_r\sim C A_m$.
Indeed, with $n=\lceil\log_2 q_m+\log_2\log m+10\rceil$ we have
$r\ge n$ eventually. The normalized statistic is bounded above by
$(Y_u/M)^n$. The [conditional estimate (9)](poisson-high-moments.md)
bounds its mean on each lattice by
$(\prod_i q_i)^{-1}\exp(O(m/\log m))=B_2\exp(o(m))$
at a fixed enlarged radius. The product comparison follows from
$\sum_i q_i^{-2}<\infty$. The error in (5) still gives $o(A_m)$
because of the fixed margin in (7). The full Haar equivalent in
[the same note](poisson-high-moments.md) at fixed dilations gives
the conclusion by the preceding squeeze.

## 6. The two terms at the transition

**Corollary.** Assume (7) and let $2^{r-1}/(m\log m)\to2/e$ from
either side, allowing oscillation across the boundary. Uniformly for $x$
in a fixed compact subinterval of $(0,\infty)$,
with $C_{1,3}=C=(\pi^2+16)/(2\zeta(3))$ and $A_m$ as in Section 5,
there is $c>0$ such that
$$
 \mathbb E_{\nu_p}(Y_u)_r
   =x^r+O(e^{-cm})+(1+o(1))C_{1,3}(M)_r A_m.                 \tag{11}
$$

*Proof.* At this limit $G_\lambda=0$, so the comparison in Section 4
costs $O(e^{-c_1m})$ with $\delta=e^{-c_0m}$. Apply the
[Haar expansion](three-window.md) at $x_\pm=xe^{\pm3\delta}$,
using its uniformity in a compact neighborhood of $x$. Since
$r=O(\log m)$, the displaced bulk terms are
$x_\pm^r=x^r+O(e^{-c_2m})$. The other term is proportional to $x^2$
through $u^6$, so its displacement merely multiplies it by
$e^{\pm6\delta}=1+o(1)$. The two bounds give (11) regardless of which
term is larger. $\square$

In particular, under weighting by $(Y_u)_r$, the probability of a
perfect score is asymptotic to $z_m/(1+z_m)$, where
$z_m=C_{1,3}(M)_r A_m/x^r$. This follows by (10) and (11), since
$e^{-cm}=o(x^r)$. The first probability in (10) also has a uniform
equivalent on compact intervals by monotonicity and a finite mesh in
$x$, since its leading term is proportional to $x^2$.

**Scope.** The first theorem uses the two successive minima of the
arithmetic lattice directly. The signed-sum statements use the
extra randomization just specified. Marks extracted from a chosen
arithmetic plane, or supplied by an embedding, require a separate
joint distribution theorem. Equidistribution of shapes alone gives
no such conditional independence. The arguments here are paper proofs.
