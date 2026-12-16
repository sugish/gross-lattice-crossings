# A power saving at the unequal-minimum endpoint

Use the [geometric upper bound](unequal-sharp.md) and
[the construction with a prime index](unequal-bdh.md).
Let $h_F$ be the class number of $\mathbb Q(\sqrt{-p})$ at its
fundamental discriminant. Write $U(p)$ for the maximum over ordered
pairs with different minima and $C=\sqrt{64/(13\sqrt3)}$.

The following argument gives two-sided bounds using only the
fundamental CM packets for the shape estimate. For the asymptotic
and the sharper exponent $17/24$, see [the marked count](unequal-moving.md)
and [the improved range](unequal-sieve.md).

**Theorem.** Fix $0<\delta<1/60$. For any $\eta=\eta(p)$ with
$p^{-\delta}\le\eta=o(1)$, the number of ordered pairs of distinct
maximal-order types with $d_X\ne d_Y$ and $h_X>(C-\eta)p^{3/4}$ is

$$
 \asymp_\delta h_F\frac{p^{1/8}}{\log p}\,\eta^4 .
 \tag{1}
$$

In particular for each fixed $\epsilon>0$ and every sufficiently
large prime $p$,

$$
 0<Cp^{3/4}-U(p)\ll_\epsilon p^{11/15+\epsilon}.
$$

The constants can be ineffective because we use the Siegel lower
bound for $h_F$. We use a shrinking set only on the fixed modular
surface. A separate additive large sieve handles the growing prime
index. No hypothesis on zeros is used.

## 1. Small neighborhoods of the hexagonal lattice

Let $D$ be $-p$ if $p\equiv3\bmod4$ and $-4p$ otherwise. Write
$\mu$ for hyperbolic probability on the modular surface
$\mathrm{PSL}_2(\mathbb Z)\backslash\mathbb H$. For any genus $G$ at
this fundamental discriminant, let $\nu_G$ be the probability uniformly
distributed on its CM points, counted with proper-class multiplicity.
The number of genera is at most two and $|G|=p^{1/2+o(1)}$.

Consider a smooth test $F=F_\eta$ in a fixed compact subset, supported
on a bounded number of balls of radii $O(\eta)$, bounded by a constant
and with local derivatives of each order $j\le6$ bounded by $O_j(\eta^{-j})$.
Use local uniformizing charts at elliptic points. We claim that

$$
 |\nu_G(F)-\mu(F)|
 \ll_\epsilon p^\epsilon\left(
 p^{-1/16}\eta^{-7/4}+p^{-1/8}\eta^{-2}
 \right)=o(\eta^2)
 \tag{2}
$$

for $\epsilon$ chosen sufficiently small in terms of $\delta$.
We give the spectral argument because a fixed continuous test would
not suffice, and both parities of $D$ are needed.

Let $f$ be a level-one Hecke–Maaß cusp form normalized in $L^2$ and
let $E_t$ be the Eisenstein series at $1/2+it$ with the usual
$dt/(4\pi)$ spectral measure for hyperbolic area. Use $T=1+|t_f|$ or
$T=1+|t|$ respectively. By the genus Weyl sum formulas
[Humphries, Lemmas 6.6–6.7](https://arxiv.org/pdf/1705.05488#page=30)
and [Lemma 6.10](https://arxiv.org/pdf/1705.05488#page=31), after
division by $|G|^2$,

$$
 \begin{aligned}
 |\nu_G(f)|^2
 &\ll_\epsilon p^{-1/2+\epsilon}\sum_{d_1d_2=D}
 \frac{|L(1/2,f\otimes\chi_{d_1})L(1/2,f\otimes\chi_{d_2})|}
      {L(1,\mathrm{sym}^2 f)},\\
 |\nu_G(E_t)|^2
 &\ll_\epsilon p^{-1/2+\epsilon}\sum_{d_1d_2=D}
 \left|\frac{L(1/2+it,\chi_{d_1})L(1/2+it,\chi_{d_2})}
 {\zeta(1+2it)}\right|^2.
 \end{aligned}
$$

Here the unordered factorizations into coprime fundamental
discriminants are $(1,D)$ and, when $D=-4p$, $(-4,p)$. The symbol
$\chi_d$ denotes the quadratic character, with the trivial character
at $d=1$. Odd cusp forms have zero sum by reflection, since inversion
preserves the genus.

For the twist of conductor $q=|d_2|\asymp p$, use
[Blomer and Harcos, Addendum, Theorem 2′](https://www.renyi.hu/~gharcos/hybridbounds_addendum.pdf#page=1)
in the Maaß case at level one, with $s=1/2$ and primitive twisting
character. The bound is
$(pT)^\epsilon O_\epsilon(T^3p^{3/8}+T^{7/2}p^{1/4})$.
For the bounded-conductor twist, its analytic conductor is $O(T^2)$,
so $O_\epsilon(T^{1/2+\epsilon})$ suffices by
[convexity, or Michel and Venkatesh, Theorem 1.1](https://arxiv.org/pdf/0903.3591#page=2).
Use the [Hoffstein–Lockhart bound, Lemma 2.14](https://arxiv.org/pdf/1705.05488#page=13)
for the reciprocal symmetric-square value. For the Dirichlet factors
use [Heath-Brown's hybrid estimate, (1.1)](https://users.renyi.hu/~gharcos/hybridbounds.pdf#page=1)
on the large twist and convexity on the small one, together with
$1/\zeta(1+2it)\ll\log(2+|t|)$, with its limiting value at zero. Thus

$$
 \begin{aligned}
 |\nu_G(f)|&\ll_\epsilon(pT)^\epsilon
       \left(p^{-1/16}T^{7/4}+p^{-1/8}T^2\right),\\
 |\nu_G(E_t)|&\ll_\epsilon(pT)^\epsilon
       p^{-1/16}T^{7/16}.
 \end{aligned}
 \tag{3}
$$

In a dyadic spectral block of size $T\ge1$ there are $O(T^2)$ cusp
forms by [Selberg's Weyl law, (0.1)](https://arxiv.org/pdf/math/0311335#page=2)
and continuous measure $O(T)$. The $\ell^2$ and $L^2$ norms of the
spectral coefficients of $F$ on that block are
$O(\eta(1+\eta T)^{-6})$, by Plancherel applied to $F$ and to
$\Delta^3 F$ for the hyperbolic Laplacian $\Delta$. Their spatial
norms are $O(\eta)$ and $O(\eta^{-5})$ by the support and derivative
bounds. The constant term gives $\mu(F)$. Spectral expansion against a
finite packet is legitimate by smooth compact support and local
Sobolev embedding, or by spectral truncation converging with every
fixed number of Laplacian derivatives in $L^2$. By Cauchy–Schwarz,
the block contribution from (3) is at most

$$
 O_\epsilon\!\left(\eta(1+\eta T)^{-6}(pT)^\epsilon
 \left(p^{-1/16}T^{11/4}+p^{-1/8}T^3\right)\right).
$$

Summing dyadically, with a smaller $\epsilon$ to absorb
$\eta^{-\epsilon}$, proves (2) since $15\delta/4<1/16$ and
$4\delta<1/8$.

The same test bounds hold for the sum of $F$ over the three index-two
neighbors and for two iterations. These are fixed Hecke
correspondences, finite coverings in local orbifold charts and local
hyperbolic isometries on branches. They preserve compact support up
to a fixed enlargement. The area integrals are multiplied by three
or nine respectively by Haar invariance.

## 2. Counting the candidate planes

Let $A=4/\sqrt3$. For each fixed $\kappa>0$, there are
$\gg_\kappa \eta^2 h_F$ distinct types $Y$ supporting the
[planes of the construction](unequal-bdh.md) with

$$
 s=d_Y<d,\quad |d/\sqrt p-A|+|s/\sqrt p-A|<\kappa\eta .
 \tag{4}
$$

To see this, use [the fundamental-discriminant argument](hexagon.md#3-a-check-using-only-fundamental-discriminants).
In the interior of the standard fundamental domain, choose a smooth
nonnegative bump bounded by one, supported in a disk of radius a
small constant times $\kappa\eta$ near a hexagonal corner, with
integral $I\asymp_\kappa\eta^2$. One may place its center on the
interior bisector a few radii from the corner. By shrinking the
constant, the marked vectors of [the plane lemma](hexagon.md) satisfy
(4). Indeed the entries of the normalized reduced Gram matrix and the
norms of the fixed linear combinations used there are smooth in these
coordinates. The inequalities for the marking are strict in the
interior.

For $p\equiv3\bmod4$ multiply the fundamental forms by four.
The full CM packet gives $h_F(I+o(\eta^2))$ weighted visits by (2).
For $p\equiv1\bmod4$, the genus with odd values $3\bmod4$ has
$h_F/2$ members. Summing over the three index-two neighbors gives
$h_F(3I/2+o(\eta^2))$ weighted visits. As in the plane lemma, the
all-even neighbors after division by two inject into the full
fundamental packet and contribute at most $h_F(I+o(\eta^2))$.
The excess survives with bounded multiplicity upon forgetting the
original form and orientation. The vectors of norms below $p$ recover
the plane in $Y$. This proves the lower count.

Conversely, the number of relevant types $Y$ in (1) is
$O(\eta^2 h_F)$. By [the localization estimates (8)–(11)](unequal-sharp.md),
writing $e=d_Y,d=d_X$, we have

$$
 e/\sqrt p=A+O(\eta),\qquad d/\sqrt p=A+O(\eta),
 \qquad z=k/p^{1/4}=R+O(\eta),\qquad |W|/k=1+O(\eta),
 \tag{5}
$$

where $R=(A-A^{-1})^{-1/2}$, $k=r^2$ for a prime $r\nmid d$
and $W^2\equiv-d\bmod4k$. Here $d/(4p^{3/4})=O(p^{-1/4})=o(\eta)$.
The vectors of norms $e,d$ form a basis of the saturated plane in $Y$
of determinant $4p$. Its absolute pairing divided by $d$ is
$\sqrt{ed-4p}/d=1/2+O(\eta)$, so its shape lies within $O(\eta)$ of
the hexagonal point.

The plane's norm polynomial is primitive of discriminant $-16p$
or four times a primitive form of discriminant $-p$. By the
[form–ideal correspondence](hexagon.md#1-the-component-of-the-cm-packet),
its shape comes from a sublattice of index $1,2$ or $4$ in a
fundamental CM lattice. In detail, for a primitive form corresponding
to a proper invertible ideal $I'$ of conductor $f$ in the field $K$,
one has $[\mathcal O_K I':I']=f$ by local principality, and the choice
of norm scale leaves the shape unchanged. Every sublattice of index
four occurs by two index-two steps. A smooth majorant on a disk of
radius $O(\eta)$ around the hexagonal point, with boundedly many
orbifold chart lifts, has integral $O(\eta^2)$. Applying (2) to its
neighbor sums bounds the total visits by $O(\eta^2 h_F)$. Since the
saturated completion is unique, this suffices for the claimed upper
count. There are boundedly many possible marked vectors per type by
packing, using (5) and the first minimum.

## 3. The two remaining small intervals

For either count the multiset of possible $d$ has multiplicity
$p^{o(1)}$ at each $d$. Indeed the pairing with the other basis
vector solves $u^2\equiv-4p\bmod d$ with $|u|=O(d)$, which leaves
$p^{o(1)}$ choices as $\gcd(4p,d)\le4$. Each choice determines the
plane and hence $Y$.

Consider intervals of lengths comparable to $\eta$ around $R$ for
$z=r^2/p^{1/4}$ and just below one for $\lambda=|W|/r^2$. For the
lower bound use the first interval $|z-R|<\kappa\eta$ and the second
$1-\kappa\eta<\lambda<1$. For the upper bound take sufficiently large
fixed multiples of $\eta$ in (5). The number of primes $r$ in such a
$z$ interval is $\asymp\eta p^{1/8}/\log p$. Indeed writing
$x\asymp p^{1/8}$ for the left endpoint of the prime interval, the
length is $\asymp\eta x\gg x^{1-8\delta}$. Use
[Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2),
which gives the prime number theorem for lengths from $x^{17/30+\epsilon}$
to $x^{0.99}$. Longer intervals here can be partitioned into intervals
with lengths between $x^{0.99}/3$ and $x^{0.99}$.

For each of the two possible residues $d=4n+i$ with $i=0,3$,
let $a_n$ denote its multiplicity. Then

$$
 \sum_n a_n^2\le p^{1/2+o(1)}\eta^2.
$$

The [additive large sieve calculation](unequal-bdh.md#2-varying-the-index-at-a-fixed-prime)
applies to this sequence. For each $r$ the indicator of the allowed
classes has mean equal to half the length of the $\lambda$ interval
plus $O(1/r)$ by the parity and root count. In particular its mean is
$\asymp\eta$ and the sum of squares of its Fourier coefficients is
$O(\eta)$. The total nonconstant contribution is bounded by

$$
 \ll \left(\eta\cdot\frac{\eta p^{1/8}}{\log p}\right)^{1/2}
     p^{1/4}\left(\sum_n a_n^2\right)^{1/2}
 \ \le\ p^{9/16+o(1)}\eta^2 .
$$

This is $o(h_F p^{1/8}\eta^4/\log p)$ since $2\delta<1/16$.
The constant terms across both residues have order
$h_F p^{1/8}\eta^4/\log p$ for the lower construction and are at
most of this order in the upper count.

For the lower bound choose $\kappa$ sufficiently small. The normalized
expressions for the two obstructions in
[Section 1 of the construction](unequal-bdh.md#1-the-two-lattices)
are smooth with bounded derivatives at the central parameters.
They both exceed $C-\eta$ in the selected intervals, and the plane
in $X$ is still recovered from its first two independent vectors.
This gives distinct pairs. For the upper bound the marked vector
and the index determine the sublattice of the plane in $Y$ by (9)
of the [upper endpoint proof](unequal-sharp.md). Its saturated
completion is unique up to isometry since $k=r^2$ is a prime power.
This proves (1). The upper endpoint theorem gives positivity of the
eventual gap, and the lower count with $\delta$ arbitrarily close
to $1/60$ gives the stated bound on its size.
