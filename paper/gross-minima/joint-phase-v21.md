# Moving partners and the fourth moment of the dual norms

For distinct leading minors, the part of the high-frequency sum from
blocks sharing a diagonal entry saves a power for $\beta<2/3$.
If both entries match, the range is $\beta<3/4$. These bounds improve
the respective $3/5$ and $5/7$ in the
[earlier restricted-pair estimate](shared-v20.md). They are unconditional.
The proof uses the [fourth moment on a sublattice](dual-energy-v21.md)
before summing the harmonics that detect a nearby partner.

## 1. Statement

Use the [primitive box and coefficients](diagonal-v20.md#1-parameters-and-coefficients),
with $0<\beta<1$, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$,
$T=H^2 U$, $N=RU^2$ and $\Delta=1/(8N)$. A block
$C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$
has $a,b=R+O(H)$ even, $u=O(U)$ odd and $\gcd(a,b,u)=1$.
Write $D=ab-u^2=R^2+O(U^2)$ and $E=\det C'$ for a partner.
Fix a parity for the vector $v$ and a smooth compactly supported test
$\phi$. With $e_d(t)=\exp(2\pi i t/d)$ the coefficient is
$$
 A_C(j/d)=D^{-1}\sum_{v\ \text{of the fixed parity}}
 \phi(v/U)e_d(j\overline 2\, v^t(\operatorname{adj}C)v).
$$
Keep the reduced labels $\theta=j/d\in[0,1)$ with $d\mid D$ and
$d>U^2H^\tau$ for fixed $\tau>0$. Denote this set by $\mathcal L_C$.
Throughout, $\lesssim$ allows a factor $R^{o(1)}$.

**Theorem.** Let $\mathcal P$ be any symmetric relation on these blocks
with $D\ne E$. For each $C$ allow at most $K\ge1$ ordered pairs of
diagonal entries among its partners. There is no restriction on the
number of times an eligible minor may occur. Then
$$
 \sum_{(C,C')\in\mathcal P}
 \ \sum_{\substack{\theta\in\mathcal L_C,\ \theta'\in\mathcal L_{C'}\\
                    \|\theta-\theta'\|\le\Delta}}
   |A_C(\theta) A_{C'}(\theta')|
 \lesssim Th\left(\frac{KU}{H}
      +\sqrt{(KU+K^2)(H^{-1}+h)}\right). \tag{J1}
$$
Here $\|\cdot\|$ on the circle is distance to zero. In particular (J1)
bounds the corresponding part of the
[actual triangular sum (8)](diagonal-v20.md#6-what-remains)
for every integer centre. It includes proper divisors, arbitrary square
parts and shared factors of the two denominators.

Since $K\ge1$, $U\gg1$, $U/H\to\infty$ and $h=o(1)$, the right side
divided by $(Th)^2$ is
$$
 \lesssim K\left(R^{-3+4\beta}+R^{-5/2+11\beta/4}\right).
 \tag{J2}
$$
Indeed the square-root term in (J1) is
$O(K(U/H+\sqrt{Uh}))$. For $\beta\ge2/5$ the first power in (J2)
dominates.

| Permitted partners | Upper bound for $K$ | Power saving for $\beta=3\alpha$ | Exponent in (J2) at $\beta=6/7$ |
|---|---|---|---|
| Both diagonal entries match up to order | $2$ | $\beta<3/4$ | $3/7$ |
| At least one diagonal entry matches | $O(H)$ | $\beta<2/3$ | $4/7$ |
| All distinct minors | $O(H^2)$ | $\beta<1/2$ | $5/7$ |

Thus the shared-entry exponent drops from $9/14$ to $4/7$ at the
critical scale, a gain of $1/14$. These are exponents of upper bounds.
The [single-gap hypothesis calculation](cross-v20.md#5-conditional-estimate-for-separated-frequencies)
also has the formal power $9/14$ when extrapolated to $6/7$.
Its proven conditional range ends earlier. No estimate here improves
that extrapolation for unrestricted partners.

## 2. Centered partner count

Fix $C$, a retained $d\mid D$ and the whole set $\Pi$ of partners of
$C$ in the relation. Write $n(E)$ for the number of these partners
of determinant $E$. We have
$$
 |\Pi|\ll KU,\qquad \sum_E n(E)^2\lesssim KU+K^2. \tag{J3}
$$
Indeed for equal products of the partner diagonals the other diagonal
pair is determined up to a divisor bound and $u'$ up to sign.
For different products, fixing their two ordered diagonal pairs
fixes a nonzero difference of two squares, again at divisor cost.

For $Y=\lfloor c_0 H\rfloor$ with $c_0>0$ sufficiently small define
$$
 B_j=\frac1{Y^2}\sum_{C'\in\Pi}
 \left|\sum_{l=0}^{Y-1} e_d(jl(E-D))\right|^2 .
$$
There is at most one neighboring label in a fixed partner block,
since $2E\Delta=o(1)$. Its presence implies
$\|(E-D)j/d\|=\|Ej/d\|\le E\Delta\ll1/H$. All phases then lie in a
fixed small arc about $1$. The number of neighbors of $j/d$ is
therefore $O(B_j)$.

We claim the following bound for the deviation from the constant term
of the Fejér expansion:
$$
 \sum_{j\bmod d}^{*}|A_C(j/d)|^2
  \left|B_j-\frac{|\Pi|}{Y}\right|
 \lesssim h\sqrt{(KU+K^2)(H^{-1}+h)}. \tag{J4}
$$
The star restricts to units. The constant term here refers to the
formal harmonic of order zero. It need not be the exact mean on a
finite grid, where some nonzero frequencies may also vanish modulo $d$.

For $0\le t<Y$ put
$$
 Z_t(j)=\sum_{C'\in\Pi}\sum_{m=1}^t e_d(jm(E-D)).
$$
Expanding the geometric square gives
$B_j-|\Pi|/Y=(2/Y^2)\operatorname{Re}\sum_{t<Y} Z_t(j)$.
The frequency $m(E-D)$ retains the diagonal product and the sign of the
difference until **after** the sum over partners.

Each integer $z=m(E-D)$ is nonzero and $|z|\ll YU^2$. Its multiplicity
is $\sum_{m\mid |z|,\,1\le m\le t}n(D+z/m)$. Cauchy over the divisors
and then (J3) bound the sum of squared multiplicities by
$\lesssim Y(KU+K^2)$. Each residue modulo $d$ contains
$O(1+YU^2/d)$ such integers. A second Cauchy inequality and orthogonality
give
$$
 \sum_{j\bmod d}|Z_t(j)|^2
 \lesssim d(1+YU^2/d)Y(KU+K^2). \tag{J5}
$$
This is where the exclusion $D=E$ matters.

Now put $k=D/d$. By [the dual energy bound (2)](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator),
$\sum_j^* |A_C(j/d)|^4\lesssim h^2/(dk)$. Hence (J5) gives
$$
 \sum_j^* |A_C(j/d)|^2 |Z_t(j)|
 \lesssim h\sqrt{Y(KU+K^2)(1/k+YU^2/D)} .
$$
Summing the $Y$ prefixes with coefficient $2/Y^2$ proves (J4), since
$U^2/D\asymp h$. The factor $1/k$ in the fourth moment is what offsets
the extra residue collisions at proper divisors.

Finally $\sum_j^* |A_C(j/d)|^2\lesssim h$ by Cauchy and the same fourth
moment. Thus the constant term costs $\lesssim h KU/H$ per block and
divisor. Bound twice each coefficient product by the sum of the two
squares. Symmetry lets us charge each square its own neighbors.
There are $O(T)$ blocks and $R^{o(1)}$ divisors per block, proving (J1).

## 3. Limits and verification

For $K\asymp H^2$ and $\beta=6/7$, the contribution of (J4) after
normalization has exponent $5/14$. The constant term still costs
$R^{5/7+o(1)}$. Centering the Fejér majorant cannot by itself remove
that term from an upper bound for the original sum. In particular
(J1) does not establish the full Haar asymptotic in a new range.
The [shared-entry lower bound](mixed-v20.md#2-an-unweighted-lower-bound)
concerns squared positive pair contributions and is consistent with (J1).

For comparison, [Baier, Corrigan, Lynch and Zhao](https://arxiv.org/abs/2611.38704v2)
study a large sieve for values of a fixed one-variable polynomial.
Here the partner polynomials have moving constant terms, and (J4)
uses the fourth moment of a particular coefficient family.
[Shparlinski and Xiao](https://arxiv.org/abs/2601.10113) treat shifted
bilinear sums of Salié sums at a prime modulus. The two finite averages
used here are over units and over all residues of the same possibly
composite divisor. Neither comparison establishes priority.

[JointPhase.lean](../../lean/GrossCrossings/Directional/JointPhase.lean)
checks the geometric-square expansion, the centered inequality,
the finite orthogonality and Cauchy step for every prefix, their
aggregation under a supplied majorant, the symmetric charging inequality
and the two restricted exponent ranges. The arithmetic collision counts,
the passage from the arc condition to the majorant and the analytic
estimates in this note are paper arguments.
