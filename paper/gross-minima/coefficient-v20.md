# The exact diagonal at and around the critical exponent

Use the [box and Fourier coefficients](diagonal-v20.md#1-parameters-and-coefficients)
with a fixed bounded rectangular box $\Omega$, vector parity
$\epsilon\in(\mathbb Z/2)^2$ and smooth compactly supported, possibly
complex, $\phi$. Write $\mathcal W$ for the eight signed permutation
matrices of size two. Define $\sigma_S$ on the three real block coordinates
by conjugation $C\mapsto SCS^t$. It either swaps the first two coordinates
or keeps them, and multiplies the third by $1$ or $-1$. Put
$$
 \mathcal K(\Omega,\epsilon,\phi)=
 \frac{1}{28\zeta(3)}
 \sum_{\substack{S\in\mathcal W\\ S\epsilon=\epsilon\bmod 2}}
 |\Omega\cap \sigma_S^{-1}\Omega|
 \int_{\mathbb R^2}\phi(z)\overline{\phi(Sz)}\,dz .
$$

**Corollary.** Fix $1/2<\beta=3\alpha<1$ and take the cutoff
$Q=U^2 H^\tau$ with $0<\tau<\min(1/3,\beta/(6(1-\beta)))$.
For some $\delta>0$ the diagonal energy of the retained fractions is
$$
 E_I=\sum_D\sum_{\substack{d\mid D\\d>Q}}\sum_{j\bmod d}^{*}
           |A_D(j/d)|^2
      = Th\big(\mathcal K(\Omega,\epsilon,\phi)+O(R^{-\delta})\big).
 \tag{D}
$$
No invariance of the box, parity or test under signed permutations is required.

**Proof.** In [the equal-minor theorem, (4)](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal),
replace the union of graphs by a sum over $S$. For $a\ne b$ and $u\ne0$,
the stabilizer of $C$ is precisely $\{I,-I\}$. Its nonidentity element
fixes only $v=0$. At most $O(HU)$ blocks have $a=b$. The cost of
multiple counting is therefore
$$
 O\big((T+HU\cdot U^2)/R^2\big)
   = O\big(Th(U^{-2}+H^{-1})\big).
$$
A graph contributes only if both parities agree. The two box conditions
are exactly membership in $\Omega\cap\sigma_S^{-1}\Omega$, again a box.
Apply the [primitive block count and vector Riemann sum](diagonal-v20.md#3-the-constant-and-very-small-denominators)
to this intersection and the function $\phi(z)\overline{\phi(Sz)}$.
The block factor is $T/(7\zeta(3))$ per unit volume. The prescribed
vector parity contributes $U^2/4$, and $1/D=R^{-2}(1+O(h))$.
For a degenerate intersection the same boundary cell estimate applies.
Summing gives (D). The proof applies to an additive error even if
$\mathcal K$ vanishes.

Equivalently, with $f(\omega,z,e)=1_\Omega(\omega)\phi(z)1_{e=\epsilon}$
and counting measure in the parity coordinate, $28\zeta(3)\mathcal K$
is eight times the squared norm of the group average of $f$. Indeed,
the operators given by simultaneous action on the three coordinates
are unitary, and the group average is a self-adjoint projection.

## Checks on normalization

* If the box lies in $a<b,\ u>0$, only $I,-I$ contribute. Then
  $\mathcal K=|\Omega|\int|\phi(z)+\phi(-z)|^2\,dz/(56\zeta(3))$.
  In particular an odd test has zero diagonal. A real test supported
  away from its negative has only the identity contribution.
* At $\alpha=2/7$, $Th=R^3h^{7/2}=2$ in the local normalization.
  Thus $E_I/(Th)^2\longrightarrow\mathcal K/2$. The integer
  mean square $(8N)^{-1}\sum_n w(n-n_0)|G(n)|^2/(Th)^2$ also contains
  $\mathcal C_I/(Th)^2$. It cannot be read off from (D).
  See the [localized variance lower bound](endpoint-v20.md).
* For $1/6<\alpha<2/7$ the ratio is
  $(\mathcal K+O(R^{-\delta}))/(Th)$ and tends to zero. The
  [distinct-minor sum](diagonal-v20.md#6-what-remains) is the remaining
  term in this route to the prime theorem.

## A direct calculation for one block

There is a useful alternative explanation for why almost every
single block has few coincidences besides $v'=\pm v$. For $r\mid D$
let $\Lambda_r=\{z:r\mid\operatorname{adj}(C)z\}$ and write
$L^*(r)$ for its nonzero points of sup norm at most $V\asymp U$,
with $V$ large enough to contain sums and differences. This is
the kernel used in the [square-collision bound](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction).
In fact a unit value of the form gives a linear coordinate whose
vanishing is equivalent to the two divisibilities, by the rank-one
adjugate identity modulo $r$.

For $rs=D$, $J(x,y)=(-y,x)$, the map $J\operatorname{adj}(C)/r$
takes $\Lambda_r$ bijectively onto $\Lambda_s$, with inverse
$-J\operatorname{adj}(C)/s$. If $r\le s$ and $\ell,\ell'$ are the
two first minima in the sup norm, this gives $\ell'\gg R\ell/r$. Slicing parallel
to a shortest vector gives $L^*(r)\ll V^2/r+V/\ell$, with the
corresponding bound for $s$. More explicitly, if the minimum
exceeds $V$ the count is zero. Otherwise the determinants with
that vector are multiples of $r$ of size at most $2V\ell$, and
points in one slice are separated by $\ell$ in the larger coordinate.
Thus
$$
 L^*(r)L^*(s)\ll V^4/R^2+V^3/R+V^2r/(R\ell^2).
$$
Choose $K=R^\nu$ with $0<\nu<\beta/6$. The last term saves a power
unless $r>R/K,\ \ell<K$. For a shortest vector $(x,y)$ in this case
$$
 r\mid u(y^2-x^2)+(a-b)xy,\qquad (U+H)K^2=o(R/K).
$$
Hence this integer is zero. Either $a=b$ or $|u|\ll HK^2$.
These conditions leave $O(T/H+H^3K^2)$ exceptional blocks.
On them use the general bound $R^{o(1)}U^2$ per block. Elsewhere
sum the product estimate over $rs=D$, since both $v-v'$ and
$v+v'$ are nonzero in any remaining collision. The total is
$O(TU^2R^{-\delta})$ for some $\delta>0$, even for $0<\beta<1$.
Different blocks of a common minor require the four-dimensional
argument for (D).

[ShortSliceTwin](../../lean/GrossCrossings/Directional/ShortSliceTwin.lean)
proves the explicit product bound from actual point counts.
[DiagonalEigen](../../lean/GrossCrossings/Directional/DiagonalEigen.lean)
proves the zero test and the finite bound for exceptional blocks.
The power savings and (D) are paper arguments.
[The integer check](check_twins_v20.py) includes $D=63$, where a collision
requires the split $3\cdot21$ with noncoprime factors.
