# Lengths and angles when all directions first fit

Fix $n\ge2$. Choose a covolume-one lattice in $\mathbb R^n$ with Haar probability. Condition on its **last successive length** $\lambda_n$ being at most $b$, where

$$
1<b^n<2/\sqrt3,\qquad h=\log b^n,\qquad m=\binom n2 .
$$

By the [short-direction lemma](window-geometry-v17.md), the ball contains exactly $n$ unoriented lattice directions. Their primitive generators form a basis. Give the lines a uniform random order and choose a fair sign on each, independently of the lattice. Write $v_i$ for the resulting basis, $\ell_i=|v_i|$, $\theta_{ij}$ for the angle between $v_i$ and $v_j$, and

$$
x_i=\log(b/\ell_i)/h,\qquad z_{ij}=\cos\theta_{ij}/\sqrt{2h}\quad(i<j).
$$

## The joint law

As $h\downarrow0$, $(x,z)$ converges in law to $(X,W)$ as follows. Draw $(X_1,\ldots,X_{n-1},W)$ uniformly by ordinary Lebesgue volume on

$$
D=\{(x',w)\in\mathbb R^{n-1}\times\mathbb R^m:
   x_i\ge0,\quad \textstyle\sum_{i<n}x_i+\sum_{i<j} w_{ij}^2\le1\}.
$$

Set $X_n=1-\sum_{i<n}X_i-\sum_{i<j}W_{ij}^2$. Thus $(X_1,\ldots,X_n,(W_{ij}^2)_{i<j})$ is Dirichlet with $n$ parameters equal to $1$ and $m$ parameters equal to $1/2$. The angular signs are independent fair signs, independent of this vector. For instance

$$
\mathbb E X_i=\frac{2}{2n+m},\qquad
\mathbb E W_{ij}^2=\frac{1}{2n+m}.
$$

Indeed the substitution $w\mapsto w^2$ contributes a factor proportional to $s^{-1/2}$ per squared coordinate. The angular density alone is proportional to $(1-\|w\|^2)^{n-1}$ on the unit ball, by integration over the simplex in $x'$. To sort by increasing length, sort the $X_i$ in decreasing order and permute the angles by the same permutation. The limiting distribution gives zero mass to ties, so the sorting assertion follows from the continuous mapping theorem.

For bounded Lipschitz tests of $(x,z)$ with the sup norm the error is $O_n(\sqrt h)$. For tests of the lengths alone the rescaled law converges in total variation at rate $O_n(h)$. An exact description on the whole interval above proves both assertions.

## An exact change of angular coordinates

Perform Gram–Schmidt on $u_j=v_j/\ell_j$, obtaining unit vectors $e_j$ with positive diagonal coefficients. For $i<j$ define the partial correlation

$$
a_{ij}=\frac{\langle u_j,e_i\rangle}
{\sqrt{1-\sum_{k<i}\langle u_j,e_k\rangle^2}},
\qquad
w_{ij}=\operatorname{sgn}(a_{ij})
  \sqrt{\frac{-\log(1-a_{ij}^2)}{2h}}.
$$

Define $\psi(t)=\sqrt{(1-e^{-2t})/(2t)}$ for $t>0$ and $\psi(0)=1$. Then

$$
a_{ij}=\sqrt{2h}\,\psi(hw_{ij}^2)w_{ij},\qquad
|\det(v_1,\ldots,v_n)|=
\Big(\prod_j \ell_j\Big)\prod_{i<j}\sqrt{1-a_{ij}^2}.
$$

The second identity follows by multiplying the diagonal coefficients. Taking logarithms gives $\sum_i x_i+\sum_{i<j}w_{ij}^2=1$ **exactly**. Each coordinate of $x$ is nonnegative. Conversely, given $(x',w)\in D$, recover $x_n$ by subtraction. The lengths $be^{-hx_i}$ and the partial correlations above construct a triangular basis of determinant one with all columns of length at most $b$.

Write $\nu$ for uniform probability on $D$. At each allowed $h$ the conditional law of $(x',w)$ has density with respect to $\nu$ equal to

$$
\frac{Q_h(w)}{\int_D Q_h\,d\nu},\qquad
Q_h(w)=\prod_{1\le i<j\le n}
\frac{\exp(i h w_{ij}^2)}{\psi(h w_{ij}^2)}.                     \tag{1}
$$

Here $i$ is the **integer row index**, starting at one.

### Why this is the lattice law

Unfold the count of positively oriented ordered bases. On the conditioning event every lattice has the same number $2^{n-1}n!$ of such bases in the ball, and outside it the count is zero. The integral over lattices of the sum over bases is the group integral over $\mathrm{SL}_n(\mathbb R)$ divided by the volume of its integer quotient. This follows by translating a fundamental domain by $\mathrm{SL}_n(\mathbb Z)$ and using Haar invariance. To include negative orientations one can reflect the ambient space, which preserves the lattice law and leaves the Gram matrix unchanged.

Use the determinant-one slice of ambient matrix Lebesgue measure, as in [Forrester, §2.2](https://arxiv.org/pdf/1604.07462#page=5). More explicitly, on positive-determinant matrices disintegrate by $s=\log\det$. The slice at $s=0$ is Haar up to a constant. Indeed both left and right determinant-one actions preserve Lebesgue measure and $s$, and the slice densities vary continuously on compactly supported continuous tests by rescaling. In column polar coordinates $y_j=\log\ell_j$ the radial volume element is proportional to $\exp(n\sum_j y_j)\prod_j dy_j$. The angular elements are product spherical measure, restricted to positive orientation.

For a fixed previous orthonormal frame, the first coordinate of a uniform point on the sphere in $\mathbb R^{n-i+1}$ has density proportional to $(1-a^2)^{(n-i-2)/2}$. Conditional on that coordinate the residual unit vector is uniform in one dimension less, by rotation invariance. Iterating over $i$ and then $j$ gives joint density proportional to

$$
\prod_{i<j}(1-a_{ij}^2)^{(n-i-2)/2}\,da_{ij}.
$$

The final residual sign fixes the orientation and has no effect on these coordinates. Compare the Jacobians and determinant factorizations in [Forrester–Zhang, §3, (3.1)–(3.4)](https://arxiv.org/pdf/1812.07685#page=8).

Now $s=\sum_j y_j+\tfrac12\sum_{i<j}\log(1-a_{ij}^2)$. Replacing $y_n$ by $s$ has Jacobian one. At $s=0$, the radial exponential multiplies the spherical density by $\prod_{i<j}(1-a_{ij}^2)^{-n/2}$. The exponent for each $a_{ij}$ is now $-(i+2)/2$. The remaining substitutions give $h^{n-1}$ from $y_1,\dots,y_{n-1}$ and

$$
\frac{da_{ij}}{dw_{ij}}=\sqrt{2h}\,
\frac{\exp(-2h w_{ij}^2)}{\psi(h w_{ij}^2)}
$$

including the continuous derivative at zero. This proves (1), with an overall volume factor proportional to $h^{n-1}(2h)^{m/2}$. The constant of proportionality is independent of $h$. The domain has nonempty interior, so conditioning is legitimate.

## Uniform error estimates and the first correction

The elementary exponential inequalities $e^{-t}\le\psi(t)\le1$ for $t\ge0$ follow from $1+s\le e^s$ at $s=\pm2t$. Hence on $D$

$$
1\le Q_h(w)\le \exp\left(h\sum_{i<j}(i+1)w_{ij}^2\right)\le e^{nh}.
$$

Consequently the normalized relative density differs from $1$ by at most $e^{nh}-1$. This also bounds the error on any event of the transformed coordinates.

To recover ordinary angles, put $S_{ij}=\sum_{k<i}w_{kj}^2$ for $i\le j$ and $B_{ij}=e^{-hS_{ij}}\psi(hw_{ij}^2)w_{ij}$ for $i<j$. The components of $u_j$ along $e_i$ are $\sqrt{2h}B_{ij}$ for $i<j$ and $e^{-hS_{jj}}$ on the diagonal. Thus

$$
z_{ij}= e^{-hS_{ii}}B_{ij}+\sqrt{2h}\sum_{k<i}B_{ki}B_{kj}.
$$

The multiplier of $w_{ij}$ in the first term lies between $e^{-h}$ and $1$ because $S_{ii}+S_{ij}+w_{ij}^2\le1$. The absolute sum of cross products is at most $1/2$ by $2|uv|\le u^2+v^2$ and $\sum w_{ij}^2\le1$. This gives the deterministic bound

$$
\|z-w\|_\infty\le h+\sqrt{2h}/2.                                  \tag{2}
$$

For any bounded Lipschitz test $f$, the error in its expectation is at most
$\|f\|_\infty(e^{nh}-1)+\mathrm{Lip}(f)(h+\sqrt{2h}/2)$. The total variation estimate concerns the transformed coordinates and their projections. The full ordinary-angle statement is weak convergence.

The same density gives a second term for the [last-minimum probability](window-density-v17.md). Set $\alpha=n-1+m/2$ and let $C_n$ be its leading constant. Uniformly on $D$, $\psi(t)=1-t/2+O(t^2)$ at zero gives $Q_h=1+h\sum_{i<j}(i+1/2)w_{ij}^2+O_n(h^2)$. Using the Dirichlet mean above and $\sum_{i<j}(i+1/2)=n(n-1)(2n+5)/12$, we obtain

$$
\Pr(\lambda_n\le b)
=C_n h^\alpha
\left(1+\frac{(n-1)(2n+5)}{6(n+3)}\,h+O_n(h^2)\right),
\qquad h=\log b^n.                                                 \tag{3}
$$

Changing the expansion parameter from $h$ to $b^n-1$ subtracts $\alpha/2$ from the coefficient in (3).

## An independent check using column volumes

Set $U_j=x_j+\sum_{i<j}w_{ij}^2$. Under $\nu$, $U$ has the Dirichlet law with parameters $(j+1)/2$. Indeed the substitution from $x'$ to $U'$ has Jacobian one, and at fixed $U$ the columns $w_{\cdot j}$ are independent uniform points of $(j-1)$-balls with squared radii $U_j$.

For one column, abbreviate $w_i=w_{ij}$ and set
$$
T_i=w_i\psi(hw_i^2)\exp\left(h\sum_{k=i}^{j-1} w_k^2\right).
$$
This triangular map has positive diagonal derivatives
$\exp(h\sum_{k\ge i}w_k^2)/\psi(hw_i^2)$, by differentiating the signed square root of $(e^{2hw_i^2}-1)/(2h)$ and multiplying by the factor for $k>i$. Its Jacobian is precisely the $j$th column of the product (1). It is invertible by back substitution on all of $\mathbb R^{j-1}$. Telescoping gives
$$
\sum_{i<j}T_i^2=\frac{\exp(2h\sum_{i<j}w_i^2)-1}{2h}.
$$
Consequently averaging $Q_h$ at fixed $U$ gives the product of ball-volume ratios
$$
\mathbb E_\nu[Q_h\mid U]
=\prod_{j=1}^n
\left(\frac{e^{2hU_j}-1}{2hU_j}\right)^{(j-1)/2},
$$
with factors extended at zero. This recovers the full [determinant-density formula](window-density-v17.md), including the coefficient in (3).

## Lean verification

The namespace is **GrossCrossings.Directional.WindowAngle**. The integral identities use the Bochner integral convention. For conditional probability, tests are bounded and the support is compact inside the angular cube for each fixed $h>0$.

| File | What is proved |
|---|---|
| [WindowAngle](../../lean/GrossCrossings/Directional/WindowAngle.lean) | The scalar identity for $\psi$, the bounds $1\le Q_h\le e^{nh}$, and convergence of the weight. |
| [WindowAngleJacobian](../../lean/GrossCrossings/Directional/WindowAngleJacobian.lean) | The signed correlation is a strictly increasing bijection onto $(-1,1)$ with the stated derivative, including at zero. Its one-dimensional substitution produces the factor in (1). |
| [WindowAngleProduct](../../lean/GrossCrossings/Directional/WindowAngleProduct.lean) | The change of variables on the full angular cube for arbitrary coupled tests. At fixed nonnegative $x'$, the last deficit and radius constraint transform exactly into the ones on $D$. |
| [WindowAngleFrame](../../lean/GrossCrossings/Directional/WindowAngleFrame.lean) | The explicit triangular matrix has determinant one for coordinates with total energy one. Its columns have the prescribed lengths and normalized pairwise inner products. |
| [WindowAngleLimit](../../lean/GrossCrossings/Directional/WindowAngleLimit.lean) | Compactness and positive volume of $D$. Theorem **joint** proves convergence of normalized integrals of every bounded continuous test for the displayed observation and density on $D$. |
| [WindowAngleError](../../lean/GrossCrossings/Directional/WindowAngleError.lean) | The uniform coordinate estimate (2), including control of all cross terms. |
| [WindowAngleRate](../../lean/GrossCrossings/Directional/WindowAngleRate.lean) | Theorem **joint_error** proves the quantitative bounded Lipschitz estimate with both normalizing integrals. |
| [WindowAngleMeasure](../../lean/GrossCrossings/Directional/WindowAngleMeasure.lean) | Theorem **weak_chart** gives weak convergence of the normalized probability measures on the explicit chart. |

The [ordinary-correlation calculation](window-angle-check-v17.md)
checks the relative correction by a separate spherical average.

The Haar unfolding and disintegration, the passage from arbitrary sampled bases to the adapted orthonormal frame, the Dirichlet interpretation, sorting and the next coefficient (3) still rely on the paper proof. In particular the formal theorems on the transformed integrals do not by themselves identify these integrals with the original lattice law.

## Scope

[Södergren](https://arxiv.org/abs/1012.3376) studies a fixed number of shortest vectors with dimension tending to infinity. Here dimension stays fixed and the ball containing an independent basis shrinks to the determinant threshold. The partial correlations and determinant slice are classical. The conditioning, the fixed domain and the resulting joint law are what the argument above addresses.
