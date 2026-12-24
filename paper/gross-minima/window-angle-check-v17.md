# A check in ordinary correlation coordinates

This verifies [the first correction in (3)](window-angles-v17.md#uniform-error-estimates-and-the-first-correction) by integrating in the ordinary cosines. It uses the same Haar unfolding and determinant slice as the [joint law](window-angles-v17.md#why-this-is-the-lattice-law). It does not use the partial-correlation weights or the column-volume formula.

Fix $n\ge2$, write $m=\binom n2$, $h=\log b^n$, and let $R$ be the Gram matrix of the unit columns of a basis. Put $S=-\tfrac12\log\det R$. In log lengths $y_i=\log\ell_i$ the determinant constraint gives $\sum_i y_i=S$. Eliminating $y_n$ has unit Jacobian. The deficits $\log b-y_i\ge0$ sum to $h-S$, so their volume in the first $n-1$ coordinates is $(h-S)^{n-1}/(n-1)!$ for $0\le S\le h$. The radial factor is $e^{nS}$.

## The angular measure

For independent uniform unit columns, the density in the $m$ upper off-diagonal entries is proportional to $(\det R)^{-1/2}$. To see this, let $R_j$ be the leading $j$-row principal block. Project the $j$th unit column onto an orthonormal frame for the first $j-1$ columns. In those coordinates $v$ the spherical marginal has density proportional to
$(1-\|v\|^2)^{(n-j-1)/2}$ on the unit ball. Passing from $v$ to the $j-1$ inner products has absolute Jacobian $\sqrt{\det R_{j-1}}$, and the Schur complement gives $1-\|v\|^2=\det R_j/\det R_{j-1}$. Multiplication over $j=2,\ldots,n$ cancels every intermediate determinant. The orientation restriction changes only the constant. Including the radial factor gives $(\det R)^{-(n+1)/2}$.

Write $R=I+rA$, where $A$ is symmetric with diagonal zero and its $m$ entries above the diagonal form a unit vector. Use uniform spherical probability for $A$ and absorb the sphere area in the constant. The constraint $S\le h$ forces $r\to0$ uniformly as $h\downarrow0$, by compactness of the closed correlation body and uniqueness of equality at $I$ in Hadamard's inequality.

## Expansion and spherical average

Set $T=\operatorname{tr}(A^3)/6$ and $U=\operatorname{tr}(A^4)/8$. Since $\operatorname{tr} A^2=2$, expansion of the matrix logarithm gives

$$
S=\tfrac12r^2-Tr^3+Ur^4+O_n(r^5).
$$

With $u=\sqrt{2S}$ for $r\ge0$, series inversion gives

$$
r=u+Tu^2+(\tfrac52T^2-U)u^3+O_n(u^4).
$$

Indeed $u=r\sqrt{2S/r^2}$ extends analytically through zero with derivative one. The inverse and its Taylor estimates are uniform for small $u$ by compactness of the sphere. Expanding $r^{m-1}\,dr$ and including the determinant weight yields

$$
e^{(n+1)u^2/2}\left(\frac ru\right)^{m-1}\frac{dr}{du}
=1+(m+1)Tu+
\left[\frac{n+1}{2}+\frac{(m+2)(m+4)}2T^2-(m+2)U\right]u^2+O_n(u^3).
$$

The inverse satisfies $r(-u,-A)=-r(u,A)$, so the spherical average is even and the averaged remainder here is $O_n(u^4)$.

For distinct edge coordinates the spherical moments are
$\mathbb E A_e^4=3/[m(m+2)]$,
$\mathbb E A_e^2A_f^2=1/[m(m+2)]$ and
$\mathbb E A_e^2A_f^2A_g^2=1/[m(m+2)(m+4)]$.
These follow by writing a standard Gaussian vector as its independent radius and direction and dividing by the corresponding radial moments. Each edge with odd multiplicity gives zero by reflection. Thus

$$
\mathbb E T^2=\frac{\binom n3}{m(m+2)(m+4)},\qquad
\mathbb E\operatorname{tr}(A^4)
=\frac{6m+4n\binom{n-1}2}{m(m+2)}=\frac{4n-2}{m+2}.
$$

Here $T$ sums products over unordered triangles, and only identical triangles survive squaring. For the fourth trace there are two closed walks using one edge four times per edge and four walks per unordered pair of incident edges using each twice.

The averaged coefficient of $u^2$ is therefore $(2n+5)/12$. Returning to $S$ gives the probability up to a positive factor independent of $h$ as

$$
\int_0^h S^{m/2-1}(h-S)^{n-1}
\left[1+\frac{2n+5}{6}S+O_n(S^2)\right]\,dS.
$$

Under the leading weight $S/h$ has the beta law with parameters $m/2,n$. Its mean is $(n-1)/(n+3)$. Thus, for a constant $C_n>0$ and $\alpha=n-1+m/2$,

$$
\Pr(\lambda_n\le b)=C_n h^\alpha
\left[1+\frac{(n-1)(2n+5)}{6(n+3)}h+O_n(h^2)\right].
$$

## Dimension three

Now $T=A_{12}A_{13}A_{23}$, $\mathbb E T^2=1/105$ and $U=1/4$. The averaged angular coefficient is $11/12$ in $u^2$, hence $11/6$ in $S$. Since the leading mean of $S$ is $h/3$, the relative coefficient is $11/18$ in $h$. For $z=b^3-1$ we have $h=\log(1+z)$ and $\alpha=7/2$. The change of variable contributes $-7/4$ from $h^{7/2}$, giving

$$
\Pr(\lambda_3\le b)=C_3 z^{7/2}
\left[1-\frac{41}{36}z+O(z^2)\right],
\qquad \frac{11}{18}-\frac74=-\frac{41}{36}.
$$
