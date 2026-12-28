# An explicit upper bound for the first arrival at the critical scale

For a prime $p$ let $h_p$ be the minimum of $3\log\lambda_3$ over
geometric supersingular classes in characteristic $p$. Here $\lambda_3$
is the third successive length of the Gross lattice after dividing lengths
by $(2p)^{1/3}$. Write $\kappa=64\sqrt2\,\pi/(105\zeta(3))$.

**Proposition.** For every fixed $t>0$,
$$
 \#\{P<p\le 2P:\ h_p\le t p^{-2/7}\}
 \le \frac{P}{\log P}
 \left(\frac{42}{24}\kappa t^{7/2}
       +O_t\left(\frac{\log\log P}{\log P}\right)\right).
 \tag{1}
$$
Thus the upper limit of the proportion among these primes is at most
$\min(1,(42/24)\kappa t^{7/2})$ by the prime number theorem. At $t=1/2$
the second entry is about $0.34847$. This makes the coefficient in the
[earlier order-of-magnitude bound](first-arrival-v19.md) explicit at the
critical scale. It gives no improvement over 1 at $t=1$.

The proof is a first-moment estimate directly over primes. It requires
neither equidistribution of primes in the progressions below nor a
variance estimate. In particular it does not transfer the
[integer variance bound](endpoint-v20.md) to primes.

## 1. A witness produces 24 matrices

Put $s=t p^{-2/7}$ and $r=(2p)^{1/3}$. A witness supplies three
independent vectors of unnormalized lengths at most $r e^{s/3}$.
Their volume is at most $2p e^s<4p$ for large $p$. The Gross lattice
has covolume $2p$, so the vectors form a basis. For their norm Gram
matrix $G$, the [even Clifford correspondence](../fundamental-cm/draft.md)
gives a positive definite integral symmetric matrix
$$
 M=2pG^{-1}=\begin{pmatrix}a&u&x\\u&b&y\\x&y&\ell\end{pmatrix},
 \qquad \det M=2p,\qquad G=\operatorname{adj}M
$$
with even diagonal. We use only this direction of the correspondence.

For sufficiently large $p$ all diagonal entries of $G$ are in $(0,p/2)$.
Every principal two-by-two minor of $G$ is divisible by $p$ since
$\operatorname{adj}G=2pM$. An off-diagonal zero would make the product
of two diagonals divisible by $p$. Two equal diagonals $d$ with mutual
entry $z$ would give $p\mid(d-z)(d+z)$, whereas $|z|<d$ by strict
positivity and $2d<p$. Thus the diagonals are distinct and all
off-diagonals are nonzero. Only $\pm I$ stabilize $G$ among signed
permutations, and the same holds for $M$. The orbit has size $48/2=24$.
This excludes exceptional stabilizers for every witness once $P$ is
large in terms of $t$. One such orbit per successful prime suffices.
There is no need to count how many classes give a type.

Count all positive definite matrices of this form satisfying
$G_{ii}\le r^2 e^{2s/3}$. At least one off-diagonal is odd since otherwise
$8\mid\det M$. By permutation symmetry the count equals the sum over
$u$ odd with weight $3/(1+1_{x\ {\rm odd}}+1_{y\ {\rm odd}})$, as in
[the parity calculation](return-haar-v19.md#5-parity-bases-and-classes).
The weights for the four parity patterns of $(x,y)$ sum to 7. We apply
this identity **before** enlarging the region to boxes.

## 2. An outer cover with controlled error

Set $L=\log P$ and split $(P,2P]$ into $J=\lceil P^{2/7}L\rceil$
equal half-open intervals $I=(A,A+Y]$, so $Y=P/J\asymp P^{5/7}/L$.
On each use the scales
$$
 R=(2A)^{1/3},\quad h=tA^{-2/7},\quad H=Rh,\quad U=R\sqrt h,
 \quad T=H^2 U,\qquad Th=2t^{7/2}.
$$
Uniformly $H\asymp_t P^{1/21}$ and $U\asymp_t P^{4/21}$. Use the
coordinates
$$
 (\alpha,\beta,X,V,W)=((a-R)/H,(b-R)/H,u/U,x/U,y/U).
$$

Here are details of the [window expansion](return-haar-v19.md#4-which-matrices-are-in-the-window).
The matrix $G/r^2$ has determinant one and diagonal bounded by $e^{2s/3}$.
Hadamard's inequality gives diagonal entries $1+O(s)$, and bounding
the determinant by a principal two-by-two minor times the remaining
diagonal gives off-diagonals $O(\sqrt s)$. The inverse $M/r$ obeys the
same bounds by cofactors. First take coordinates centered at $r$ with
widths $rs,r\sqrt s$, using primes on the coordinate names. Expanding
$\det(M/r)=1$ gives
$$
 \ell/r=1+s(-\alpha'-\beta'+X'^2+V'^2+W'^2)+O(s^{3/2}).
$$
Since $r/R=1+O_t(h/L)$ and $s/h=1+O_t(h/L)$, the primed and unprimed
coordinates differ by $O_t(1/L)$. Expanding the three cofactors gives
the following inequalities up to additive errors $O_t(\sqrt s+1/L)$:
$$
 \alpha\ge X^2+V^2-2/3,\quad
 \beta\ge X^2+W^2-2/3,\quad
 \alpha+\beta\le X^2+2/3.
$$
The exact limiting region has volume
$$
 \mathcal V=\int_{\|w\|\le\sqrt2}\frac{(2-\|w\|^2)^2}{2}\,dw
       =\frac{128\sqrt2\,\pi}{105},\qquad w=(X,V,W).
$$
Indeed the section in $(\alpha,\beta)$ is a right triangle when nonempty.
In a fixed bounded box containing the coordinates, take every grid cell
of side $1/L$ meeting the enlarged inequalities. There are $O_t(L^5)$
cells $\Omega\times S$ with $\Omega$ a three-box and $S$ a rectangle.
Their total volume is at most $\mathcal V+O_t(1/L)$: the defining
functions are Lipschitz on this box and each boundary strip has volume
$O_t(1/L)$ by integrating in $\alpha$ or $\beta$. The cells can be taken
half-open. All subsequent errors are absolute and uniform over the cells.

## 3. Unit residues in a rectangle

Fix a cell and a parity for $v=(x,y)$. Write
$C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$,
$D=ab-u^2=R^2(1+O_t(h))$ and $Q(v)=v^t(\operatorname{adj}C)v$.
For the chosen blocks $a,b$ are even and $u$ odd. The content of $C$
divides $\det M=2p$ by expansion, and $0<|u|<p$, so the content is one.
The number of such primitive blocks with coordinates in $\Omega$ is
$$
 T\left(\frac{|\Omega|}{7\zeta(3)}+O_t(H^{-1})\right).
 \tag{2}
$$
Indeed for odd $d\ll_t U$ dividing all three entries the main term is
$T|\Omega|/(8d^3)$ and the error is $O_t(HU/d^2+U/d+1)$ by counting
one residue class modulo $2d$ on each axis. Möbius inversion up to a
fixed multiple of $U$ suffices because $u\ne0$. The sum of errors is
$O_t(HU+U\log U)$ and extending the main series costs $O_t(T/U^2)$.
The odd Möbius series divided by 8 is $1/(7\zeta(3))$.

The last diagonal entry is uniquely determined by
$\ell=(2p+Q(v))/D$. It is automatically even when integral, since
$Q(v)$ is even and $D$ is odd. Thus $p\equiv-\overline2 Q(v)\pmod D$. Since
$p>D$ this must be a unit class. As in the [square reduction](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction),
choose $e$ with $Q(e)$ a unit modulo $D$: at each odd prime divisor
one of the two unit vectors or their sum works by primitivity, then use CRT.
The linear form $f(v)=e^t(\operatorname{adj} C)v$ is onto modulo $D$
since $f(e)=Q(e)$, and $Q(e)Q(v)\equiv f(v)^2\bmod D$. Hence
$(Q(v),D)=1$ exactly when $(f(v),D)=1$.

For $d\mid D$ write $f(v)=f_1x+f_2y$ and $g=(f_2,d)$. Then $(f_1,g)=1$.
The congruence $d\mid f(v)$ requires $g\mid x$ and gives one residue class
of $y$ modulo $d/g$ for each such $x$. Including parity gives periods
$2g$ and $2d/g$ because $D$ is odd. The count with $v/U\in S$ is
$U^2|S|/(4d)+O_t(U)$ uniformly, including $d>U$. By Möbius inversion
the number of admissible vectors is
$$
 \frac{U^2|S|}{4}\frac{\varphi(D)}D+O_t(U\tau(D)),
 \tag{3}
$$
where $\tau$ counts divisors. Retaining the unit condition cancels
the totient factor in the next estimate.

## 4. Summing the prime bound

Use H. L. Montgomery and R. C. Vaughan, [*The large sieve*](https://doi.org/10.1112/S0025579300004708),
Mathematika **20** (1973), 119–134, [§1, Theorem 2, (1.10), p. 121](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3),
proved in §§3–6. For positive $A,Y$ with $Y>D$ and a reduced residue
class modulo $D$, their Brun–Titchmarsh bound on $(A,A+Y]$ is
$$
 \frac{2Y}{\varphi(D)\log(Y/D)}
 =\left(42+O_t\left(\frac{\log L}{L}\right)\right)
       \frac{Y}{\varphi(D)L}.
$$
Indeed $\log(Y/D)=L/21-\log L+O_t(1)$ uniformly. This is the source
of the factor 42.

For each block multiply by (3). Since $D/\varphi(D)\le\tau(D)$ and
$\tau(D)=P^{o(1)}$, the result is bounded above by
$$
 \left(42+O_t\left(\frac{\log L}{L}\right)\right)
 \frac{Yh}{L}\left(\frac{|S|}{4}+O_t(h+U^{-1}P^{o(1)})\right).
$$
Summing with (2), the bound for one cell and parity is therefore
$$
 \left(42+O_t\left(\frac{\log L}{L}\right)\right)
 \frac{YTh}{L}\left(
 \frac{|\Omega|\,|S|}{28\zeta(3)}+O_t(P^{-1/22})\right).
$$
The exponent $1/22$ absorbs the preceding power errors uniformly.
The $O_t(L^5)$ cells cost $O_t(L^5P^{-1/22})$ in the parentheses,
which is $o_t(1/L)$. The scale $Th=2t^{7/2}$ is constant across the
$J$ intervals and $\sum_I Y=P$, so summing adds no further loss.
After summing the parity weights and using the outer volume, the main
coefficient before division by 24 is
$$
 42\cdot 2t^{7/2}\cdot\frac{7\mathcal V}{28\zeta(3)}
 =42\kappa t^{7/2}.
$$
Each successful prime contributed at least 24 matrices in §1, proving
(1). The estimate allows different order types to occur at the same prime.
It leaves their joint frequencies and the limiting distribution open.
