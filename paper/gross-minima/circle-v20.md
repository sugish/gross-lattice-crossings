# Averaging scalar translates of the symmetric determinant

This note reduces the shrinking-box problem in [the return theorem](return-v19.md)
to a two-frequency minor-arc estimate. All six matrix entries vary.
The principal term, the restriction inequality and the finite arithmetic
identity below are unconditional. **The minor-arc estimate (8) remains
open.** In particular this note does not improve the proved exponent
$4/21$.

## 1. The polynomial sampled in three frequencies

Let $P=R^3$, $h=cR^{-\beta}$ with a small fixed $c>0$, and put

$$
 H=Rh,\qquad U=\sqrt{RH},\qquad N=R^2 H,\qquad
 X=H^3 U^3,\qquad M=X/N=R^3 h^{7/2}.
$$

The range of interest is $4/5\le\beta<6/7$. Then $UH^2\ll R$ and
$M$ grows as a positive power of $R$. Take integer $R/2\le t\le R$ and

$$
 A=\begin{pmatrix}2a&u&x\\u&2b&y\\x&y&2l\end{pmatrix},\qquad
 w(A)=w_0(a/H,b/H,l/H,u/U,x/U,y/U)
$$

for $w_0$ smooth, nonnegative, compactly supported inside $(-1,1)^6$,
positive near zero and bounded by one. Set
$s_A=\operatorname{tr}A/2$, $e_A=\operatorname{tr}(\operatorname{adj}A)$,
$f_A=\det A/2$. These are integers. The identity

$$
 F_t(A)=\tfrac12\det(2tI+A)=4t^3+4t^2s_A+t e_A+f_A
 \tag{1}
$$

has coefficient scales $H,U^2,U^3$. Write $\mathrm e(x)=\exp(2\pi i x)$
and

$$
 S(\lambda,\nu,\gamma)=
 \sum_A w(A)\,\mathrm e(\lambda s_A+\nu e_A+\gamma f_A),\qquad
 S_t(\theta)=\mathrm e(4t^3\theta)S(4t^2\theta,t\theta,\theta).
$$

Thus the number of weighted solutions of $F_t(A)=n$ is the $n$th
Fourier coefficient of $S_t$. For every $P<n\le2P$, the inequality
$|n-4t^3|\le c_0N$ holds for $\gg_{c_0}H$ integer centers in the stated
range, by the mean value theorem. We can use this overlap when bounding
the number of exceptions. We never add the counts at different centers
to obtain a lower bound on the number of different shapes.

## 2. A direct major-arc calculation

Choose $Q=H^{1/4}$ and take the union $\mathfrak M$ of
$\|q\theta\|\le Q/N$ for integers $1\le q\le Q$, with distance to the
nearest integer. Reduced arcs of radii $Q/(qN)$ are disjoint for large
$R$. For prime $P<n\le2P$ the integral over these arcs is

$$
 \int_{\mathfrak M} S_t(\theta)\,\mathrm e(-n\theta)\,d\theta
   = M\left(\frac{J_t((n-4t^3)/N)}{\zeta(3)}+O(Q^{-1})\right).
 \tag{2}
$$

Here $J_t$ is the real density in the scaled variables for
$(F_t-4t^3)/N$ with weight $w_0$. It is uniformly bounded below by
a positive constant on $[-c_0,c_0]$ if $c_0$ is sufficiently small.

**Complete sums.** For a unit $j\bmod q$ let
$G_q(j)$ denote the normalized complete sum of $\mathrm e(j f_A/q)$
over the six independent integer parameters. Translation by $2tI$
permutes their residue classes. For an odd prime $p$, change the
diagonal variables by multiplication by two. We may consequently use
the ordinary symmetric determinant, with a different unit multiplier.
For any prime $p$ write $g_r$ for the normalized complete sum for the
ordinary symmetric determinant modulo $p^r$, with arbitrary unit
multiplier. It is independent of the multiplier, with $g_0=1$,
$g_1=p^{-3}$ and

$$
 g_r={\bf1}_{2\mid r}(1-p^{-3})p^{-3r/2}
          +p^{-6} g_{\max(0,r-3)}\quad(r\ge2).
 \tag{3}
$$

For odd $p$ at level one sum over the last diagonal entry. This forces
the leading binary block to be singular. The zero block contributes
$p^{-3}$. For a fixed kernel line, the nonzero rank-one blocks are
all nonzero scalar multiples of one block. The remaining quadratic
phase is a nonzero multiple of a squared linear form times this scalar.
Its average over the two variables and sum over nonzero scalars is
zero, by additive orthogonality. For $p=2$ the zero binary block
contributes $2^{-3}$, and each rank-one block gives a nontrivial
linear character in the two remaining entries.

For $r\ge2$ averaging lifts modulo $p^{r-1}$ forces the gradient of
the determinant to vanish modulo $p$. For odd $p$ this means rank at
most one. In characteristic two the diagonal derivatives already give
$a_{ij}^2=a_{ii}a_{jj}$ for all pairs, hence the same conclusion over
$\mathbb F_2$. The zero residue matrix gives the last term in (3).
There are $p^3-1$ nonzero rank-one symmetric residue matrices,
$p-1$ scales for each of $p^2+p+1$ image lines. Fix the
line, choosing a coordinate nonzero on it. Pivot on the corresponding
unit diagonal entry $d$. The Schur complement is $pB$ with $B$ a
uniform symmetric two-by-two matrix modulo $p^{r-2}$. This follows by
translation in its three entries for fixed pivot and cross row.
Averaging the scale and the lifts makes $d$ uniform on the units.
The remaining phase is a unit multiple of $d\det B$ at level $k=r-2$.
Averaging the product of the two diagonal entries contributes $p^{-k}$.
For $k>0$ the square term averaged over the off-diagonal entry $z$
and $d$ contributes

$$
 \frac{p\,\Pr(p^k\mid z^2)-\Pr(p^{k-1}\mid z^2)}{p-1}
   ={\bf1}_{2\mid k}p^{-k/2}.
$$

At $k=0$ this factor is one. Multiplying by the proportion of rank-one
residue classes proves (3).

For the actual even-diagonal polynomial at two, $G_2(j)=2^{-3}$ since
summing the three diagonal variables forces $u=x=y=0\bmod 2$.
For $r\ge2$ the same condition follows from the diagonal derivatives.
On it $A=2B$ and $f_A=4\det B$ with uniform entries modulo $2^{r-2}$,
so $G_{2^r}(j)=2^{-3}g_{r-2}$. The Chinese remainder theorem now
gives a common $G_q$ independent of the unit. In particular
$G_q=q^{-3}$ for squarefree $q$. At our primes $n>Q$, the sum over
reduced numerators of $\mathrm e(-jn/q)$ equals $\mu(q)$. Hence only
the squarefree values of $G_q$ enter (2).

**Archimedean factor and error.** In variables
$z=(a/H,b/H,l/H,u/U,x/U,y/U)$ denote the scaled real polynomial
$(F_t-4t^3)/N$ by $p_t(z)$. Its coefficients and all derivatives on
the support are uniformly bounded. Its derivative in $z_3$ is
$((2t+2a)(2t+2b)-u^2)/R^2$, bounded away from zero there, and it is
affine in that variable. Changing $z_3$ to $p_t(z)$ gives the asserted
density, with uniform derivative bounds of each order. Restricting
the other five coordinates to a sufficiently small fixed ball gives
the positive lower bound, since $p_t(0)=0$ and $w_0$ is positive
near zero.

At $\theta=j/q+\tau/N$ with $|\tau|\le Q/q$, Poisson summation in
each residue class gives

$$
 S_t(\theta)=X G_q\,\mathrm e(4t^3\tau/N)
     \int w_0(z)\,\mathrm e(\tau p_t(z))\,dz+O_L(XH^{-L}).
$$

Indeed the absolute sum of the nonzero dual terms after normalization
by $X$ is $O_B((q(1+|\tau|)/H)^B)$ by integration by parts with
$B>6$. Here $q(1+|\tau|)\le2Q$. The error after summing arcs is
negligible. The real Fourier integral decays faster than every inverse
power of $1+|\tau|$. After summing the numerators, extend to the whole
real line for $q\le\sqrt Q$, with a negligible error, and bound the
larger denominators by $\sum_{q>\sqrt Q}q^{-3}=O(Q^{-1})$. Fourier
inversion and the absolutely convergent Möbius series prove (2).

## 3. Restricting to a family of parabolas

Let $\mathfrak m$ be the complementary arcs and use normalized
Lebesgue measure on the circle. In the two-torus put

$$
 \mathcal B=\bigcup_{1\le q\le Q/16}
   \left\{(\nu,\gamma):
       \|q\nu\|\le\frac{Q}{16U^2},\quad
       \|q\gamma\|\le\frac{Q}{16U^3}\right\}.
$$

Define $V=UH$. For a sufficiently large absolute $C$, and
$K=\lfloor c_1R\rfloor$ with $c_1>0$ sufficiently small depending on
$C$, define the nonnegative weight

$$
 W(\nu,\gamma)=
 \sum_{\substack{|r|\le CV\\|b|\le CH}}
 \left|\frac1K\sum_{k=1}^K\mathrm e(k(r\gamma+4b\nu))\right|^2.
 \tag{4}
$$

It has mean $1+O(VH/R)$ by orthogonality, hence bounded mean in
our range. For $\epsilon\in\{0,1\}^3$ define $w_\epsilon$ by multiplying
$w(A)$ by
$(s_A/H)^{\epsilon_1}(e_A/U^2)^{\epsilon_2}(f_A/U^3)^{\epsilon_3}$.
Write $S_{\epsilon,s}(\nu,\gamma)$ for the sum with this weight and
phase $\nu e_A+\gamma f_A$ over $s_A=s$.

**Restriction inequality.** Uniformly in the stated range,

$$
 \frac1R\sum_t\int_{\mathfrak m}|S_t(\theta)|^2\,d\theta
 \ll \sum_\epsilon\sum_s\int_{\mathbb T^2\setminus\mathcal B}
       W(\nu,\gamma)\,|S_{\epsilon,s}(\nu,\gamma)|^2\,d\nu\,d\gamma .
 \tag{5}
$$

**Proof.** Partition the three-torus into rectangular cells of sides
comparable to, and at most, $H^{-1}, U^{-2}, U^{-3}$ respectively.
Choose one point $(4t_0^2\theta_0,t_0\theta_0,\theta_0)$ of the
minor-arc sample in an occupied cell. For any $(t,\theta)$ there,
$\delta=t-t_0$ satisfies

$$
 |\delta|\le R,\qquad
 \|\delta\theta_0\|\ll 1/V,\qquad
 \|4t_0\delta\theta_0\|\ll1/H.
 \tag{6}
$$

Indeed subtract $t(\theta-\theta_0)$ in the second coordinate
and use $R/U^3=1/V$. Subtract $4t$ times the second-coordinate
difference from the first, using $R/U^2=1/H$. For each $t$ the
available $\theta$ have total length $O(1/N)$, since the third
coordinate limits the length to $O(U^{-3})$, giving no full wrap
under multiplication by $t$, and the second requires accuracy
$U^{-2}$.

The number of integers in (6) is bounded by

$$
 \ll \frac{R}{VH}
 \#\left\{(r,b)\in\mathbb Z^2:
 |r|\ll V,\ |b|\ll H,\ \|r\theta_0+4b t_0\theta_0\|\ll 1/R\right\}.
 \tag{7}
$$

To see this, use the lattice of
$(\delta/R,V(\delta\theta_0-m),H(4t_0\delta\theta_0-n))$
for integers $\delta,m,n$, of covolume $VH/R$. Majorize the bounded
box by a fixed nonnegative Schwartz function of compact Fourier
support, obtained by squaring the modulus of a dilated inverse Fourier
transform nonzero near zero. Poisson summation bounds the number by
a constant times $R/(VH)$ times the number of dual lattice points
in a fixed box. The dual coordinates are
$(R(j+r\theta_0+4b t_0\theta_0),-r/V,-b/H)$ with $j,r,b$ integers,
giving (7).

For **every** point $(\lambda,\nu,\gamma)$ of this cell, the count in
(7) is $O(W(\nu,\gamma))$. Moving within the cell adds at most
$O(V/U^3+H/U^2)=O(1/R)$ to the linear form. For each counted pair the
corresponding normalized geometric sum in (4) then has modulus at
least $1/2$ by the choice of $c_1$. Moreover $(\nu,\gamma)$ lies
outside $\mathcal B$. Otherwise
$\|q\theta_0\|\le Q/(8U^3)$ and $\|qt_0\theta_0\|\le Q/(8U^2)$.
Writing $q\theta_0=m+\xi$ with this first small bound on $|\xi|$
gives $|t_0\xi|\le Q/(8V)<1/2$. The second bound then implies
$|\xi|\le Q/(4N)$, contrary to the minor-arc condition.

Finally the supremum of $|S|^2$ on a cell is bounded by a constant
times $HU^5$ times the sum of the cell integrals of the squares of
the eight scaled mixed derivatives, of order at most one in each
variable. This is the one-dimensional Sobolev inequality on a unit
interval applied successively after scaling. The derivatives are
the trigonometric polynomials with weights $w_\epsilon$ up to constants.
Combining the cell mass $O(R\inf W/(VHN))$ with this bound introduces
the factor $HU^5/(VHN)=1$. Sum over cells, extend to all $\lambda$
over the complementary two-dimensional arcs, and integrate out
$\lambda$ by orthogonality. This proves (5).

## 4. A sufficient target at the volume threshold

For a fixed $\beta$ in the stated range, a sufficient estimate is
that for some $\delta>0$ and each of the eight weights,

$$
 \sum_s\int_{\mathbb T^2\setminus\mathcal B}
 W\,|S_{\epsilon,s}|^2\,d\nu\,d\gamma
 \ll X M R^{-\delta}.
 \tag{8}
$$

In particular $X R^{o(1)}$ would suffice, since
$M=c^{7/2}R^{3-7\beta/2}$. The target need only hold for one admissible
$w_0$ at each fixed $\beta$ and sufficiently small $c$.

**Conditional consequence.** With (8), all but $O(P^{1-\delta/3})$
primes $P<n\le2P$ have $\gg M$ different Gross shapes with
$3\log\lambda_3\le n^{-\beta/3}$. To see this, (5) and Parseval
bound the sum over $t$ and $n$ of the squares of the minor-arc
coefficients by $O(RXMR^{-\delta})$. For a prime with fewer than
a sufficiently small constant times $M$ weighted representations
at every center with $|n-4t^3|\le c_0N$, (2) forces each of
$\gg H$ minor-arc coefficients to have modulus $\gg M$.
The number of such primes is therefore

$$
 \ll \frac{R X M}{H M^2}\,R^{-\delta}
   = R^3 R^{-\delta}.
$$

At a single successful center, the matrices $2tI+A$ are positive
definite, have even diagonal and determinant $2n$. Their adjugates
divided by $(2n)^{2/3}$ have diagonal $1+O(h)$ and off-diagonal
$O(\sqrt h)$, by expanding minors and using the center condition.
The [Clifford and multiplicity argument](return-v19.md#1-the-box-and-the-determinant-equation)
then gives the claim on taking $c$ small. For a desired exponent
$\alpha<2/7$ one could choose $\max(4/5,3\alpha)<\beta<6/7$ if
(8) were available throughout this range. There is no assertion
at the endpoint, where the expected number stays bounded.

## 5. The exact pair count and its quadratic slices

Write $\Delta e=e_A-e_{A'}$, $\Delta f=f_A-f_{A'}$. Expanding (4)
gives the full-torus identity

$$
 \begin{aligned}
 \sum_s \int_{\mathbb T^2}W |S_{\epsilon,s}|^2\,d\nu\,d\gamma
 &=
 \sum_{s_A=s_{A'}}w_\epsilon(A)w_\epsilon(A')
 \sum_{\substack{|r|\le CV,\ |b|\le CH,\ |k|<K\\
                  \Delta e=4kb,\ \Delta f=kr}}
             \frac{K-|k|}{K^2}.
 \end{aligned}
 \tag{9}
$$

The inner coefficient for $\Delta e=\Delta f=0$ equals
$1+(L-1)/K$, where $L$ is the number of allowed $(r,b)$.
It is bounded, since $L\ll VH\ll R$. Thus the diagonal $A=A'$
costs $O(X)$. Other pairs with the same characteristic polynomial
are included too. For a nonzero difference the coefficient is
at most $2\tau(\gcd(|\Delta e|,|\Delta f|))/K$, where $\tau$
counts positive divisors. This last bound alone discards essential
information about which multiples occur.

**Why a main term must be removed.** For $\epsilon=(0,0,0)$
the integral over $\mathcal B$ alone is $\gg XM$. Indeed on
$|\nu|\le c_2/U^2$, $|\gamma|\le c_2/U^3$ with small fixed $c_2$,
all phases are close to one and $W\gg VH$. The latter follows from
$K(V/U^3+H/U^2)\ll 1$. Since $\sum_A w(A)\gg X$ and there are
$O(H)$ possible traces, Cauchy gives $\sum_s|S_{0,s}|^2\gg X^2/H$
there. Integrating gives $\gg VX^2/U^5=X^2/N$. Thus the precise
missing comparison is the **difference** between (9) and its
two-frequency integral over $\mathcal B$, to the accuracy in (8).
An absolute bound on the full count smaller than $XM$ is impossible.

**Simultaneous quadratic reduction.** Put $Y=A+A'$, $Z=A-A'$.
Keep the original weights evaluated at $(Y\pm Z)/2$ and require
these matrices to be integral symmetric with even diagonal. Equivalently
$Y_{ij}\equiv Z_{ij}\pmod 2$ off the diagonal and
$Y_{ii}\pm Z_{ii}\equiv0\pmod4$. The trace condition gives
$\operatorname{tr} Z=0$. Using
$2e_A=(\operatorname{tr} A)^2-\operatorname{tr}(A^2)$ and expanding
$\det(Y\pm Z)$ gives

$$
 \Delta e=-\tfrac12\operatorname{tr}(YZ),\qquad
 \Delta f=\tfrac18(\operatorname{tr}((\operatorname{adj}Y)Z)+\det Z).
$$

For every $Z$ the pair conditions in (9) therefore reduce to

$$
 \operatorname{tr}(YZ)=-8kb,\qquad
 q_Z(Y):=\operatorname{tr}((\operatorname{adj}Y)Z)=8kr-\det Z.
 \tag{10}
$$

The translation formula
$q_Z(Y+yI)=q_Z(Y)-y\operatorname{tr}(YZ)$ shows that for $kb\ne0$
each real line parallel to $I$ in the first hyperplane has precisely
one real solution of the second equation. Its integrality, congruences
and box restrictions must still be enforced.

The ranks over $\mathbb R$ of $q_Z$ on the full symmetric space and
on the linear space parallel to the first hyperplane are respectively

| Difference $Z$ | Full rank of the quadratic form | Rank on $\operatorname{tr}(YZ)=0$ |
|---|---:|---:|
| $\det Z\ne 0$ | 6 | 4 |
| $Z\ne0$, $\det Z=0$ | 4 | 2 |
| $Z=0$ | 0 | 0 |

For the rank computation alone, orthogonally diagonalize $Z$ with
entries $d_1,d_2,d_3$. Then
$q_Z=\sum_{\mathrm{cyc}}d_1(Y_{22}Y_{33}-Y_{23}^2)$.
The diagonal part has Gram determinant $d_1d_2d_3/4$.
In the nonsingular case the trace hyperplane is the polar orthogonal
of the isotropic vector $I$ by the translation formula, so restriction
has radical exactly $\mathbb R I$. In the remaining nonzero case the
entries are $(d,-d,0)$ up to permutation. The diagonal part vanishes
on $Y_{11}=Y_{22}$, and two off-diagonal squares remain.
This computation makes no change of variables in the integer count.
In particular a quadratic delta-method treatment of (10) would have
to control both ranks and the thin diagonal coordinates uniformly.

## 6. An explicit term to subtract from the pair count

The two-frequency integral over $\mathcal B$ can itself be evaluated
to power-saving accuracy without a minor-arc hypothesis. This gives a
finite target for the arithmetic comparison in Section 5. Use residues
$(i,j)\bmod q$ with $\gcd(i,j,q)=1$ and put

$$
 D_{q,s}(i,j)=q^{-5}
  \sum_{\substack{a,b,u,x,y\bmod q\\ l=s-a-b}}
  \mathrm e((i e_A+j f_A)/q),\qquad
 L_q(i,j)=\frac1q\sum_{s\bmod q}|D_{q,s}(i,j)|^2.
$$

In this sum $l$ is determined by the other variables. Use the same
substitution over the reals with $s=H\sigma$, scaling $a,b$ by $H$
and $u,x,y$ by $U$. Define the integral over these five scaled
coordinates with ordinary Lebesgue measure $dz'$ by

$$
 I_\epsilon(\sigma,\xi,\eta)=
 \int w_\epsilon(A)\,
    \mathrm e(\xi e_A/U^2+\eta f_A/U^3)\,dz'.
$$

Use $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$, continued at zero,
and put

$$
 \Omega(\xi,\eta)=
 \int_{[-C,C]^2}
 \operatorname{sinc}^2\big(c_1(z_1\eta+4z_2\xi)\big)\,dz_1\,dz_2,
 \qquad
 B_\epsilon(T)=\int_{[-T,T]^2}
 \Omega(\xi,\eta)\int_{\mathbb R}|I_\epsilon(\sigma,\xi,\eta)|^2
 \,d\sigma\,d\xi\,d\eta.
$$

Then the integral to subtract is

$$
 \begin{aligned}
 &\sum_s\int_{\mathcal B}W |S_{\epsilon,s}|^2\,d\nu\,d\gamma\\
 &= XM \sum_{q\le Q/16}
 \sum_{\substack{i,j\bmod q\\\gcd(i,j,q)=1}}
 \frac{\gcd(4i,j,q)}{q}\,L_q(i,j)
       B_\epsilon\left(\frac{Q}{16q}\right)
 +O\left(XM\frac{Q^3}{H}\right).
 \end{aligned}
 \tag{11}
$$

In particular the error is $O(XM H^{-1/4})$. The quantities in (11)
can depend on $R$. No interchange with an infinite singular series
is needed.

**Proof.** The box for any unreduced center is contained in the one
at its reduced center, since the radii increase when we divide through
by a common factor. The boxes at distinct reduced pairs of fractions
are disjoint, since distinct fractions in at least one coordinate are
separated by $1/(qq')$ and $U^2\gg Q^2$. On each box write
$\nu=i/q+\xi/U^2$, $\gamma=j/q+\eta/U^3$.
Poisson summation in the five coordinates as in Section 2 gives

$$
 \frac{S_{\epsilon,s}(\nu,\gamma)}{X/H}
 =D_{q,s}(i,j) I_\epsilon(s/H,\xi,\eta)+O_L(H^{-L})
$$

for $|\xi|,|\eta|\le Q/(16q)$. After squaring, average over
$s$ with measure $1/H$. The main term becomes
$L_q(i,j)\int |I_\epsilon|^2\,d\sigma+O(q/H)$ by splitting into
residue classes modulo $q$ and summing on mesh $q/H$. The scaled
integrand has fixed compact support in $\sigma$ and bounded derivative
there. Indeed the derivatives of $e_A/U^2$ and $f_A/U^3$ in $\sigma$
are $O((H/U)^2)$ and $O(H/U)$ respectively, and $QH/U\ll1$.

For $W$, the resonant residue classes are those with
$rj+4bi=0\bmod q$. Their proportion is
$\rho=\gcd(4i,j,q)/q\le4/q$. In the other classes
$\|r\gamma+4b\nu\|\gg 1/q$ since the perturbation is
$O(Q/(qR))$, so their contribution to $W/(VH)$ is
$O((q/R)^2)$. On a resonant class the summand in (4) equals

$$
 \operatorname{sinc}^2\left(c_1\left(
         (r/V)\eta+4(b/H)\xi\right)\right)+O(Q/R),
$$

by a Riemann sum for the normalized geometric sum, using
$V/U^3=H/U^2=1/R$ and $|K/R-c_1|\le 1/R$.
For each such class sum on the rectangle with meshes $q/V,q/H$.
The squared sinc has bounded variation on the whole real line,
since its derivative is $O((1+|x|)^{-2})$. Hence on every coordinate
line the integrand has uniformly bounded variation, even at the
largest allowed frequencies. Apply the one-dimensional Riemann sum
estimate in succession to the two coordinates. Together with
$Q/R\ll q/H$ this gives

$$
 \frac{W}{VH}
   =\rho\,\Omega(\xi,\eta)
      + O\left(\rho\,q/H+(q/R)^2\right).
$$

Multiplying by the normalized trace average, then integrating on
the scaled box, introduces an error of size at most a constant times
$(Q/q)^2(1/H+(q/R)^2)$ per residue pair. There are at most
$q^2$ pairs at denominator $q$, giving a total of
$O(Q^3/H+Q^5/R^2)=O(Q^3/H)$.
The scaling factor is $(X/H)^2 H\cdot VH/U^5=XM$, proving (11).

Consequently (8) is equivalent, up to a possible reduction in the
power saving, to showing that (9) is bounded above by the displayed
main term in (11) plus $O(XM R^{-\delta'})$ for some $\delta'>0$.
The opposite inequality with an error $O(XM H^{-1/4})$ already
follows from nonnegativity.

## 7. Convergence and evaluation of the comparison constant

The main term in (11) has a limit after division by $XM$. Define

$$
 C_q=\sum_{\substack{i,j\bmod q\\\gcd(i,j,q)=1}}
 \frac{\gcd(4i,j,q)}q L_q(i,j),\qquad
 \mathfrak S=\prod_p\left(1+\sum_{m\ge1} C_{p^m}\right).
$$

This constant is finite and positive. In particular

$$
 C_p=\frac{p-1}{p^5},\qquad C_{p^m}\ll (m+1)p^{-2m}.
 \tag{12}
$$

For the real factor let $I_{\epsilon,0}$ be $I_\epsilon$ with $H/U$
set to zero **in the scaled integrand**, both in the moments and in
the phase. Thus $e_A/U^2$ and $f_A/U^3$ become
$-(u_0^2+x_0^2+y_0^2)$ and $u_0 x_0 y_0$, respectively, in the
three scaled off-diagonal variables $u_0,x_0,y_0$. Write
$B_{\epsilon,0}(\infty)$ for the resulting integral over all
frequencies. Then, for $0<\eta_0<1$,

$$
 \sum_s\int_{\mathcal B} W |S_{\epsilon,s}|^2\,d\nu\,d\gamma
 =
 XM\left(\mathfrak S B_{\epsilon,0}(\infty)
          +O_{\eta_0}(Q^{-1+\eta_0})\right).
 \tag{13}
$$

The arithmetic factor here concerns the amplified second moment.
The prime-specific first-moment factor in (2) has a different origin.

### 7.1. Prime powers

By finite Parseval,
$L_q(i,j)=\sum_{d\bmod q}|T_q(d,i,j)|^2$, with

$$
 T_q(d,i,j)=q^{-6}
       \sum_{A\bmod q}\mathrm e((d s_A+i e_A+j f_A)/q).
$$

The notation for $A\bmod q$ always refers to its six independent
parameters. Chinese remaindering decomposes the sum into local
factors with all three coefficients multiplied by a unit at each
factor. These changes permute the residues and preserve the local
gcd weights, so $C_q$ is multiplicative.

Let $q=p^m$. Summing in $l$ first imposes
$4jab-ju^2+4i(a+b)+d=0\bmod q$. For fixed $a,b,u$ the phase in
$x,y$ is quadratic with negative Hessian

$$
 B=\begin{pmatrix}2(jb+i)&-ju\\-ju&2(ja+i)\end{pmatrix},
 \qquad \det B\equiv 4i^2-jd\pmod q.
$$

The normalized quadratic sum has modulus at most
$q^{-1}\sqrt{|\ker(B\bmod q)|}$ by squaring and differencing.
This bound also holds at two. Set
$h_*=\min(m,v_p(4i^2-jd))$, with $v_p(0)=+\infty$.

If $p$ is odd and divides $j$, then $i$ is a unit. The equation
from summing over $l$ is a linear constraint on $b$ with unit
coefficient $4(ja+i)$, and the Hessian determinant is a unit.
Hence $|T_q|\le q^{-2}$. For $p=2$, $8\mid j$, $i$ odd, the
same argument gives $|T_q|\ll q^{-2}$: there are at most four
solutions in $b$, and for $m\ge3$ the determinant has valuation
two. For $m\le2$ the bound follows by enlarging the absolute constant.

Otherwise $j$ is a unit for odd $p$, or has valuation at most two
for $p=2$. The map $(a,b,u)\mapsto B$ has bounded multiplicity
even at two, by the explicit three linear coefficients. The
proportion of symmetric two-by-two matrices of prescribed
determinant modulo $q$ is $O(q^{-1})$. More precisely, those with
common entry valuation $v$ (truncated at $m$) constitute a fraction

$$
 \ll p^{-3v-\max(0,m-2v)}
$$

of all matrices. For $2v<m$ divide out $p^v$. If a diagonal entry
of the primitive matrix is a unit, solve for the opposite one.
Otherwise the off-diagonal entry is a unit and satisfies a square
congruence with at most four unit roots modulo $p^{m-2v}$.
For $2v\ge m$ use the common divisibility alone.

For $h_*<m$, the two Smith valuations add to $h_*$, so
$|T_q|\ll q^{-2}p^{h_*/2}$. For $h_*=m$ the kernel has size at
most $p^{m+v}$ in stratum $v$. The same estimate follows by summing

$$
 q^{-1}\sum_{v=0}^{m}
 p^{-3v-\max(0,m-2v)+(m+v)/2}\ll q^{-3/2}.
$$

There are $O(q p^{-h_*})$ possible $d$ at each $h_*$ in these
cases, since $\gcd(j,q)\le4$. Thus in all cases
$L_q(i,j)\ll(m+1)q^{-3}$. There are at most $q^2$ residue pairs
and their weights are at most $4/q$. This proves the bound in (12)
and absolute convergence of $\sum_q q^{1-\eta_0}C_q$ for each
$\eta_0>0$.

### 7.2. First prime level

At an odd prime $p$, if $j=0$ and $i\ne0$, $e_A$ is a nonsingular
quadratic form in six variables. Each $|T_p(d,i,0)|^2=p^{-6}$,
so summing over $d$ gives $L_p(i,0)=p^{-5}$.
For $j\ne0$, translating by a scalar matrix $2tI$ removes $i$
and permutes the linear coefficients $d$. Thus $L_p(i,j)=L_p(0,j)$.
For $d=0$ the contribution to this last sum is $p^{-6}$ by the
level-one calculation in Section 2. For $d\ne0$ put $c'=-d/j$.
Summing over $l$ fixes
the determinant of the leading binary block to $c'\ne0$. The
normalized quadratic sum over $x,y$ then has modulus $p^{-1}$
and constant phase as the block varies, by the ordinary quadratic
Gauss sum formula since its determinant is fixed. Consequently
$|T_p(d,0,j)|$ is $p^{-4}$ times the modulus of

$$
 \sum_{B_0:\det B_0=c'}\mathrm e(\bar 2 d\operatorname{tr}(B_0)/p),
$$

where $B_0$ is symmetric over $\mathbb F_p$ and $\bar 2$ denotes
the inverse of two modulo $p$. At trace $z$, the count
is the number of solutions of $v^2+w^2=z^2-4c'$ in $\mathbb F_p$,
by taking the difference of diagonal entries and twice the
off-diagonal entry. This is
$p-\chi(-1)+p\chi(-1){\bf1}_{z^2=4c'}$ for the quadratic
character $\chi$. Indeed the count at zero follows by factoring
when $-1$ is a square, and the nonzero counts are equal by the
split product or the norm map from $\mathbb F_{p^2}$. Thus

$$
 |T_p(d,0,j)|^2=p^{-6}
   \left|\sum_{z^2=4c'}\mathrm e(\bar 2 dz/p)\right|^2 .
$$

As $d,j$ range over units, $d,c'$ do as well. For each of the
$(p-1)/2$ nonzero square values of $c'$, orthogonality over
$d\ne0$ gives $2p-4$ for the sum of these squared moduli before
the factor $p^{-6}$. Adding the $d=0$ terms gives
$\sum_{j\ne0}L_p(0,j)=(p-1)^2p^{-6}$. Including $i$ and
the weight $1/p$ proves the first formula in (12). At two,
$T_2(d,1,0)=0$ by summation in $u$. For $j=1$ summing over
the diagonals forces $u=x=y=d\bmod2$, giving modulus $1/8$
for either $i$. This gives $C_2=1/32$ as asserted.

### 7.3. The real limit

Integrating the squared sinc in the coordinate with larger slope
gives $\Omega(\xi,\eta)\ll(1+|\xi|+|\eta|)^{-1}$. Write
$D=1+|\xi|+|\eta|$. The limiting integral satisfies

$$
 |I_{\epsilon,0}(\sigma,\xi,\eta)|\ll D^{-1}\log(2D).
$$

Indeed rotate the $x_0,y_0$ coordinates by $45$ degrees for fixed
$u_0$. The two quadratic coefficients are $-\xi\pm\eta u_0/2$.
Apply the one-variable quadratic integral bound successively to
the compact smooth amplitude and its derivatives. The resulting
bound before integration over $|u_0|\le1$ is a constant times
the product of $(1+|-\xi\pm\eta u_0/2|)^{-1/2}$. If $|\xi|\ge |\eta|$, both denominators are large for large $D$. Otherwise
Cauchy–Schwarz in $u_0$ gives the claimed logarithm. Thus the
limiting integral outside $[-T,T]^2$ costs
$O((1+T)^{-1}\log^2(2+T))$.

On all the boxes in (11), the pointwise cost of replacing the
scaled integrand of $I_\epsilon$ by its limit is $O((H/U)D)$.
All amplitudes are bounded with fixed compact support. A crude
integrated error $O((H/U)Q^3)$ suffices, since $Q^4 H/U=H^2/U\ll1$
in our range. Now sum the tail estimates using
$\sum_q q^{1-\eta_0}C_q<\infty$ and (11) to obtain (13).

## 8. Comparisons and scope

The following results suggest methods or comparable questions. None
is used to infer the missing estimate (8).

- [Arala, Bernert and Glas, Theorems 1.2 and 2.2](https://arxiv.org/pdf/2612.37568#page=3)
  address almost all values of a cubic and a quadratic via a
  second moment. Their theorem assumes at least twelve variables and
  a smooth complete intersection, with a single scale for the
  variables. A fixed trace here leaves five variables. Even pairing
  two matrices of equal trace leaves eleven. The leading forms on
  trace-zero matrices are singular as a system over $\mathbb C$:
  $A=vv^t$, $v=(1,\mathrm i,0)^t$, is nonzero with
  $\operatorname{tr} A=e_A=f_A=0$ and $df_A=0$.
- [Heath-Brown and Pierce, Theorem 1.1](https://arxiv.org/pdf/1309.6767#page=3)
  estimate a mean square for two quadrics under their nonsingularity
  condition. [Li, Rydin Myerson and Vishe](https://arxiv.org/abs/2411.11355)
  develop a two-dimensional delta symbol and apply it to smooth
  intersections of two quadrics. The degrees in the trace model are
  two and three. After (10) they are one and two, with a rank drop
  and coefficients depending on $Z$.
- [Grimmelt and Sawin](https://arxiv.org/abs/2204.09396) apply
  Heath-Brown's circle method to square values of nonsingular
  cubics. The symmetric determinant has the rank-at-most-one
  singular locus. [Bonolis, Browning, Glas and Wang](https://arxiv.org/abs/2610.08226)
  give existence of a nontrivial integral zero of a cubic in ten
  or more variables. The equality of two determinants in twelve
  variables already has the diagonal solutions. Our question
  requires a weighted asymptotic at a specific accuracy.
- [Kotsovolis and Woo, Theorem 1.8](https://arxiv.org/pdf/2312.11445#page=4)
  count prime determinant values with multiplicity over a growing
  family of symmetric matrices. A first moment does not control
  the exceptional set of prescribed primes in the translated boxes
  above. [Tang, Definition 1.1 and Theorem 1.1](https://arxiv.org/pdf/2611.23465#page=2)
  gives upper bounds at a fixed determinant for origin-centered
  slant boxes. Here diagonal and off-diagonal widths are independent
  and the center moves. [Heimrath](https://arxiv.org/abs/2611.32160)
  studies short-interval statistics conditional on a tuple hypothesis
  for a fixed negative discriminant. The varying binary blocks in
  [the return theorem](return-v19.md) have different discriminants.
- For the equal-characteristic-polynomial contribution to (9),
  [Habegger](https://arxiv.org/abs/2610.34973) bounds the full
  integral matrix fiber by $O(U^3\log^6 U)$ at height $U$.
  That bound applied separately to each matrix is too large.
  [Bhargava, Shankar and Swaminathan](https://arxiv.org/abs/2506.05539)
  bound second moments of $2$-class groups of monogenized cubic
  fields ordered by height. Applying such a result would require
  a separate argument for this anisotropic family, including
  nonmaximal and reducible cases.

The outstanding target is an upper bound for (9) with the sharp
constant in (13) and a power saving. The reductions here do not
establish it.

## 9. Removing all singular differences

**Proposition.** For $4/5\le\beta<6/7$, the terms in (9) with
$\det(A-A')=0$ contribute in absolute value at most

$$
 R^{o(1)}\left(X+XM H^{-1}\right)
   \ll_{\beta,c} XM R^{-\delta}
 \tag{14}
$$

for some $\delta>0$. In particular, for (8) it suffices to bound
the terms with **nonsingular** $Z$ in (9) from above by the main
term of (13) plus a power-saving error. The upper endpoint is
excluded because $M$ must grow as a power.

**Parameters and counting conventions.** We use
$U^2=RH$, $M=H^3 U/R=H^4/U$ and
$H^3\ll U\ll H^4$. Set $Y=A+A'$, $Z=A-A'$ as in (10).
All diagonal entries are $O(H)$ and all off-diagonal entries
are $O(U)$. Upper bounds may drop the parity and support
constraints on $Y,Z$. The weights are bounded. For identical
characteristic polynomials, the coefficient in (9) is $O(1)$.
Otherwise it is $O(R^{-1+o(1)})$ by the divisor bound in Section 5.
The constraint $\operatorname{tr} Z=0$ always applies.

### 9.1. Counting the differences

There are at most $H^2 U R^{o(1)}$ singular $Z$ with a nonzero
diagonal entry, up to a constant. Indeed permute coordinates to write

$$
 Z=\begin{pmatrix}d&u&x\\ u&e&y\\ x&y&g\end{pmatrix},
 \qquad g=-d-e\ne0,\quad d\ne0.
$$

For each of the $O(H^2)$ diagonal triples, put $D=de-u^2$.
The singularity condition gives

$$
 (dy-ux)^2 + D x^2=dgD .
$$

For the at most two $u$ with $D=0$ this is a line with $O(U)$
integer points. For each remaining $u$ it has $R^{o(1)}$ solutions.
To see uniformity, put $z=dy-ux$, $m=dgD\ne0$. If $-D$ is a square,
factor $m$ into two signed integers. Otherwise $z+x\sqrt{-D}$
generates an integral ideal of norm $|m|$ in the maximal order
of $\mathbb Q(\sqrt{-D})$. There are at most $\tau(|m|)$ such
ideals by prime ideal factorization. For each ideal the possible
generators differ by units. In an imaginary quadratic field there
are at most six units. In a real quadratic field each conjugate has
absolute value bounded above and below by fixed powers of $R$, by
the box and the nonzero norm. The logarithms of absolute values of
units in one embedding are separated by an absolute positive
constant after identifying signs. Indeed a real quadratic unit of
absolute value greater than one has absolute value at least the
golden ratio by its integral trace and norm $\pm1$. There are
therefore $O(\log R)$ possibilities per ideal. Since $d\ne0$,
each $z,x$ determines $y$.

When all diagonals vanish, $\det Z=2uxy$, giving $O(U^2)$
possibilities. In total we have $O(U^2 R^{o(1)})$ choices.

### 9.2. Equal characteristic polynomials

The case $Z=0$ costs $O(X)$. For nonzero singular $Z$, the
conditions $\Delta e=\Delta f=0$ force $Y$ to have an eigenvector
along one of two lines fixed by $Z$. In the orthonormal eigenbasis
of $Z$ with eigenvalues $(d',-d',0)$, equation (10) gives
$Y_{11}=Y_{22}$ and $Y_{13}^2=Y_{23}^2$. Thus one of the vectors
$(1,\pm1,0)$ in that basis is an eigenvector of $Y$.
Write $w$ for such a vector in the **original** coordinates.

For any fixed diagonal of $Y$, the condition $Yw\in\mathbb R w$
imposes two independent linear constraints on its three off-diagonal
entries, except when $w$ is proportional to a permutation of
$(1,\pm1,0)$ in the original coordinates. Indeed the map from these
entries to $Yw$ with diagonal zero has determinant of absolute value
$2|w_1 w_2 w_3|$. For support of size one the two constraints are
immediate. For $w=(1,a,0)$ with $a\ne0$, they are
$Y_{13}+aY_{23}=0$ and $(1-a^2)Y_{12}=a(Y_{11}-Y_{22})$.
The ordinary case gives $O(H^3 U)$ choices of $Y$ per $Z$, and
therefore costs $O(XR^{o(1)})$ by Section 9.1.

For the exceptional lines, up to permutation take $w=(1,\pm1,0)$.
The displayed constraints give $O(H^2 U^2)$ choices of $Y$.
In the eigenbasis description above,
$Z=wv^t+vw^t$ for a vector $v\perp w$, by taking $v$ proportional
to the other line with a suitable scale. Consequently, in original
coordinates $Z_{12}=Z_{33}=0$, $Z_{11}=-Z_{22}$ and
$Z_{23}=\pm Z_{13}$ with the same sign as in $w$.
There are only $O(HU)$ choices of such $Z$, so these terms also
cost $O(X)$.

### 9.3. Different characteristic polynomials

For $Z$ with a nonzero diagonal entry the answer follows directly:
multiply the first count of Section 9.1 by $O(X)$ for $Y$ and by
the coefficient bound to obtain $O(XM H^{-1} R^{o(1)})$.

For zero diagonal we need extra divisibility. Permute coordinates
so that $Z_{12}=u,Z_{13}=x,Z_{23}=0$. Denote the corresponding
entries of $Y$ by $r,s,t'$ and put

$$
 D_1=ur+xs,\qquad E_1=xr+us.
$$

From the identities preceding (10),

$$
 \Delta e=-D_1,\qquad
 4\Delta f=t'E_1-ur Y_{33}-xs Y_{22}.
 \tag{15}
$$

We count the off-diagonal tuples for fixed diagonals of $Y$.
The key factorization is

$$
 D_1+E_1=(u+x)(r+s),\qquad D_1-E_1=(u-x)(r-s).
$$

If either product vanishes there are $O(U^3)$ quadruples
$(u,x,r,s)$, so we may allow every $t'$. Otherwise each fixed
$D_1,E_1$ determines at most $R^{o(1)}$ quadruples by the divisor
bound. Thus $D_1=0$ costs only $O(U^2 R^{o(1)})$ such quadruples.
These cases contribute at most $O(U^4 R^{-1+o(1)})$ after summing
over $t'$ and applying the coefficient bound, since the polynomials
are different.

Suppose now $D_1\ne0$ and both products are nonzero. Each admissible
$k$ divides $D_1$ and satisfies $|D_1/k|\ll H$ by (9). There are
$R^{o(1)}$ such $k$. Once $k$ and the two matrices are fixed, the
two multipliers in (9) are determined. Since $k\mid\Delta f$, (15)
imposes a linear congruence on $t'$ modulo $|k|$ with coefficient
$E_1$. The number of possible $t'$ per $k$ is at most

$$
 \ll 1+U\frac{\gcd(k,E_1)}{|k|}
 \ll 1+UH\frac{\gcd(D_1,E_1)}{|D_1|}.
$$

The last ratio has small total weight:

$$
 \sum_{0<|D_1|\ll U^2}\ \sum_{|E_1|\ll U^2}
 \frac{\gcd(D_1,E_1)}{|D_1|}
 \ll U^2\sum_{1\le d\ll U^2}\frac{\tau(d)}{d}
 \ll U^2 R^{o(1)} .
$$

Indeed for each $D_1$ one may upper bound the gcd by the sum of
all common positive divisors and count multiples of each divisor
in the interval for $E_1$. Each $k$ carries weight $O(1/R)$.
Including the three diagonal coordinates of $Y$, the total for
zero diagonal $Z$ and different polynomials is therefore at most

$$
 R^{o(1)}\frac{H^3}{R}\left(U^4+U^3H\right)
 \ll R^{o(1)}XM H^{-3}.
$$

This proves (14). The proof uses weighted counts of ordered pairs
throughout and imposes no hypothesis on the distribution of primes.

## 10. Reproducing the finite checks

From the repository root run
`python paper/gross-minima/check_circle_v20.py` with standard
Python 3.9 or later. The [script](check_circle_v20.py) uses integer
orthogonality and rational arithmetic. It checks (3) as used in
the complete sums of Section 2 by inverting all predicted Fourier
modes against full residue counts for $1\le q\le9$, and computes
$C_q$ by Möbius inversion. The respective values are

$$
 1,\quad 1/32,\quad 2/243,\quad 5/16,\quad 4/3125,\quad
 1/3888,\quad 6/16807,\quad 9/512,\quad 164/19683 .
$$

For the six coordinates in $\{-1,0,1\}$ it checks the two
same-trace identities in Section 5 and translation by $I$ on
102,789 ordered pairs, of which 27,453 have singular difference.
These finite tests do not prove the analytic estimates or (8).
