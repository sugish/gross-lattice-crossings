# A fourth-moment constant at the full denominator

The [dual energy estimate](dual-energy-v21.md) admits an asymptotic
version for the full denominator of almost every block. The main term
counts all rational orthogonal changes of the two **dual columns**.
It includes changes with denominators greater than one.

## 1. The formula

Use the [primitive blocks and coefficients](diagonal-v20.md#1-parameters-and-coefficients).
Fix $0<\beta<1$, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$,
$V=R/U=h^{-1/2}$ and $T=H^2U$. The block
$C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$
is primitive, with $a,b=R+O(H)$ even and $u=O(U)$ odd. Put
$F=\operatorname{adj}C$, $D=\det C=R^2+O(U^2)$ and $Q(w)=w^tFw$.
For a fixed parity $\epsilon\in\{0,1\}^2$ and a fixed Schwartz test
$\phi$ on $\mathbb R^2$ write
$$
 A_C(j/D)=\frac1D\sum_{v\equiv\epsilon\ (2)}\phi(v/U)
       e_D(j\overline 2\,Q(v)),\qquad e_D(t)=\exp(2\pi i t/D).
$$
Here $\varphi$ denotes Euler's totient. For a real matrix
$X=[x_1,x_2]$ with columns $x_1,x_2$ let $\Psi(X)=\phi(x_1)\phi(x_2)$.
For $\sigma\in O_2(\mathbb Q)$ let
$$
 \Lambda_\sigma=\{v\in\mathbb Z^{1\times2}:v\sigma\in\mathbb Z^{1\times2}\},
 \qquad q_\sigma=[\mathbb Z^2:\Lambda_\sigma].
$$
Use ordinary Lebesgue measure on the four entries. Define
$$
 \mathcal J(\phi)=
 \sum_{\sigma\in O_2(\mathbb Q)}q_\sigma^{-2}
 \int_{\mathbb R^{2\times2}}\Psi(X)\overline{\Psi(X\sigma)}\,dX .
$$

**Theorem.** Set $\gamma=\min\{\beta,(2-\beta)/8,1-\beta\}$.
The series converges absolutely. Outside $O(TR^{-\gamma})$ blocks,
uniformly in the parity, for every $\varepsilon>0$,
$$
 \frac{D^2}{\varphi(D)h^2}
       \sum_{j\bmod D}^{*}|A_C(j/D)|^4
   =\frac1{16}\left(\frac{R^2}{D}\right)^2\mathcal J(\phi)
       +O_{\phi,\varepsilon}(R^{-\gamma+\varepsilon}).
 \tag{F1}
$$
The star restricts to units. The factor $(R^2/D)^2=1+O(h)$ may be
replaced by one at the stated precision. The same error holds in mean
absolute value after summing over the box and dividing by $T$.
At $\beta=6/7$ we can take $\gamma=1/7$. The result is at a single
block's full denominator, and does not evaluate a product from
different blocks. The proof below is on paper.

## 2. From unit frequencies to Gram differences

Write $P=RF/D$, so both singular values of $P$ are bounded above
and away from zero, and $\det P=R^2/D$. Use the Fourier transform with
kernel $\exp(-2\pi i\,x\cdot y)$, with the entrywise inner product for
matrices. By the [parity Poisson formula](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors),
for a unit $j$,
$$
 A_C(j/D)=\frac{U^2}{4D\sqrt D}\,\zeta_j
 \sum_{w\in\mathbb Z^2}(-1)^{\epsilon^tFw}
    \widehat\phi(Pw/(2V))\, e_D(-\overline{8j}\,Q(w)),\qquad
 |\zeta_j|=1. \tag{F2}
$$
To recall why there is no extra condition on $D$, choose $e$ with
$A=Q(e)$ a unit modulo $D$ by primitivity and CRT. The associated
residue $r$ is fixed by $e^tFw\equiv2Ar\bmod D$. Then
$Q(w)\equiv4Ar^2\bmod D$ by the binary determinant identity.
Completing the square gives $-\overline{2j}Ar^2$ in the exponent,
and $(Fw-2rFe)/D$ reduces to $Fw$ modulo two. This gives (F2)
also for nonsquarefree $D$.

For integer matrices $X=[w_1,w_2]$, $Y=[w_3,w_4]$ put
$$
 S=XX^t-YY^t,\qquad n=\operatorname{tr}(FS)=bS_{11}-2uS_{12}+aS_{22}.
$$
Let $c_D(n)=\sum_{j\bmod D}^{*} e_D(jn)$. The map
$j\mapsto-\overline{8j}$ permutes the units. Expanding (F2), the left
side of (F1) equals
$$
 \frac{(\det P)^4}{256 V^4}\sum_{X,Y}
 (-1)^{\epsilon^t F\sum_i w_i}\,
 \widehat\Psi(PX/(2V))\overline{\widehat\Psi(PY/(2V))}
 \frac{c_D(n)}{\varphi(D)}. \tag{F3}
$$
When $S=0$, its two diagonal entries modulo two give
$\sum_i w_i\equiv0\bmod2$. Both the sign and the normalized Ramanujan
sum are then one.

## 3. Excluding short relations

Put $L=c\min(V^2,U^{1/4})$ for a sufficiently small fixed $c>0$
depending on the box. Discard a block if its relation plane
$$
 b p-2u t+a q=0
$$
contains a nonzero integer triple of length at most $L$.
If $t\ne0$, fixing $a,b$ and the triple determines $u$, costing
$O(H^2L^3)$ blocks. If $t=0$, then
$R|p+q|\ll HL$. As $HV^2=R$, the choice of $c$ forces $p+q=0$,
so $a=b$ and the cost is $O(HU)$. Thus the discarded count is
$$
 \ll T(L^3/U+1/H)\ll TR^{-\gamma}. \tag{F4}
$$
The normal $(b,-2u,a)$ has content at most two, so the integer
plane lattice has covolume comparable to $R$. For each fixed $n$
the possible triples form a translate of that lattice or the empty set.
In a box of side $O(W^2)$ their number, on the retained blocks, is
$$
 \ll 1+W^2/L+W^4/R . \tag{F5}
$$
This follows by slicing along a shortest vector as in
[the energy proof](dual-energy-v21.md#1-an-energy-estimate).
For arbitrary blocks one can replace $L$ by one.

## 4. All nonzero Gram differences

Here $\lesssim$ allows $R^{o(1)}$. On $\max(|X|,|Y|)\le W$,
each fixed $S\ne0$ occurs at most $\lesssim W^2$ times.
For columns spanning the plane this is the fixed-$S$ argument of
[the energy estimate](dual-energy-v21.md#1-an-energy-estimate) at
index one. It uses only $S\ne0$ and the size bound on $S$, so applies
also for $n\ne0$. For collinear columns the image of the nonzero $S$
fixes the primitive direction up to sign. Choose the first two scalar
multiples in $O(W^2)$ ways. The sum of the squares of the other two is
then prescribed, giving a divisor bound, including one choice at zero.

First suppose $n=0$ and $S\ne0$. By (F5) the cost before the prefactor
in (F3), with the two Fourier weights bounded by a constant, is
$$
 \lesssim W^2+W^4/L+W^6/R .
$$
For $0<|n|\ll RW^2$ and $1\le W\le\sqrt R$ use (F5) with $L=1$.
This gives $\lesssim W^4$ pairs per $n$. The elementary bounds
$$
 |c_D(n)|\le (D,n),\qquad
 \sum_{1\le n\le X}(D,n)\le X\tau(D)
$$
follow respectively from the prime-power Ramanujan formula and summing
over common divisors. Thus this range costs
$\lesssim R W^6/\varphi(D)\lesssim W^6/R$ before the prefactor.
No primality assumption on $D$ enters this step.

Use the central box $W=V$ and successive dyadic shells $W=2^j V$.
For $j\ge1$ multiply the bounds by $O_M(2^{-jM})$ for arbitrary
fixed $M$, by Schwartz decay. Shells past $\sqrt R$ are negligible
to arbitrary power by the trivial $O(W^8)$ count and $\beta<1$.
After division by $V^4$, the total error is
$$
 \lesssim V^{-2}+L^{-1}+V^2/R\ll R^{-\gamma}. \tag{F6}
$$
With $L=1$ this argument gives an $R^{o(1)}$ bound on arbitrary
blocks, enough for the mean assertion together with (F4).

## 5. Equal Grams and rational orthogonal matrices

For $S=0$, if $X$ has rank below two then $X$ and $Y$ have the same
column span because $\operatorname{im}(XX^t)=\operatorname{im}X$.
For a primitive direction of length comparable to $J$ there are
$\lesssim (W/J)^2$ quadruples of scalar multiples in a box of size $W$,
by equality of two sums of two squares. Summing over $O(J^2)$ directions
in each dyadic range and adding the all-zero pair costs $\lesssim W^2$.
After the Schwartz summation and normalization this is $\lesssim V^{-2}$.

For invertible $X$, equality of Grams is equivalent to
$Y=X\sigma$ for the unique $\sigma=X^{-1}Y\in O_2(\mathbb Q)$.
The two rows of $X$ must belong to $\Lambda_\sigma$. Its index $q$
is the least positive denominator of $\sigma$. Indeed if $l$ is the
least denominator, $l\sigma$ is integral with determinant $\pm l^2$
and content one. A prime dividing all entries would divide $l$ by
the determinant and contradict minimality. The Smith factors are
$1,l^2$, giving index $l$ for the congruence $v(l\sigma)=0\bmod l$.
There are $O_\varepsilon(q^\varepsilon)$ matrices of index $q$:
the first row of $q\sigma$ represents $q^2$ by two squares and the
second row has at most two choices. Cauchy–Schwarz on the integrals
now proves absolute convergence of $\mathcal J(\phi)$.

The row lattice is invariant under a quarter turn $J$ since
$J\sigma=(\det\sigma)\sigma J$. A shortest vector and its quarter
turn generate the whole lattice. Otherwise reducing a point to the
centered square gives a nonzero shorter vector. Hence it is a rotated
square lattice of mesh $\sqrt q$. The four entries of $X$ therefore
range over a rotated copy of $\sqrt q\,\mathbb Z^4$.

For $q\le V^2$ temporarily include singular $X$ in this grid.
In a box of size $W\ge V$ there are
$\lesssim W^2/q$ singular matrices, by rotating and scaling both
rows back to the standard lattice. Indeed choose one common primitive
direction of length comparable to $J$ for the two rows, then two
multiples of size $O(W/(J\sqrt q))$. Summing over $J$ and including
zero gives the bound. Over all $\sigma$ with $q\le V^2$ and after
Schwartz summation, the correction costs $\lesssim V^2$ before
normalization. For $q>V^2$ keep only invertible $X$. Their total
absolute weight per $\sigma$ is $O_M((V/\sqrt q)^M)$ for any $M>4$
by summing over nonzero grid points. Summing over these $\sigma$
costs $\lesssim V^2$ as well.

For each $q\le V^2$ apply Poisson summation on the rotated grid to
$$
 G_\sigma(Z)=\widehat\Psi(PZ)\overline{\widehat\Psi(PZ\sigma)} .
$$
Its Schwartz seminorms are uniformly bounded. The sum of
$G_\sigma(X/(2V))$ on the full grid is
$$
 \frac{(2V)^4}{q^2}\left(\int G_\sigma(Z)\,dZ+
           O_M((\sqrt q/V)^M)\right)
$$
for arbitrary $M>4$. The total error over $\sigma$ is $\lesssim V^2$.
Extending the main series to $q>V^2$ also costs $\lesssim V^2$, since
$\sum_{q>V^2}q^{-2+\varepsilon}\ll_\varepsilon V^{-2+2\varepsilon}$
for $0<\varepsilon<1$.

Left multiplication by $P$ acts on each of the two columns.
The change of variables has Jacobian $(\det P)^2$. Right multiplication
by $\sigma$ is orthogonal and commutes with the Fourier transform.
Plancherel therefore gives
$$
 \int G_\sigma(Z)\,dZ=(\det P)^{-2}
       \int\Psi(X)\overline{\Psi(X\sigma)}\,dX .
$$
Combining with (F3) yields
$(\det P)^4(2V)^4(\det P)^{-2}/(256V^4)=(R^2/D)^2/16$.
This proves (F1).

## 6. A normalization check

For $\phi(x)=\exp(-\pi |x|^2)$ the integral for every $\sigma$ is
$\int_{\mathbb R^4}\exp(-2\pi |X|^2)\,dX=1/4$. Thus the limiting
normalized fourth moment is
$$
 \frac1{64}\sum_{\sigma\in O_2(\mathbb Q)}q_\sigma^{-2}
 =\frac18\prod_{p\equiv1\ (4)}\frac{1+p^{-2}}{1-p^{-2}} .
$$
Indeed a primitive first row of $q\sigma$ has squared length $q^2$.
It rules out even $q$ and primes $3\bmod4$ dividing $q$. At each
split prime the Gaussian integer represented by the row must take
the entire exponent from one of the two conjugate factors, giving
two choices. The four units and two choices of the second row give
$8\cdot2^{\omega(q)}$ matrices at each admissible $q$, including
eight at $q=1$.

## 7. Reproducing the finite checks

Run the [standard-library script](check_four_main_v21.py) from the repository root.

```sh
python -I -B -S paper/gross-minima/check_four_main_v21.py
```

A successful run prints the following lines.

```text
Gaussian checks: 40 (12 with nonsquarefree D), max error < 1e-11
Orthogonal matrices through denominator 1024: 2584
Partial Gaussian constant: 0.1391707886
```

For ten blocks and all four parities, the first check compares the
normalized sum in (F1) computed directly with the Ramanujan expression
(F3). Both use floating point and truncate the Gaussian on boxes of
radii $\lceil8U\rceil$ and $\lceil24V\rceil$, respectively. The
reported tolerance tests their agreement. The second check enumerates
primitive first rows by integer arithmetic and verifies the predicted
multiplicity separately at each denominator. The last line sums the
Gaussian series only through that cutoff. The exact identity (F3),
the limiting constant and the error estimate in (F1) follow from the
proof above.
