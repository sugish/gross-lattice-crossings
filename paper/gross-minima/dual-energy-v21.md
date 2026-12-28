# Four dual norms on a sublattice

This estimate controls the actual fourth moment at a reduced denominator.
The index saving is important when that denominator is a proper divisor.
It does not estimate the sign of the full correlation.

## 1. An energy estimate

Write $Q(x,y)=b x^2-2u xy+a y^2$ positive definite with integer coefficients and
$\gcd(a,b,u)=1$, and set $R=\max(|a|,|b|,|u|)\ge 2$. For $2\le V$
with $V^2\le R$, let $\Lambda\subseteq\mathbb Z^2$ have cyclic quotient
of order $k\le V^2$. Let $W=\Lambda\cap[-V,V]^2$. For every $\varepsilon>0$,
$$
 \#\{w_i\in W: Q(w_1)+Q(w_2)=Q(w_3)+Q(w_4)\}
 \ll_\varepsilon V^{4+\varepsilon}/k. \tag{1}
$$
The implied constant is uniform in the form and the lattice. In the application, $k$ need not be squarefree.

**Proof.** We allow a factor $V^{o(1)}$ in $\lesssim$. Put
$X=[w_1,w_2]$, $Y=[w_3,w_4]$ and $S=XX^t-YY^t$. Then
$$
 bS_{11}-2uS_{12}+aS_{22}=0,\qquad |S_{ij}|\ll V^2.
$$
There are $O(V^2)$ choices of $S$. Indeed the primitive normal has
length at least $R/2$ since $\gcd(b,2u,a)\le2$. The plane lattice
has this covolume by extending a kernel basis by a vector on which the
primitive linear form takes value one. Its first minimum is at least one.
Hence the count is $O(1+V^2+V^4/R)$. Here and below the planar bound
$O(1+L/\lambda_1+L^2/\mathrm{covol})$ in a disk of radius $L$
follows by slicing parallel to a shortest vector. The spacing of the
lines is the covolume divided by $\lambda_1$. When $L<\lambda_1$
the origin is the only point.

If all four columns lie on a line, write them as multiples of a common
primitive integer direction $v$ of length comparable to $J$ in a dyadic
range. Since $Q(v)>0$, the scalar equation is equality of two sums of two
squares. There are $\lesssim (V/J)^2$ solutions per direction by the
divisor bound, including the zero solution. Summing over $O(J^2)$
directions in each range costs $\lesssim V^2\le V^4/k$.

We can thus assume $W$ spans the plane. Then $|W|\ll V^2/k$ by the
same slicing bound, since $k\ll V\lambda_1$ by taking a vector of
$W$ independent of a shortest one. If $S=0$, fix $X$. Each row of
$Y$ has prescribed squared length, so there are $\lesssim 1$ choices
by the two-squares bound. This costs $\lesssim V^4/k^2$.

Now fix $S\ne0$. Write $J_0=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Permuting the columns of $Y$ and changing their signs leaves $S$
unchanged. We can do this so that for
$$
 A=X+Y,\quad B=X-Y,\quad M=AB^t=S+jJ_0
$$
we have $h=|\det A|>0$ and $|j|\le 2h$. Indeed let $h$ be the
largest such absolute determinant. With the column order fixed, the
four sign choices expand the determinant as
$$
 \det(x_1,x_2)+s\det(y_1,x_2)+t\det(x_1,y_2)+st\det(y_1,y_2).
$$
Averaging against $1,s,t,st$ bounds each displayed minor by $h$.
Exchanging the two columns of $Y$ handles the two missing minors.
They cannot all vanish. The skew coefficient of $YX^t-XY^t$ is
a sum of two such minors. Multiplying counts by at most eight
recovers all original orders and signs.

Both $h$ and $j$ are divisible by $k$ because all columns lie in
$\Lambda$. Put $h=kn$, $j=kz$. For fixed $n,z$, count possible
column lattices of $A$ inside $\Lambda$ of relative index $n$ that
contain both columns of $M$. For each such lattice there are
$O(V^2/(kn))$ possible ordered short bases $A$. To see this, put
the longer member in a dyadic shell of radius $L\ll V$. The lattice
has two independent vectors of length $O(L)$, so the slicing bound
gives $O(L^2/(kn))$ choices for the longer one. For each sign of the
determinant the other member is fixed modulo this vector and has only
$O(1)$ choices. Sum the geometric series over $L$. Then $B$ is
determined by $M$ and $A$, including when $M$ is singular.

We detail the relative index count. By Smith reduction choose an
oriented unimodular coordinate change $P$ carrying $\Lambda$ to
$\operatorname{diag}(1,k)\mathbb Z^2$. Its entries may be taken
polynomial in $k$. For instance start with a triangular basis of
entries at most $k$. One can add a multiple of the second column to
the first, choosing this multiple modulo each prime dividing $k$ to
make the new first column nonzero there, and using CRT. This is possible
because the quotient is cyclic. Any common divisor of that column
divides $k$, so it is primitive. A Bézout transformation sends it to
the first coordinate vector. The second coordinate of the other
column then has absolute value $k$.

Since $P J_0 P^t=J_0$, write
$$
 PSP^t=\begin{pmatrix}a_0&kb_0\\kb_0&k^2c_0\end{pmatrix},\qquad
 M_*=\operatorname{diag}(1,1/k)PMP^t
   =\begin{pmatrix}a_0&k(b_0+z)\\b_0-z&kc_0\end{pmatrix}.
$$
The divisibilities follow from $S=XX^t-YY^t$. Right multiplication
by $P^t$ preserves the column lattice. For
$g=\gcd(n,\operatorname{content}(M_*))$ there are $\lesssim g$
possible lattices. Indeed by Smith reduction the columns in suitable
coordinates generate a group containing
$(\operatorname{content}(M_*),0)$. An index $n$ lattice in triangular
form with columns $(d,0),(b',n/d)$ must have $d\mid g$ and
$0\le b'<d$. Sum $d$ over $d\mid g$. This argument includes rank one.
We have the restrictions
$$
 g\mid G=\gcd(a_0,2kb_0,kc_0),\qquad z\equiv b_0\pmod g,\qquad g\mid n.
$$
Here $G>0$ is fixed for this $S$, polynomially bounded in $V$.

If $\det M=\det S+k^2 z^2\ne0$, then $kn\mid\det M$, leaving
$\lesssim 1$ choices of $n$ per $z$. In $L\le n<2L$ we have
$|z|\le4L$ and $g\le 2L$. Summing the basis bound with the lattice
count in this shell costs at most
$$
 \lesssim \frac{V^2}{kL}
 \sum_{\substack{g\mid G\\g\le2L}} g(1+L/g)
 \lesssim V^2/k.
$$
For $\det M=0$ there are at most two possible $z$. Now sum first
over $g\mid G$ and then over $n$ in the shell divisible by $g$.
This gives the same estimate. There are logarithmically many shells.
Thus every nonzero $S$ costs $\lesssim V^2/k$ in the spanning case.
Together with the plane count and the two exceptions, this proves (1).

## 2. The fourth moment at every high denominator

Return to the [primitive blocks and parity tests](diagonal-v20.md#1-parameters-and-coefficients).
Here the local $R$ is comparable to the coefficient height. For
$0<\beta<1$, $h\asymp R^{-\beta}$ and $d\mid D$ put $k=D/d$.
For the high denominators $d>U^2H^\tau$ one has $k\ll h^{-1}H^{-\tau}$.
With $A_C$ the single-block coefficient defined in that note,
$$
 \sum_{j\bmod d}^{*}|A_C(j/d)|^4
 \ll_\varepsilon R^\varepsilon\,\frac{h^2}{d k}. \tag{2}
$$
In particular the right side is independent of the divisor choice.

Use the [parity Poisson formula](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors).
Let $F=\operatorname{adj}C$, $e$ an integer vector with $A=Q(e)$
a unit modulo $D$, and $s(w)=e^tFw$. The form $Q$ here is $Q_C$.
Every contributing $w$ has a unique $r\bmod D$ with
$s(w)\equiv 2Ar\bmod D$ and $k\mid r$. Thus
$\Lambda=\{w:k\mid s(w)\}$ has cyclic quotient of order $k$
because $s(e)$ is a unit modulo $k$. Apart from a Gauss factor of
absolute value $d^{-1/2}$, the sum at $j$ is
$$
 \sum_{w\in\Lambda} W(w)
 e_d\left(-\overline{2j}\, A(r/k)^2\right),\qquad
 |W(w)|\ll_L h(1+\sqrt h\,|w|)^{-L}.
$$
The weights include the parity sign and do not depend on $j$.
Truncate at $V=h^{-1/2}R^\delta$ with an arbitrarily small fixed
$\delta>0$ such that $\beta+2\delta<1$. The discarded tail is
smaller than any fixed inverse power by increasing $L$.

The map $j\mapsto-\overline{2j}$ permutes units. Extend the fourth
moment of the inner sum to all residues, then use orthogonality.
The resulting additive congruence between four values $A(r/k)^2$
modulo $d$ implies equality of the two sums of $Q(w)$ over the
integers. Indeed multiplication by $4k^2$ gives the congruence
modulo $D$ since $D\mid k^2d$ and $Q(w)\equiv4Ar^2\bmod D$.
Each sum is $O(RV^2)=o(D)$. This argument never divides by $k$ in
a residue ring. By (1) the cost is
$\lesssim d^{-2} d h^4 V^4/k$. Taking $\delta$ sufficiently small
in terms of $\varepsilon$ proves (2).
