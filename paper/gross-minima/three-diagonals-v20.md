# A shared entry with three different diagonal values

The obstruction to an unweighted estimate in [the mixed moment](mixed-v20.md)
persists for pairs sharing **exactly one** diagonal entry. The proof below
uses a saving for families with both diagonals fixed. It does not bound the
remaining signed sum for arbitrary pairs.

## 1. Statement and normalization

Fix $4/5<\beta<6/7$, and take $0<\epsilon,\tau<(5\beta-4)/100$. Put
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad
 T=H^2U,\quad N=R U^2,\quad Q=U^2 H^\tau .
$$
Let $n_0$ be an integer within $N+1$ of $R^3/2$.
With $e(x)=\exp(2\pi i x)$ and $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$
extended continuously to zero, set
$$
 \langle f,g\rangle=\frac1{8N}\Re\sum_{n\in\mathbb Z}
 \operatorname{sinc}^2((n-n_0)/(8N)) f(n)\overline{g(n)} .
$$
Write $\lesssim$ for an upper bound allowing $R^{o(1)}$.

Choose a sufficiently small fixed $c>0$. Take the primitive blocks
$C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$, with
$a,b$ even and $u$ odd, in
$$
 0<a-R<cH,\qquad 2cH<b-R<3cH,\qquad cU<u<2cU .
$$
Write $D=ab-u^2$ and $Q_C(v)=v^t(\operatorname{adj}C)v$. Fix a nonnegative
smooth compactly supported $\phi$ equal to one on $[c,2c]^2$. Let $F_C(n)$
count vectors $v$ with both entries odd and $2n+Q_C(v)=0\bmod D$,
weighted by $\phi(v/U)$. Write
$$
 F_C=P_C+M_C+G_C
$$
by splitting its Fourier expansion into reduced denominators $d\le U$
(including the constant), $U<d\le Q$, and $d>Q$, respectively.
At $j/d$ for $d\mid D$ the coefficient is
$$
 A_C(j/d)=D^{-1}\sum_{v\ {\rm odd}}\phi(v/U)
              e_d(j\overline 2 Q_C(v)),\qquad e_d(t)=e(t/d).
$$
The bar denotes inversion modulo the relevant odd modulus.

**Proposition.** There is a subset of $\asymp T$ blocks whose minors
occur only once in the original box. For its ordered pairs
$\mathcal A_1$ with the same $a$ but different $b,b'$, put
$S_{CC'}=R^2\langle G_C,G_{C'}\rangle$. Then
$$
 |\mathcal A_1|\asymp T^2/H,\qquad
 \sum_{\mathcal A_1} S_{CC'}\gg R^2 Th,\qquad
 \frac{\sum_{\mathcal A_1}(S_{CC'})_+^2}{T^2 U}\gg\frac{H}{Th}.
 \tag{T1}
$$
In particular, assigning $0<\omega_{CC'}\ll H^\kappa$ on these pairs,
with any fixed $\kappa<1$, is insufficient for a bound
$\sum (S_{CC'})_+^2/\omega_{CC'}\lesssim T^2 U$ throughout this range,
whatever positive weights are assigned to pairs sharing two entries. Indeed
$H^{1-\kappa}/(Th)$ grows by a power for $\beta$ sufficiently close
to $6/7$. This assertion concerns a sufficient moment condition.
It gives no obstruction to the Haar asymptotic itself.

## 2. A subset and its full counts

Impose $(ab,u)=1$. This leaves $\gg T$ blocks. Among the prescribed
parities the fraction lost to common odd prime divisors of $a,u$ or
$b,u$ is at most $2\sum_{p\ge3,\ p\ {\rm prime}}p^{-2}+o(1)<1$.
Indeed one counts odd $u$ and even diagonals in progressions up to
$p\ll U$, with total relative rounding error $O_c((\log R)/H)$.
Remove also all repeated minors. If $ab=a'b'$ then
$a+b-a'-b'=O(H^2/R)=o(1)$, so the two diagonal intervals and the
positive sign of $u$ force identical blocks at the same minor.
Otherwise factoring $(u-u')(u+u')=ab-a'b'$ costs $\lesssim H^4=o(T)$
ordered collisions in the entire box.

Set
$$
 K=R^2/Q,\qquad J=\sqrt U R^{-\epsilon},\qquad V=h^{-1/2}R^\epsilon .
$$
For every divisor $k\ge K/2$ of $D$ require the lattice
$\Lambda_k=\{w\in\mathbb Z^2:k\mid(\operatorname{adj} C)w\}$ to have
shortest nonzero length at least $J$. This costs $o(T)$ blocks.
In fact, write a shorter vector as $m(x,y)$ with $(x,y)=1$, $m>0$.
Then $r=k/(k,m)\ge K/(2m)$ divides $b x^2-a y^2$ by the two
coordinate congruences. The integer is nonzero since equality would
give $\big||x|-|y|\big|\ll hJ=o(1)$ and hence $a=b$.
For fixed $a,b,m,x,y$ the divisor bound gives $\lesssim1$ choices of
$r$, each fixing $u$ modulo $r$ since $(x,y)=1$. Thus the loss for
each $a,b$ is at most
$$
 \lesssim\sum_{m\le J}(J/m)^2(1+U m/K)
 \lesssim J^2(1+U/K)=o(U)
$$
since $K/U$ grows by a power. No squarefreeness is required.

Use this subset henceforth. A fixed $a$ leaves $O(HU)$ blocks,
and a fixed $a,b$ leaves $O(U)$. Cauchy over $O(H)$ choices of $a$
therefore gives $|\mathcal A_1|\asymp T^2/H$, since same-$b$ pairs
number $O(TU)$. For $C=(a,b,u)$ and $C'=(a,b',x)$ in $\mathcal A_1$,
each odd $y\in(cU,2cU)$ supplies
$$
 2n=(ab-u^2)b'-(bx^2-2uxy+ay^2)
    =(ab'-x^2)b-(b'u^2-2xuy+ay^2).
$$
The vectors $(x,y),(u,y)$ have weight one. All three diagonal entries
$a,b,b'$ are distinct. As $n=R^3/2+O(cN)$, the sinc weight is bounded
below. Repetitions of $n$ still give different pairs of vectors. Thus
$$
 \sum_{\mathcal A_1}\langle F_C,F_{C'}\rangle
 \gg (T^2/H)U/N=Th .
 \tag{T2}
$$

## 3. Very small denominators

Uniformly for $0<|n|\le R^{30}$ and each fixed $a$,
$$
 \sum_{C:\,a\ {\rm fixed}} |P_C(n)|\lesssim HU h=Th/H=o(1).
 \tag{T3}
$$
To see this, sum the reduced numerators at a given $d\le U$ by
Möbius inversion. A divisor $l\mid d$ costs at most $l/D$ times the
weighted count of $2n+Q_C(v)=0\bmod l$. Since $(a,D)=1$, this is the
square congruence $(ay-ux)^2=-2an\bmod l$ for $v=(x,y)$.
There are $\lesssim\sqrt{(n,l)}$ roots by prime-power lifting and
$O(U^2/l)$ vectors per root. Therefore
$|P_C(n)|\lesssim h\sum_{r\mid(n,D),\ r\le U}\sqrt r$.
For a given $r\le U$, at most $\lesssim HU/r$ blocks in the group
have $r\mid D$, since $u^2=ab\bmod r$ has $\lesssim1$ roots when
$(ab,u)=1$ and $r\mid D$. Summing over $r\mid n$ proves (T3).

The weighted mean $\langle F_C,1\rangle$ is $O(h)$, since the
nonconstant frequencies are at distance at least $1/D$ from zero
and the Fourier kernel vanishes outside $\Delta=1/(8N)$ modulo one.
Indeed its coefficients in the spatial variable are those of the
periodized triangle, as in [(5) of the denominator reduction](diagonal-v20.md#4-an-exact-spacing-identity).
By nonnegativity, (T3) and this mean, replacing $F_C$ by $F_C-P_C$
on both sides of the inner products in (T2) costs $o(Th)$ in total.
The mixed products cost $\lesssim (Th)(HUh)$ and the products of two
small terms cost $\lesssim H(HUh)^2=(Th)(HUh)$.
For the omitted $n$, the trivial bounds $F_C\ll U^2$ and
$|P_C|\lesssim hU$ suffice. At zero the sinc square is $O(h^2)$, so
the relative error is $\lesssim (T^2/H)U^2(hU)h^2/(NTh)=R^2h^4$.
Beyond $R^{30}$ the normalized weight has total mass $O(N/R^{30})$.

## 4. The intermediate range

Use subscripts $a$ or $ab$ for sums over the retained blocks with
these entries fixed. We claim
$$
 \sum_a\|M_a\|^2+\sum_{a,b}\|M_{ab}\|^2\lesssim Th\, E,\qquad
 E=h(V/J)(1+V^2/K)H^{1+2\tau}.
 \tag{T4}
$$
Here are the coefficient details. Put $s(v)=ay-ux$. The parity
Poisson expansion [in the Haar proof, §3](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
gives, for $D=kd$ and $r_w=\overline{2a}\,s(w)\bmod D$,
$$
 A_C(j/d)=\frac{\zeta_{C,j,d}}{\sqrt d}
  \sum_{w\in\Lambda_k} W_C(w)
       e_d(-\overline{2j}\,a(r_w/k)^2),\qquad
 |W_C(w)|\ll_L h(1+\sqrt h\,|w|)^{-L}.
$$
Here $|\zeta_{C,j,d}|=1$ and the weights are independent of $j$.
Indeed the Gauss completion requires $k\mid r_w$, equivalent to
$k\mid(\operatorname{adj} C)w$ since $a$ is a unit. In particular
$|A_C(j/d)|\ll d^{-1/2}$ for every $d$. Truncating at $V$ costs an
arbitrarily small inverse power. For $d\le Q$ we have $k\ge K/2$ for
large $R$. The lattice $\Lambda_k$ has index $k$ by surjectivity of
$s\bmod k$. Its points up to $V$ number
$O(1+V/J+V^2/k)=O(V/J)$ by slicing along a shortest vector.
The last inequality uses $V^2/K=R^{2\epsilon}H^\tau\ll V/J$.

When two inverse-phase coefficients $a(r_w/k)^2$ agree modulo $d$,
their norms $Q_C(w)\equiv4a r_w^2\bmod D$ agree modulo $D$,
even if $(k,d)>1$. These norms are $O(RV^2)=o(D)$, so they agree
as integers. For each nonzero norm fix one such $w_0$. All
$\det(w_0,w)$ are multiples of $k$ with magnitude at most $V^2$,
and each determinant defines a line meeting the ellipse in at most
two points. The zero norm has one point. Orthogonality over inverse
numerators, extending from units to all residues after dropping the
common unit phase, now gives
$$
 \sum_j^*|A_C(j/d)|^2\lesssim h^2(V/J)(1+V^2/K).
$$

At fixed $a$, a repeated fraction of denominator $d>U$ costs at most
$\lesssim\min(H,1+U^2/d)$ in Cauchy. Indeed $u^2=ab\bmod d$ has
$\lesssim 1$ roots for each $b$, and the distinct minors are in an
interval of length $O(U^2)$. In a dyadic range $d\asymp X$, the
spacing cost after grouping is $O(1+X^2/N)$ by the triangular kernel.
The product of these costs is $\lesssim H^{1+2\tau}$ since
$X\le Q$ and $Q^2/N=H^{1+2\tau}$. The same bounds hold at fixed
$a,b$. Summing over blocks, divisors and dyadic ranges proves (T4).

## 5. A fourth-moment saving at fixed $a,b$

We prove
$$
 \sum_{a,b}\|G_{ab}\|^2\lesssim Th\, U/\sqrt H.
 \tag{T5}
$$
In the triangular kernel bound each coefficient product by half the
sum of the two squares, assigning each square its own neighbor count.
A label $\theta=j/d$, $d>Q$, can interact only with labels within
$\Delta$ on the circle. Each block in its group contributes at most
one, because $D'\Delta=o(1)$. Its parameter $u'$ must satisfy
$\|(ab-u'^2)\theta\|_{\mathbb R/\mathbb Z}\ll1/H$.
Take $Y=\lfloor c_0 H\rfloor$ with $c_0>0$ sufficiently small.
The distance indicator is bounded by a constant times
$Y^{-2}|\sum_{1\le l\le Y}e(l(ab-u'^2)\theta)|^2$, by keeping all
these phases within a fixed small arc on the indicated set. Sum over
the full integer interval $\mathcal U=(cU,2cU)\cap\mathbb Z$.
Expanding gives the neighbor bound
$$
 \ll U/H+Y^{-1}\sum_{1\le m<Y}|Z_m(\theta)|,\qquad
 Z_m(\theta)=\sum_{u'\in\mathcal U}e(m u'^2\theta).
$$

For $g=(m,d)$ orthogonality gives
$$
 \sum_{j\bmod d}|Z_m(j/d)|^4\lesssim d\,U^2 g.
$$
Indeed the count after division by $d$ is of
$x^2+y^2-z^2-w^2=l d/g$ in $\mathcal U^4$. There are $O(g)$ choices
of $l$ since $d>U^2$. For a fixed $l$ and given $x,z$, factor
$(y-w)(y+w)=l d/g-x^2+z^2$. Nonzero right sides cost a divisor
bound. For a zero right side there are $O(U)$ pairs $x,z$ and then
$O(U)$ pairs $y,w$. This proves the estimate including all common factors.

For one block we have $\sum_j^* |A_C(j/d)|^2\lesssim h$. Indeed the
mass on the full $D$ grid is at most $O(1/D)$ times the number of
pairs with equal norms modulo $D$, which is $\lesssim U^2$ by
[(2)–(4) of the denominator reduction](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction).
Applying Hölder with the weights $|A_C|^2$, then using
$|A_C|^2\ll 1/d$ from §4, gives
$$
 \sum_j^* |A_C(j/d)|^2 |Z_m(j/d)|
 \lesssim h^{3/4} (U^2g)^{1/4}.
$$
Also $Y^{-1}\sum_{1\le m<Y}(m,d)^{1/4}\le\sum_{r\mid d}r^{-3/4} \lesssim1$. The neighbor cost per block and divisor is therefore
$\lesssim h U/H+h^{3/4}U^{1/2}\ll h U/\sqrt H$, since $U^2h=H^2$.
Summing over all blocks and their divisors proves (T5).

## 6. The cross terms

For any of the sums write
$$
 B(Z)=\sum_a\|Z_a\|^2-\sum_{a,b}\|Z_{ab}\|^2
     =\sum_{\mathcal A_1}\langle Z_C,Z_{C'}\rangle .
$$
By (T2)–(T3), $B(G+M)\gg Th$. If $B(G)\ge Th$ there is nothing
to prove. Otherwise (T5) bounds both sums of squares for $G$ by
$\lesssim Th\,U/\sqrt H$. Cauchy and (T4) give
$$
 |B(G+M)-B(G)|\lesssim Th\left(E+\sqrt{EU/\sqrt H}\right)=o(Th).
$$
Indeed
$$
 EU/\sqrt H\ll R^{4\epsilon}H^{3\tau}\sqrt{Th/H}
 \asymp R^{4\epsilon+3\tau(1-\beta)-(5\beta-4)/4}
$$
saves a power by the choice of $\epsilon,\tau$. Thus $B(G)\gg Th$ in
both cases. Multiplying by $R^2$ and applying Cauchy to the positive
parts gives (T1). The saving in (T5) for two fixed diagonals does not
establish cancellation at the scale required for the full mixed moment.
