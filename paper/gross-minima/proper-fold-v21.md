# Folding proper reduced denominators

We extend [the folded estimate](folded-v21.md#1-statement) to **every
pair of coprime reduced denominators above the cutoff**, including
proper divisors. Their parent determinants can share prime factors.
There is no assumption on the gcd between a denominator and its
quotient in the determinant.

Use the notation, box, smooth test, and centre in that estimate. Take
$1/2<\beta<6/7$, $H=Rh$, $U=R\sqrt h$, $B=U^2$, $T=H^2U$,
$N=RB$, $h\asymp R^{-\beta}$, $\gamma=\max(1-3\beta/2,0)$.
Take $Q=B H^\tau$ with $\tau$ as in the
[denominator reduction](diagonal-v20.md#5-removing-every-repeated-fraction).
Write $\lesssim$ for a bound allowing $R^{o(1)}$.

**Proposition.** In the sum $\mathcal F(Y)$ of the folded estimate
replace the two full fractions by $j/d,j'/e$, respectively, and sum
over $d\mid D,\ e\mid E$, with $d,e>Q$ and $(d,e)=1$. Both numerators
are units at their respective denominators, and the coefficients are
$A_D(j/d)$ and $\overline{A_E(j'/e)}$. Use the same weights and cutoff
with $\xi=j/d-j'/e\bmod1$ in $(-1/2,1/2]$. The resulting signed sum is
$\ll (Th)^2R^{-\delta}$ for some $\delta>0$ if $Y=R^\eta$ and
$$
 0\le \eta\le\beta,\qquad 2\eta<3-7\beta/2 .
$$
This includes the whole triangular support for $\beta<6/11$.
Indeed $d e>Q^2\gg R^{4-2\beta}$ excludes $D=E$ under coprimality.
The estimate leaves the larger gaps open when $2\beta\ge3-7\beta/2$.
It does not include pairs with $(d,e)>1$.

## 1. An integral coordinate for each lift

Write $D=kd$, $E=\ell e$, $g=de\xi\ne0$, $P=k\ell|g|$.
Thus $P=DE|\xi|\ll RY$. The gap selects a unique pair of units
precisely when $(g,de)=1$. In particular
$j=g\bar e\bmod d$, $j'=-g\bar d\bmod e$.
A block $C$ of determinant $D$ has dual half norm
$m=Q_C(w)/2$ with $Q_C(w)=w^t(\operatorname{adj} C)w$.
Choose $A,e_0,r_w$ as in
[the parity expansion](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors),
so $A=Q_C(e_0)$ is a unit modulo $D$ and
$2A r_w\equiv e_0^t(\operatorname{adj}C)w\bmod D$.
The contributing vectors satisfy $k\mid r_w$, equivalently
$k\mid(\operatorname{adj} C)w$ in both coordinates. This equivalence
uses the rank-one identity for the adjugate modulo $k$.

Fix an integer representative of $r_w$ and put
$$
 M=A(r_w/k)^2,\qquad m_k=m/k,\qquad
 2kM=m_k+t d.
 \tag{P1}
$$
These are integers because $m\equiv 2A r_w^2\bmod D$ and $k\mid D$.
Let $d^*$ be an inverse modulo $2|g|$ and define
$$
 y=2kM d^*-t\bmod 4k|g|.
$$
Then $dy\equiv m_k\bmod 4k|g|$. For a signed modulus use
$e_a(z)=\exp(2\pi i z/a)$. Additive reciprocity gives
$$
 e_d(-M\overline{2j})
 =e_{2g}(M e d^*)\exp\left(-2\pi i\frac{M e}{2gd}\right)
 =e_{4kg}(y e)\exp\left(-2\pi i\frac{mE}{4k\ell gD}\right).
 \tag{P2}
$$
No inverse of $k$ is required. Changing $M$ by $d$ changes $t$ by
$2k$, so $y$ is independent of that choice. The conjugated second
coefficient gives the exchanged identity with the same sign.
The character product is
$\chi_d(g)\chi_e(g)\chi_d(e)\chi_e(-d)$.
The last two symbols together depend only on $d,e\bmod4$ by
quadratic reciprocity, and these residue classes are fixed by $k,\ell$
because $D,E\equiv3\bmod4$. All remaining unit factors separate.

## 2. The rectangular operator

Use dyadic ranges $P\asymp X$, $k\asymp K$, $\ell\asymp L$ and set
$J=\lceil 1+R/X\rceil$. Split the determinant interval into $J$
bins of length $O(B/J)$. As in
[the real-phase separation](folded-v21.md#3-reciprocity-and-separation-of-the-real-phase),
truncate at $|w|\le V=h^{-1/2}R^\nu$ for arbitrarily small fixed
$\nu>0$. The tails cost less than any prescribed inverse power.
Write $a_{C,w}$ for the absolute Poisson weight, excluding the
Gauss normalization. We have $a_{C,w}\ll h$. The residual phase in
(P2) after centering the opposite determinant in its bin is
$O(R^{2\nu})$ with the same derivative bounds, since $m\ll RV^2$
and $XJ\ge R$. The centre and both sharp restrictions are exactly
those in the full case with $|g|$ there replaced by $P$.
Thus the same separation costs $\lesssim R^{12\nu}$.

For fixed $k,\ell,g$ fold the first labels to
$$
 (d\bmod 4\ell|g|,\ y\bmod4k|g|)
$$
and the second labels to the rectangle with axes exchanged.
The product of the finite phases in (P2) is the tensor of the two
ordinary cyclic Fourier matrices, after an axis permutation. Its
counting-measure norm is $4\sqrt{k\ell}|g|$ by Parseval in each axis.
The Gauss normalizations are $1/\sqrt{de}\ll\sqrt{k\ell}/R^2$.
Their product with the operator norm costs $O(X/R^2)$.

For a bin let $Z$ be the sum over cells of the square of the sum
of $a_{C,w}$ folded into each cell, retaining $k\mid D$,
$d>Q$, $(d,2g)=1$, and $k\mid r_w$. Define $Z'$ on the other side.
Use $\sum_{r\mid d,e}\mu(r)$ to impose $(d,e)=1$ on the separated
expression, after deriving (P2) on coprime pairs. The separated
kernel extends to all individual units modulo $2|g|$. The sum of
the restricted cell masses over $r$ costs at most a divisor factor,
by expanding each square. Cauchy over $r$, the bins, and the triples
gives the following bound on the signed dyadic contribution:
$$
 |\mathcal F_{X,K,L}|
 \lesssim R^{-2+12\nu} XJ\,\mathcal Z^{1/2}(\mathcal Z')^{1/2},
 \qquad \mathcal Z=\sum_{k,\ell,g}\sum_{\text{bins}} Z .
 \tag{P3}
$$
Here and below the triples lie in the stated dyadic ranges.

## 3. Counting folded collisions

We claim
$$
 \mathcal Z\lesssim R^{4\nu}\frac{L}{K}
   \left[Th\big(X+\min(B,T)\big)+TR^\gamma(1+B/(JX))\right].
 \tag{P4}
$$
The estimate for $\mathcal Z'$ exchanges $K,L$. Only the following
two consequences of a coincidence of folded coordinates are used.

1. For two determinants in the same cell, $P\mid D-D_1$.
2. Within a fixed determinant, $|g|\mid m-m_1$.

Indeed the first follows from the first coordinate and the second
from $dy\equiv m_k\bmod4k|g|$. In particular the bounds apply to
other foldings with these same properties and weights no larger.

**Blocks divisible by a quotient.** Put $T_k=\sum_{k\mid D}m_D$,
where $m_D$ counts primitive blocks. Then
$$
 T_k\lesssim T(1/U+1/k+1/(H\sqrt k)).
 \tag{P5}
$$
Fix the two diagonal entries $a,b$. At every $p^j\Vert k$ put
$i=\lfloor\min(j,v_p(ab))/2\rfloor$ and let $s$ be the product
of $p^i$. Here $s^2\mid k$ and $s^2\mid ab$. The roots of
$u^2\equiv ab\bmod k$ occupy at most $2^{\omega(k)}$ classes
modulo $k/s$, by removing common squares locally. For valuation
odd below $j$ there are no roots. Primitivity implies that no
$p\mid k$ divides both $a,b$, since then $p\mid u$ as well.
Allocate the prime powers of $s=s_1s_2$ to the diagonal entries.
There are $\lesssim1$ allocations and possible $s$. Their contribution
is bounded by
$$
 (1+H/s_1^2)(1+H/s_2^2)(1+Us/k)
 \ll (H+H^2/s^2)(1+Us/k).
$$
Use $s\le\sqrt k$ and $T=H^2U$ to get (P5).

**Norm and mass bounds.** In a block contributing at $k$ the vectors
are in $\Lambda_k=\{w:k\mid(\operatorname{adj} C)w\}$ of index $k$.
For a shortest length $\rho$ we have $1\le\rho\ll\sqrt k$
by pigeonholing a square of side $\lceil\sqrt k\rceil$.
Counting lines parallel to a shortest vector as in
[the shifted collision bound](differences-v21.md#2-a-shifted-congruence-at-one-determinant)
gives $O(1+V\rho/k)$ lines and $O(1+V/\rho)$ points per line.
In particular
$$
 \sum_{w\in\Lambda_k,\ |w|\le V} a_{C,w}
 \ll h(1+V+V^2/k)\ll R^{2\nu}/\sqrt k ,
 \tag{P6}
$$
since $k\ll h^{-1}\ll V^2$. In two blocks of the same determinant,
the number of equal-norm vector pairs in their respective lattices
is
$$
 \ll (1+V+V^2/k)(1+V/\sqrt k)
 \ll V^2(V/k^{3/2}+1/\sqrt k).
 \tag{P7}
$$
Indeed the second vector lies on at most $O(1+V/\sqrt k)$ lines,
and a positive definite form takes a given value at most twice on
each such line. Expansion uses $\sqrt k\ll V$. This also covers zero.

Write $E_K$ for the sum of the products of the two absolute weights
over equal determinants, equal norms, and $k\asymp K$ dividing the
determinant with the lattice restrictions imposed on both vectors.
Then $E_K\lesssim Th R^{2\nu}$ by
[the absolute collision count for (F2)](folded-v21.md#2-the-two-integer-coordinates)
and the divisor bound for the choices of $k$. For $\beta\ge2/3$,
$\sum_D m_D^2\lesssim T$ and (P7) give the improvement
$$
 E_K\lesssim Th R^{2\nu}
        \min(1,V/K^{3/2}+1/\sqrt K).
 \tag{P8}
$$
In this range
$$
 \min(1,V/K^{3/2}+1/\sqrt K)(1+K/U+\sqrt K/H)\ll R^\nu.
 \tag{P9}
$$
For $K\le H^2$, use $H^2\ll U$. For $K>H^2$, the product with $K/U$
is $O(V/U)$ by $K\ll V^2$, and the product with $\sqrt K/H$ is
$O(V/H^3+1/H)$. Here $V/H^3\ll R^\nu$ since $\beta\le6/7$.

**Summation.** Within each folded cell apply Cauchy over the distinct
determinants giving the first coordinate. This leaves the sum of
squared cell masses at each single $D$, multiplied by the number
of possible determinants $D_1$ in the bin congruent to $D$ modulo $P$.
We may count all those with $k\mid D_1$. For equal norms in the
remaining square, $D_1=D$ contributes at most
$\lesssim (X/K)E_K$, since fixing $k$ leaves $O(X/K)$ choices of
$\ell,g$. A distinct $D_1$ allows only $\lesssim1$ choices of
$\ell,g$ for fixed $k$, as $k\ell|g|$ divides the nonzero difference.
The number of distinct $D_1$ to use here is
$$
 \ll\min(B/K,T_k).
$$
Indeed all lie in an interval of length $O(B)$ and are multiples of
$k$, with $D$ itself excluded. The term $B/K$ times $E_K$ suffices
for $\beta\le2/3$, when $B\ll T$. For $\beta\ge2/3$, multiply (P8)
by the maximum of (P5) on the shell and use (P9). The total from
equal norms is therefore
$\lesssim R^{3\nu}Th(X+\min(B,T))/K$.

For unequal norms the factor counting determinants is at most
$O(1+B/(JX))$ by the bin length and the modulus $P\asymp X$.
Once $D$ and the two vectors and blocks are fixed, $k$ divides $D$,
and $|g|$ divides a nonzero norm difference of polynomial size in
$R$. Only $O(L)$ choices of $\ell$ remain. Use (P6) twice and
$\sum_D m_D^2\lesssim TR^\gamma$. This part costs
$\lesssim R^{4\nu}(L/K)(1+B/(JX))TR^\gamma$.
Since $L\ge1$, the two contributions prove (P4).

## 4. Summing the ranges

The factors $L/K$ and $K/L$ cancel in (P3). After normalization
we obtain
$$
 \frac{|\mathcal F_{X,K,L}|}{(Th)^2}
 \lesssim R^{16\nu}
 \left(
 \frac{XJ(X+\min(B,T))}{R^2Th}
 +\frac{(XJ+B)R^\gamma}{R^2Th^2}
 \right).
$$
For $X\le R$ the first term inside the parentheses is
$O(1/(Th)+1/H)$ and the second is $O(R^\gamma/(Th))$.
For $R\le X\ll RY$ the first is
$O(Y^2/(Th)+Y/\sqrt{Th})$ by $BT=R^2Th$.
The second is $O((1+Y/H)R^\gamma/(Th))$.
These save powers under the stated conditions, since
$\gamma<1-\beta$ and $\gamma<3-7\beta/2$. Choose $\nu>0$
sufficiently small and sum over the logarithmically many ranges.

[FoldKernelRect.lean](../../lean/GrossCrossings/Directional/FoldKernelRect.lean)
checks the rectangular Fourier norm and folded bilinear inequality in
Section 2. The two moduli may be any positive integers, and each output
axis can be permuted independently. The phase separation, counting
and reciprocity arguments are on paper. In particular,
the repeated prime factors in (P1) are handled before any Fourier
operator on the two rectangles is used.
