# Failure of concentration at every fixed critical width

Use the [integer partner count and its weights](partner-threshold-v21.md)
at $\beta=6/7$, $\eta=1/7$. Thus $H\asymp R^{1/7}$,
$U\asymp R^{4/7}$, $T=H^2U\asymp R^{6/7}$ and $X\asymp R^{8/7}$.
Use the whole primitive block family in a fixed bounded rectangular
box of positive volume, with its prescribed parities. The vector
test is nonnegative, smooth, compactly supported and nonzero. Write
$\rho_E=\varphi(E)/E$, $m_E$ for the number of blocks with determinant
$E$ and $W_D=\sum_{j\bmod D}W_{D,j}$.

**Theorem.** For **each** fixed $0<a<b$, let $K_{D,j}$ count
the partners with $aX<Ej-Dn\le bX$, with $(D,E)=(n,E)=1$ and with
their block multiplicities. Put
$$
 L_D=(b-a)\frac XD \sum_{(E,D)=1}m_E\rho_E,\qquad
 \mathcal E=\frac{\sum_{D,j}W_{D,j}|K_{D,j}-L_D|}
                   {\sum_D W_D L_D}.
$$
Then
$$
 \liminf_{R\to\infty}\mathcal E>0 .
 \tag{1}
$$
The constants can depend on the box, test, width and the two
comparison constants for $X$. This does not specify a limiting law.
Together with the [short-window estimate](short-partners-v21.md)
and the [discrete lower bound](partner-threshold-v21.md), this gives
convergence to zero exactly for $\eta>1/7$ in the stated range of
power scales, for every fixed positive interval.

The argument finds a positive fraction of the source weight on
minors for which $L_D$ stays between a fixed positive number and
$1/2$. Even a long fixed interval can have such sources, since
divisibility of $D$ by a prescribed set of small primes excludes
many partners.

## 1. Full-denominator energy on arbitrary sets of source minors

Use $Q_C$ and $A_D$ from the [denominator reduction](diagonal-v20.md#1-parameters-and-coefficients).
Put $w(v)=1_{v\equiv\epsilon\ (2)}\phi(v/U)$. For $k\mid D$, $d=D/k$,
let $Z_D(k)$ be the sum of $w(v)w(v')$ over ordered pairs
$(C,v),(C',v')$ of minor $D$ satisfying
$Q_C(v)\equiv Q_{C'}(v')\pmod d$. Let $G_D$ be the corresponding
sum over the union of the signed permutation graphs
$$
 C'=SCS^t,\qquad v'=Sv ,
$$
counting each ordered pair once and keeping both box conditions.
All graph pairs are collisions for every $k$. Moreover
$$
 c\,m_D U^2\le G_D\le C_0\,m_D U^2 .
 \tag{2}
$$
For the lower bound keep the identity graph and use
$\sum_v w(v)^2\sim (U^2/4)\int\phi^2>0$. The upper bound uses
at most eight graphs. We claim that for some $\gamma>0$,
$$
 \sum_D |W_D-\rho_D G_D|\ll TU^2R^{-\gamma}.
 \tag{3}
$$
In particular a restriction to any subset of the source minors
costs no additional error.

Indeed $W_{D,j}=D|A_D(j/D)|^2$ on unit numerators and zero elsewhere.
Expanding the unit condition by Möbius inversion gives
$$
 W_D=\sum_{k\mid D}\frac{\mu(k)}{k} Z_D(k).
 \tag{4}
$$
For $k\mid j$ the full grid remaining has size $d$, giving the factor
$D\cdot D^{-2}\cdot d=1/k$. The inverse of 2 reduces modulo $d$
since $D$ is odd. Replacing $Z_D(k)$ by $G_D$ gives $\rho_DG_D$.

### 1.1. Uniformity when a small factor is removed

Fix $k\le R^{1/16}$. Uniformly in this integer,
$$
 \sum_{D:\ k\mid D}\big(Z_D(k)-G_D\big)
 \lesssim TU^2 R^{-1/8},
 \tag{5}
$$
where $\lesssim$ permits $R^{o(1)}$. We give the changes needed to
the [equal-minor argument](equal-minors-v20.md), since its stated
collision theorem uses the entire modulus.

For each pair $C,C'$ the two surjective linear coordinates $s,s'$
modulo $D$ remain surjective modulo $d$. The two form values are
unit multiples of their squares modulo $d$. Cover the resulting
congruence by the lattices of
[§1 of that argument](equal-minors-v20.md#1-a-covering-by-four-dimensional-lattices)
at each odd prime power dividing **$d$**. To recall the count, in
$x^2\equiv A y^2\bmod p^l$ with $A$ a unit, both variables may be
multiples of $p^{\lceil l/2\rceil}$. Otherwise they have a common
valuation $i<l/2$, with $p^i\mid y$ and
$x\equiv r y\bmod p^{l-i}$ for a lift of a root of $A$ modulo
$p^{l-2i}$. There are at most two roots at each level. Each such
subgroup has index at least $p^l$ and consists entirely of solutions.
The Chinese remainder theorem gives $R^{o(1)}$ covering lattices
$\Lambda$, each of index at least $d$. This works even when $k$
and $d$ share prime factors.

Each $\Lambda$ contains $C\mathbb Z^2\oplus C'\mathbb Z^2$. Hence
$\lambda_4\ll R$ for its successive lengths, and
$\lambda_1\lambda_2\lambda_3\lambda_4\ge d$ by Hadamard. The lattice
point bound from the same section now gives
$$
 \#\{z\in\Lambda:|z|\ll U\}
 \ll 1+U+\frac{U^2}{\lambda_1\lambda_2}
          +\frac{U^3 R}{d}+\frac{U^4}{d}.
$$
Take $L=R^{1/8}$. When $\lambda_1\lambda_2>L$, division by $U^2$
bounds this by
$$
 O(U^{-1}+L^{-1}+kU/R+kU^2/R^2)=O(R^{-1/8}).
$$
There are $\sum_D m_D^2\lesssim T+H^4\ll T$ pairs up to subpowers
by [(1) of the denominator reduction](diagonal-v20.md#1-parameters-and-coefficients).

When $\lambda_1\lambda_2\le L$, the first two vectors and their sum
give exact equalities of the two quadratic values, since
$R L^2=o(d)$ and $\lambda_1\ge1$. Polarizing gives equality of
binary Gram matrices. The argument of
[§2](equal-minors-v20.md#2-two-short-vectors-force-an-orthogonal-graph)
applies without change. The first diagonal and mixed Euclidean
entries agree by rounding since $L\sqrt h=o(1)$. The last follows
from the common **integer determinant $D$**, which has not changed.
Thus the two vectors span the graph of a rational orthogonal
matrix $S$ of denominator at most $L$ with $C'=SCS^t$. In addition,
$$
 \lambda_3\ge \frac{d}{\lambda_1\lambda_2\lambda_4}
       \gg\frac{R}{kL}\ge R^{13/16}\gg U .
$$
Here $13/16>4/7$, so the third minimum exceeds every fixed multiple
of $U$ eventually. All relevant points lie in this same graph.

For $S$ outside the signed permutations,
[the equal-trace count](equal-minors-v20.md#3-exceptional-block-pairs)
gives $\lesssim H^3(1+L)$ exceptional block pairs. In brief, equal
trace leaves $O(H^3)$ diagonal choices when the products differ,
then factor $u^2-u'^2=ab-a'b'$. When the products agree the
diagonals agree up to order and $|u|\ll HL$ by the bound on the
denominator of $S$. Even $O(U^2)$ points per lattice on these
pairs suffice, since $HL/U\asymp R^{1/8-3/7}=o(R^{-1/8})$.
This proves (5), and summing it with weights $1/k$ loses only a
logarithm.

### 1.2. The remaining divisors

For a single block the elementary kernel bound from
[§4 of the equal-minor estimate](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal)
gives $\lesssim U^2+U^3 R/d$ self-collisions modulo any $d\mid D$.
It uses all factorizations of $d$, with no coprimality hypothesis.
Applying Cauchy to the residue counts over blocks gives
$$
 k^{-1} Z_D(k)\lesssim m_D^2 U^2(1/k+U/R).
$$
Since $0\le G_D\le Z_D(k)$, the tail $k>R^{1/16}$ in the absolute
error of (4) costs $\lesssim TU^2(R^{-1/16}+U/R)$ by the divisor
bound and the same second moment. This proves (3).

## 2. Fixed prime restrictions and a uniform tail

All block counts below concern the original box of positive volume.
For $Y\ge3$ put
$$
 P_Y=\prod_{3\le p\le Y}p,\qquad
 \pi_Y=\prod_{3\le p\le Y}(1-1/p),\qquad
 u_Y(D)=\sum_{\substack{p\mid D\\p>Y}}1/p ,
$$
where products and sums are over primes. We need the following
elementary facts, with the finite cutoffs fixed before $R$ tends to
infinity.

* The number of primitive blocks with $(D,P_Y)=1$ lies between
  $c_1\pi_Y T$ and $c_2\pi_Y T$ for sufficiently large $Y$ and
  sufficiently large $R$ depending on $Y$. The constants $c_1,c_2>0$
  can be taken independent of $Y$. For each odd prime $p$ exactly
  $p^2$ triples solve $ab=u^2$ modulo $p$. There are $p(p-1)$ with
  $a\ne0$ and $p$ with $a=0$. The Chinese remainder theorem and box
  counting therefore give the count before imposing primitivity as
  $(|\Omega|/8)\pi_Y T+o_Y(T)$, including the prescribed block
  parities. A remaining common prime of the three entries is $>Y$.
  For $p\le H$ the number of triples with this content divisor is
  $O(T/p^3)$. For $p>H$ it is $O(U/p)$ up to $p\ll U$, since $u$ is
  odd and nonzero. Their total cost for $p>Y$ is
  $O(T/Y^2+U\log R)$. This suffices since
  $\pi_Y\ge Y^{-1/2}$, by extending the product to all odd integers
  and using $(2i/(2i+1))^2\ge(2i-1)/(2i+1)$. Also $\pi_Y\to0$,
  since its reciprocal dominates the odd harmonic sum up to $Y$.
* For each fixed $Y$, at least $c_Y T$ primitive source blocks have
  $P_Y\mid D$, with $c_Y>0$. Prescribe $a,b,u\equiv1\bmod P_Y$.
  The parity conditions are compatible. To keep primitivity impose
  that no prime $Y<p\le Y_1$ divides all entries. For fixed $Y_1$ the
  resulting density is
  $|\Omega|(8P_Y^3)^{-1}\prod_{Y<p\le Y_1}(1-p^{-3})$,
  bounded below independently of $Y_1$ for fixed $Y$.
  Choose $Y_1$ sufficiently large, then use the preceding content
  tail beyond $Y_1$.
* Uniformly for $Z\ge3$,
  $$
   \sum_D m_D u_Z(D)\ll T(Z^{-1}+(\log R)/U).
   \tag{6}
  $$
  For fixed diagonal entries the possible $u$ lie in at most two
  residue classes modulo each $p$, giving $O(T(1/p+1/U))$
  blocks with $p\mid D$. Sum with weights $1/p$ up to $p\ll R^2$.

## 3. Positive source mass with a small partner mean

Write $\ell=b-a$. Since $XT/R^2\asymp1$ and
$D=R^2+O(U^2)$, fix constants $0<c_-<c_+$ so that
$$
 c_- \ell\ \frac1T\sum_{(E,D)=1}m_E\rho_E
 \le L_D\le
 c_+ \ell\ \frac1T\sum_{(E,D)=1}m_E\rho_E .
$$
Choose $Y$ large enough that $c_+\ell c_2\pi_Y\le1/2$.
Whenever $P_Y\mid D$, every admissible $E$ is coprime to $P_Y$.
Thus $L_D\le1/2$ on this entire source set.

Next choose $Z\ge Y$ sufficiently large, also fixed. Among these
sources keep the minors with $u_Z(D)\le c_3\pi_Z$, with $c_3>0$
small and fixed. By (6) the number of removed blocks is
$O(T/(Zc_3\pi_Z))+o_Z(T)$, less than $c_Y T/2$ for a suitable $Z$
since $Z\pi_Z\to\infty$. Take $c_3\le1/2$. For every retained $D$,
$$
 \rho_D\ge \pi_Z(1-u_Z(D))\ge\pi_Z/2 .
 \tag{7}
$$
All determinants are odd.

For each such $D$, start with the $\ge c_1\pi_Z T$ primitive
partners with $(E,P_Z)=1$. By (6), discarding those with
$u_Z(E)>1/2$ costs $O(T/Z)+o_Z(T)$. Each remaining partner
has $\rho_E\ge 1-u_Z(E)\ge1/2$. Remove also partners divisible
by any prime $p>Z$ dividing $D$. The two-root estimate used in
(6) bounds this cost by
$$
 O(T u_Z(D)+T(\log R)/U)\le O(c_3\pi_Z T)+o(T),
$$
since $D$ has $O(\log R)$ prime factors. Choose $c_3$ small enough
in terms of $c_1$ and the box before fixing $Z$. This leaves at
least $c_1\pi_Z T/2$ partners, all coprime to $D$. In particular
$$
 L_D\ge c_-\ell c_1\pi_Z/4>0 .
 \tag{8}
$$

Call the retained set of minors $\mathcal S$. Equations (2), (3)
and (7) give
$$
 \sum_{D\in\mathcal S}W_D\gg_{Y,Z} TU^2,\qquad
 \sum_D W_D\ll TU^2.
$$
All constants in these estimates are independent of $R$ after
$Y,Z$ are fixed. The denominator in (1) is $\asymp TU^2$ by (8)
and $L_D\ll_\ell 1$ everywhere. For every nonnegative integer $n$
and $0\le m\le 1/2$, one has $|n-m|\ge m$. Applying this on
$\mathcal S$ proves
$$
 \mathcal E\ge
 \frac{\sum_{D\in\mathcal S}W_D L_D}{\sum_D W_D L_D}
 \gg_{Y,Z,\ell}1 .
$$
This proves (1). The finite integer inequality is also used in
[the threshold note](partner-threshold-v21.md). The arguments
for (3), (6) and the choice of the positive-mass subset here are
paper proofs. The result does not count simultaneous nonzero
Fourier coefficients or control their relative phase.
