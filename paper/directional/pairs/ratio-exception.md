# A sharp ratio of 49 for the single-axis pairs

Let $p\ge4096$ be prime. Suppose two distinct maximal-order types
$X,Y$ have identical primitive Gross representation counts below
$p/6$, and the vectors of norm below $p/6$ in each lattice span a
rank-one sublattice. Write $h_X=h^+(X,Y)$ and $h_Y=h^+(Y,X)$ for
the two first strict excesses. Put $\Delta_X=6h_X-p$ and
$\Delta_Y=6h_Y-p$, both positive.

**Theorem.** The ratio of the larger to the smaller distance from
$p/6$ satisfies

$$
 \frac{\max(\Delta_X,\Delta_Y)}{\min(\Delta_X,\Delta_Y)}\le49.
$$

Equality occurs precisely for $p\equiv41\bmod48$ and common minimum
$d=96$. For each such prime there is exactly one unordered pair at
equality. Its first excesses are $(p+1)/6$ and $(p+49)/6$. Thus this
family exceeds 25 for infinitely many primes by Dirichlet's theorem.
For example at $p=4217$ the first excesses are 703 and 711.

## 1. Reducing to two possible gaps

We use [Sections 1 and 3 of the pair-count correction](../spectrum/correction.md),
including the finite check there that the extra single-axis types with
$d>24a$ contribute no pairs. Both types have the same minimum $d$.
For each we have a reduced block with

$$
 0\le w\le a\le b,\qquad \gcd(a,b,w)=1,\qquad
 d=4ab-w^2\le24a,\qquad a,b\le7,\qquad d\le168.
$$

Write $F(i,j)=bi^2-wij+aj^2$. For integers $v,u$ satisfying
$-p\equiv F(v,u)\pmod d$ the norm is given by

$$
 dN=4pF(i,j)+(dz+\lambda_1i+\lambda_2j)^2,
 \qquad (\lambda_1,\lambda_2)=(wu-2bv,wv-2au).
$$

Conversely these data give the Gross lattice with Gram matrix the
adjugate of the polar matrix in the [fixed-axis proof](../spectrum/proof.md).
Indeed the last diagonal entry of that polar matrix is
$2(p+F(v,u))/d$, and the leading principal minors are $2a,d,2p$.
The minimum of $F$ off zero is $a$, so all vectors off the last axis
have norm at least $p/6>d$. The common axis contributes just one
primitive sign pair at $d$.

Orient the pair so that $\Delta_X\le\Delta_Y$. At $h_X$ choose a
primitive vector of $X$, necessarily off the axis, and let $m$ be
its value of $F$. Then

$$
 \Delta_X\ge(24m-d)p/d,\qquad
 \Delta_Y\le(25p+726)/23
$$

by the [directional bound](../directional.tex). In particular both
first excesses are below $p$. At such norms a nonempty shell has
[only one sign pair](../limits/README.md), so a strict excess
requires a missing primitive representation. If $24m-d\ge4$,
the ratio is at most $168(25+726/4096)/(4\cdot23)<49$.
The gap $24m-d$ is nonnegative and congruent to $w^2$ modulo 4.
This leaves only 0 and 1, both forcing $m=a$ for the block of $X$.

Here are all blocks for these remaining $d$. The first column of
triples gives the possibilities for $X$. The other type may also
use any triple in the last column.

| $d$ | $(a,b,w)$ for $X$ | Additional triples for $Y$ |
|---:|---|---|
| 24 | $(1,6,0)$ | $(2,3,0)$ |
| 96 | $(4,7,4)$ | $(5,5,2)$ |
| 120 | $(5,6,0)$ | |
| 23 | $(1,6,1)$ | $(2,3,1)$ |
| 47 | $(2,6,1)$ | $(3,4,1)$ |
| 71 | $(3,6,1)$ | $(4,5,3)$ |
| 95 | $(4,6,1)$ | $(5,6,5)$ |
| 119 | $(5,6,1)$ | $(6,6,5)$ |
| 143 | $(6,6,1)$ or $(6,7,5)$ | |

To reproduce the table, for each $1\le a\le7$ and $0\le w\le a$
test $b=6+(w^2-\delta)/(4a)$ for $\delta=0,1$, retaining integral
$b\ge a$ with $\gcd(a,b,w)=1$. For each resulting $d$, test
$\lceil d/24\rceil\le a'\le\lfloor\sqrt{d/3}\rfloor$ and
$0\le w'\le a'$ with $b'=(d+w'^2)/(4a')$ by the same rule.

## 2. Gap one is strictly below 49

For $d=119,143$ every block for $Y$ has $b'\le(d+25)/24$. Center
the two projected basis vectors along the last axis. The resulting
basis has norms $d$ and two others bounded by $4b'p/d+d/4<p$.
Since $X$ represents $d$, it misses at least one of the other two
norms by [three-norm rigidity](../limits/README.md). Thus

$$
 \frac{\Delta_Y}{\Delta_X}
 \le 24b'-d+\frac{3d^2}{2p}
 \le 25+\frac{3\cdot143^2}{2\cdot4096}<49.
$$

For $d=23,47,71,95$ the form in $X$ is $6i^2-ij+aj^2$ with
$1\le a\le4$. Its only projections of value $a$ are $\pm(0,1)$,
and there is no projection of value $a+1$. Indeed $i\ne0$ costs at
least 6, while $a+1$ is never $a$ times a square here.

If $Y$ uses the same block, the residues $\lambda_2$ of the two
types must differ up to sign modulo $d$. Otherwise every lift of
layer $a$ on the left is matched on the right, contrary to the excess
at $h_X$. Hence the centered lift of $(0,1)$ in $Y$ is missing in
$X$. A higher layer cannot match it since $d^2/4<4p$.

For the extra block $a'=a+1$, the centered lift of $(0,1)$ in $Y$
is again missing primitively in $X$. Indeed a primitive match must
lie off the axis, so its projection in $X$ has value at least $a$.
The square term in its norm identity is at most $4p+d^2/4<p^2$,
and the corresponding square in $Y$ is at most $d^2/4$. The squares
agree modulo $4p$, so the absolute roots agree by the
[half-factors argument](../limits/README.md). This would force a
projection of value $a+1$ in $X$.

Consequently $h_Y\le4(a+1)p/d+d/4$ in either case, and the preceding
ratio estimate applies with $24(a+1)-d=25$.

## 3. Gap zero and the exceptional pair

At $d=24$ the two blocks in the row cannot coexist at a prime.
The first requires $-p\equiv6v^2+u^2\equiv1,7\bmod8$, the other
$-p\equiv3v^2+2u^2\equiv3,5\bmod8$. At $d=96$ the first block
requires $-p\equiv7\bmod8$ since $v$ is odd. The extra block gives
$-p\equiv5(v^2+u^2)-2uv\equiv5\bmod8$ since $u,v$ have opposite
parity. Hence $X,Y$ use the same block in all three gap-zero rows.

In each such block the only projections of value $a$ are
$\pm(0,1)$. Put $t=\|\lambda_2\|_d$, the least absolute residue.
We will see that $t$ determines the type at fixed $p,d$. It follows
that the two values of $t$ differ. Since $d^2/4<4p$, each centered
lift comes before every higher layer and is missing on the other
side. Its norm is the first excess on its side, with

$$
 h=p/6+t^2/d,\qquad \Delta=6t^2/d.
$$

For $d=24,120$ one has $b=6,w=0$ and $a=1,5$ respectively.
The congruence $-p\equiv6v^2+au^2\bmod 24a$ forces
$\gcd(u,6)=1$, so $u^2\equiv1\bmod24$. Thus $t$ is either $2a$
or $10a$. Also $p$ determines $v^2\bmod 4a$, hence $v\bmod 2a$
up to sign. For $a=5$ this follows by squaring $0,1,\ldots,5$
modulo 20. The two independent sign changes preserve $F$, and
$t$ therefore fixes $(\lambda_1,\lambda_2)\bmod d$ up to isometry.
Changing a coefficient by a multiple of $d$ is absorbed by translating
$z$ by an integral linear form. The resulting ratio is 25.

For $d=96$ put $r=v-2u$. Then $v,r$ are odd and

$$
 -p\equiv r^2+6v^2\pmod{96},\qquad
 (\lambda_1,\lambda_2)=(-2r-12v,4r),\qquad t=4\|r\|_{24}.
$$

In particular $3\nmid r$. Negate $u,v$ together if necessary and
write $r=r_0+24k$ with $r_0=t/4\in\{1,5,7,11\}$. Putting $V=v+4k$
gives the same congruence and covector modulo 96 with $(r_0,V)$ in
place of $(r,v)$, since $v$ and $r_0$ are odd. Thus $V^2\bmod16$
is fixed, determining $V\bmod8$ up to sign. The substitution
$(i,j)\mapsto(-i,j-i)$ preserves $F$ and changes the first coefficient
to $-\lambda_1-\lambda_2$, exactly the effect of negating $V$.
This proves uniqueness for each $t$.

Reducing modulo 48 gives $-p\equiv r_0^2+6$. At
$p\equiv17\bmod48$ the only choices are 5 and 11, giving ratio
$121/25$. At $p\equiv41\bmod48$ the choices are 1 and 7, giving
ratio 49. These exhaust the possibilities. Both types in the latter
case exist by the following explicit solutions.

| $p\bmod96$ | $(v,u)$ for $t=4$ | $(v,u)$ for $t=28$ |
|---:|---|---|
| 41 | $(3,1)$ | $(1,-3)$ |
| 89 | $(1,0)$ | $(3,-2)$ |

Their different least off-axis norms certify distinct types and
give the two stated first excesses. This proves sharpness and
uniqueness at every prime in the indicated classes.
