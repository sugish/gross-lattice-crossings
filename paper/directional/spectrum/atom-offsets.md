# The offset inside each of the five infinite families

Let $B(p)$ be the largest first primitive excess over ordered pairs of
distinct Gross lattice types, as in the [spectrum proof](proof.md).
Fix a prime $q$ and one row of the table below with $x>20$. Set

$$
s=t_x=\frac16+\frac1{6x},\qquad R=\lfloor36x\rfloor,\qquad
L=\operatorname{lcm}(1,\ldots,R).
$$

Say that $s$ **wins** at a prime $p>R$ if the largest score
$S_R(p\bmod L)$ in that proof is $s$. This event has positive relative
prime density by the [tail theorem, Section 5](tail.md). We sample primes
$p\le X$ on this event and let $X\to\infty$ with $q$ fixed. The quantity
of interest is

$$
E_{p,q}=\frac{B(p)-sp}{q}.
$$

## The two distributions

**Theorem.** In the conditional prime limit, $E_{p,q}$ has the law of
$T^2/(cq^2)$ with $T$ uniform on the following finite set. The middle
columns give the winning minimum $d=cq$ and the parameter $W$ in the
projected binary form.

| $q\bmod24$ | $x$ | $c$ | $W$ | Values of $T$ |
|---:|---:|---:|---:|---|
| 13 | $q/3$ | 3 | 3 | $\mathcal A_{3,q}$ |
| 17 | $q$ | 4 | 2 | $q+1,q+3,\ldots,2q-2$ |
| 17 | $7q/25$ | 7 | 5 | $\mathcal A_{7,q}$ |
| 19 | $q/5$ | 5 | 5 | $5,10,\ldots,5(q-1)/2$ |
| 23 | $q/25$ | 1 | 5 | $1,2,\ldots,(q-1)/2$ |

For $c=3,7$ use the disjoint union of arithmetic progressions

$$
\mathcal A_{c,q}=\bigsqcup_{k=1}^{c-1}
 \{t\in\mathbb Z:kq<2t<cq,\quad 2t\equiv kq\pmod c\},
\qquad
\#\mathcal A_{c,q}=\frac{(c-1)(q-1)}4.
$$

Every other row has $(q-1)/2$ values. In particular these sets specify
the probability of every individual offset, including the convention at
a jump. The maximum over all pairs is essential. For example, at $x=q$
both centered lifts have the same slope, and only the larger absolute
lift occurs in the table.

**Second limit.** Now let $q\to\infty$ through the indicated prime
class in a fixed row. Write $H$ for the limit in law of $T/q$. The
limiting offset has law $H^2/c$, with

* $H$ uniform on $(0,c/2)$ for $c=1,5$,
* $H$ uniform on $(1,2)$ for $c=4$,
* $H$ of density $4j/[c(c-1)]$ on $(j/2,(j+1)/2)$ for each
  $j=1,\ldots,c-1$ and zero elsewhere for $c=3,7$.

For each row the distribution functions of the fixed-$q$ laws differ
from this second limit by $O(1/q)$ uniformly in the argument. The two
limits are successive. No estimate uniform in $q$ for the prime limit
is required.

## 1. Conditioning and competing slopes

Write $e_\ell=(-6p/\ell)$ for the Legendre symbol at a prime $\ell\ge5$.
By [Sections 1–5 of the tail proof](tail.md), winning requires
$p\equiv1\bmod24$, $e_5=+1$ and $e_q=+1$. At $x=q$ in class 17 it
requires $e_7=-1$, and at $x=7q/25$ it requires $e_7=+1$. Indeed in
each branch of the tail test one passes from $S_R\le t_x$ to $S_R<t_x$
by including the endpoint in the prime cutoffs. The only new sign test
is at $q$ in the branches just specified, or at $q$ in both branches
for classes 13, 19 and 23. The remaining restrictions involve only the
residue modulo 24 and signs at other primes.

Thus $p\bmod q$ is uniform among the units giving $e_q=+1$. In the
$7q/25$ row, $p\bmod7$ is independently uniform among the units giving
$e_7=+1$. This follows by CRT and the prime number theorem for the
fixed modulus $L$ as in [Section 4 of the spectrum proof](proof.md).
It applies even if the two branches at 7 have different weights.

For all sufficiently large winning primes, only directions of score
exactly $s$ can give $B(p)$. Indeed the uniform truncation in
[Section 2 of the spectrum proof](proof.md) puts all $d>R$ below $s$
by a fixed gap. For $d\le R$ the list of scores is finite and the
corrections to $h^+/p$ are $O_R(1/p)$. We must still find **all**
directions tying at $s$.

For $d\ge300$, [Section 3 of the spectrum proof](proof.md) forces a
left block with $k=6$, $1\le W\le6$, $d=24b-W^2$ and $d=W^2x$.
For $x=7q/25,q/5,q/25$ integrality forces $W=5$. For $x=q/3$ the
possibilities are 3 and 6. The latter would have $d=12q$ and would
require $q\equiv19\bmod24$ by the local table in
[Section 3 of the tail proof](tail.md). For $x=q$, that same table
requires the factor of $d$ supported on 2 and 3 to be
$1,4,3,8,1,12$ for $W=1,\ldots,6$ respectively. This excludes
$W=3,4,6$. Both $q$ and $25q$ are 17 modulo 24, excluding $W=1,5$.
This leaves exactly the indicated $(d,W)$ whenever $d\ge300$.

## 2. The short axes at equality

Write $x=Aq/C$ in lowest terms. A score $4m/d=s$ requires
$d=aAq$ and $24m=a(Aq+C)$ for a positive integer $a$.
For $x=q/3$ this requires $3\mid a$ and $q>60$, giving only
$(q,d,m)=(61,183,8)$ below 300. For $x=q$ it requires $4\mid a$
and $q>20$, giving only $(41,164,7)$. The $7q/25$ and $q/25$
rows have $Aq>500$. In the $q/5$ row $q>100$, leaving $d=q,2q$.
The latter is impossible since $4kb-W^2$ cannot be 2 modulo 4.

In these short cases $m\le12$. At the first layer with a missing
primitive lift the missing vector must have primitive projection.
Indeed, write a nonprimitive projection as $g(i,j)$ with $g>1$ and
$\gcd(i,j)=1$. Then $m/g^2\le3$ is squarefree. The lift of $(i,j)$
at height zero has a matching lift on the right by the earlier-layer
test in [Section 1 of the spectrum proof](proof.md), with the same
signed label $\lambda(i,j)$ after adjusting the height. Its projection
is primitive by squarefreeness. Multiplying that lift by $g$ and adding
the original height $z$ along the axis preserves the label of the missing
vector and gives a primitive lift since $\gcd(g,z)=1$. This contradicts
the difference of the layer profiles.

For $d=q$ in class 19 the possible primes are $139,163,211,283$,
giving $m=6,7,9,12$. A primitive representation of $m$ by
$F(i,j)=bi^2-Wij+kj^2$ would make $-d$ a square modulo $4m$ by
extending the representing vector to a binary basis and taking the
discriminant. Here $-d\equiv5\bmod4m$, impossible modulo 3 or 7.

For $d=183,164$ one has $k\le\sqrt{d/3}<8$ and

$$
4km=di^2+(2kj-Wi)^2.
$$

Thus $|i|\le1$. If $i=0$, primitivity gives $k=m$. This is too large
for 183, and for 164 the equation $28b-W^2=164$ with $b\ge7$ and
$0\le W\le7$ has no solution. Take $i=1$ up to sign. The nonnegative
possibilities for $4km-d$ are $9,41$ at 183 and $4,32$ at 164. In
each case only $k=6$ works, with $j=0$ and $W=3,2$ respectively.
Thus the same table applies to these two short axes. The boundary
$x=20$ has its own change of sign conditions in the tail theorem and
is outside this result.

## 3. From a tied direction to the exact maximum

For the unique row parameters put $b=(d+W^2)/24$, so $s=4b/d$.
For each solution of

$$
p\equiv-6u^2+Wuv-bv^2\pmod d
$$

put $t=\|Wu-2bv\|_d$, the least absolute residue. We claim that for
all sufficiently large winning primes

$$
B(p)=sp+\frac{T^2}{d},\qquad T=\max_{u,v} t.
$$

For the upper bound, the left model has a basis with norms $d$,
$g=(24p+\|Wv-12u\|_d^2)/d$ and $n=(4pb+t^2)/d$, obtained by
centering the two lifts along the axis. Here $d,g<p/6<n<p$ for
large $p$ since $d\ge164$. The right model must represent $d,g$ by
the first excess formula at slope $s$. It misses $n$ by
[three-norm rigidity](../limits/README.md), giving $h^+\le n$.

Conversely, the [second completion](long-axis.md) realizes $n$ as the
first excess for every such solution, since $W<6$. Its proof also
works at 164 and 183. For $p\ge d^2$ the bound
$g/p\le(24+1/4)/d<1/6$ still recovers the plane, and
$n/p\le1/6+(6+1/4)/d<1$. In both cases $b>6$ and $4b-6>b$,
so the unique minimizing projection off the plane up to sign is
$(1,0)$. The gluing and rigidity arguments are unchanged. This proves
the claim, including attainability of every candidate before taking
the maximum.

## 4. The roots and the largest centered lift

Put $a=Wu-2bv$. Modulo $q$ one has

$$
(12u-Wv)^2\equiv-24p,\qquad
12a\equiv W(12u-Wv),\qquad a^2\equiv-4bp.
$$

Both signs of the root occur by taking $v=0$ locally. Since
$q\nmid24b$ and $e_q=+1$, the unordered root pair $\{\pm r\}$ identifies
$p\bmod q$ uniquely and $r$ is uniform on $1,\ldots,(q-1)/2$.
The local restrictions modulo $c$ combine independently with these
roots by CRT.

* For $c=1$, $T=r$. For $c=5$, both $W$ and $b$ are multiples of
  5, so $a\equiv0\bmod5$ and the local equation is soluble by
  $e_5=+1$. The result is $T=5\|5^{-1}r\|_q$, giving the claimed
  uniform law.
* For $c=4$, $b=(q+1)/6\equiv3\bmod4$. The local equation requires
  odd $v$ and permits either parity of $u$. Thus $a$ can be 0 or 2
  modulo 4. The two absolute lifts are $r,2q-r$ for even $r$ and
  $q-r,q+r$ for odd $r$. Their maximum runs once through the even
  integers strictly between $q$ and $2q$, since it determines $r$
  up to sign modulo $q$.
* For $c=3$, $b=(q+3)/8\equiv2\bmod3$. The local equation permits
  either unit $v$ and gives $a\equiv\pm1\bmod3$. For $c=7$ the
  calculation modulo $q$ applies also modulo 7 since $7\nmid24bW$
  and $e_7=+1$. Therefore in both cases $a\bmod c$ runs through a
  pair $\{\pm h\}$, with $h$ uniform on $1,\ldots,(c-1)/2$ and
  independent of $r$.

For $c=3,7$ a pair $(r,h)$ gives exactly two absolute lifts after
centering modulo $cq$. Orient the larger as $t>0$. Orient the other
to agree with $t$ modulo $q$, so it is $t-kq$ and equals $-t$ modulo
$c$. Its absolute value is smaller precisely when $0<kq<2t$.
Together with $2t<cq$ this gives the defining conditions of
$\mathcal A_{c,q}$. Conversely, such a $t$ is a unit modulo $c$ by
the congruence and $1\le k<c$. If $q\mid t$, then $2t/q$ and $k$
would be distinct congruent integers strictly between 0 and $c$.
Thus $t$ determines two nonzero root pairs, and $t-kq$ is the smaller
lift. This bijection proves both the cardinality and uniformity.

Finally, for $c=3,7$ the interval $j/2<t/q<(j+1)/2$ admits exactly
$j$ residue classes of $t$ modulo $c$, one for each $k=1,\ldots,j$.
A subinterval of length $u$ there contains $juq/c+O(1)$ points.
Dividing by $(c-1)(q-1)/4$ gives the stated densities and uniform
error, since there are only finitely many intervals and no endpoint
atoms. For $c=1,4,5$ the same estimate follows from a single arithmetic
progression. The increasing map $H\mapsto H^2/c$ preserves the uniform
bound on distribution functions.
