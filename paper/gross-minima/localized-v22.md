# Localizing the shared-diagonal obstruction

Use the notation, test and centre of [the obstruction](obstruction-v22.md#1-statement),
including $5/6\le\beta\le6/7$, $0<\tau<1/3$, $B=U^2$, $Q=BH^\tau$
and $\Delta=1/(8N)$. The costs below allow $R^{o(1)}$ via $\lesssim$.
Write $S_i=R^2\langle G_C,G_{C'}\rangle$ for an ordered pair $i$.

**Proposition.** In the selected family $\mathcal A_1$ of
[three different diagonal values](three-diagonals-v20.md#1-statement-and-normalization),
all but $o(T^2/H)$ edges satisfy
$$
 S_i\gg R^2 U/N .                                                   \tag{L1}
$$
In fact every subset $\mathcal E\subseteq\mathcal A_1$ satisfies
$$
 R^{-2}\sum_{\mathcal E}S_i\ \ge\ c_*|\mathcal E|U/N-o(Th)
                                                                    \tag{L2}
$$
with $c_*>0$ and uniform error. This permits arbitrary deletions
leaving positive density relative to $T^2/H$. The same conclusions hold
for a shared second entry and, in a box specified below, a crossed
entry. Deletions here concern whole edges with all their denominators.

## 1. Absolute control of the intermediate terms

Keep the selection in [§2 of the obstruction](obstruction-v22.md#2-keeping-a-single-shared-diagonal-for-every-cutoff).
Set $\rho=1/1000$, $J_0=\sqrt U R^{-\rho}$, $V=h^{-1/2}R^\rho$,
$K=R^2/Q$ and $W=V/J_0\asymp R^{3\beta/4-1/2+2\rho}$.
Put $m=HU$, an upper bound up to constants on the partner group size.
From [the intermediate expansion](three-diagonals-v20.md#4-the-intermediate-range)
and [the high fourth moment](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator),
$$
 |A_C(j/d)|\ll hW/\sqrt d\quad(U<d\le Q),\qquad
 \sum_{j\bmod e}^*|A_{C'}(j/e)|^4\lesssim h^2/R^2\quad(e>Q).
$$
Indeed $k=D/d\ge K/2$ in the first range. The dual lattice contributes
$O(1+V/J_0+V^2/k)=O(W)$ points after a rapidly decaying tail, since
$V^2/K\asymp R^{2\rho}H^\tau$ and $\tau(1-\beta)\le1/18<1/8\le3\beta/4-1/2$.
In the second range the dual index $E/e\ll h^{-1}H^{-\tau}$ fits
the fourth-moment proof even for arbitrarily small fixed $\tau>0$.
That estimate uses $e(E/e)=E\asymp R^2$ and allows common factors.
Neither bound needs a power separation from $Q$.

Bound each triangular-kernel product in absolute value. Two distinct
fractions of denominators $d,d'$ within $2\Delta$ on the circle
have at most $O(dd'/N)$ possible numerator pairs. Indeed the nonzero
centred integer difference is a multiple of $(d,d')$, and each such
difference has $(d,d')$ preimages on the full grids.
For two intermediate terms, a fixed reduced fraction occurs
$\lesssim H$ times in its partner group. For each free diagonal,
the off-diagonal entry satisfies a unit square congruence modulo $d>U$.
There are at most $2^{\omega(d)}$ root classes since $d$ is odd.
Equal and unequal fractions therefore cost in total, divided by $Th$,
$$
 \lesssim HhW^2 + m h W^2 Q/N
 \ll R^{-\beta/2+4\rho}+R^{-\beta+\tau(1-\beta)+4\rho}=o(1).
$$

For a mixed term fix the high block and $e>Q$. For each reduced $j/e$
let $K_j$ count the intermediate labels within $\Delta$, with their
blocks, at denominators $d\asymp L$ in $U<d\le Q$.
With $P=mLe/N$ we have
$$
 \sum_j^* K_j\lesssim P,\qquad
 \sum_j^* K_j^2\lesssim (1+B/L)P + m^2 L^2/N .
$$
The first bound uses the distinct-fraction count. For the second,
equal intermediate fractions have multiplicity $O(1+B/L)$ by spacing
of distinct minors divisible by the denominator. Unequal intermediate
fractions lie within $2\Delta$ and determine at most one possible
$j/e$ since $2e\Delta=o(1)$. Divisor factors are absorbed throughout.

Use Hölder and $\sum K_j^{4/3}\le(\sum K_j)^{2/3}(\sum K_j^2)^{1/3}$.
The absolute mixed cost for both orders summed over all blocks and
divisors, divided by $Th$, is bounded up to subpowers by the maximum of
$$
 W\sqrt{h/R}\ L^{-1/2}P^{3/4}(1+B/L+m L/e)^{1/4}.
$$
Its fourth power is proportional to $e^3(L+B)+m L^2 e^2$. Take
$L=Q$, $e\asymp R^2$, where $m Q/R^2\ll R^{-1/36}$. The result is
$\ll R^{1/4-3\beta/8+\tau(1-\beta)/4+2\rho}\le R^{-7/144+2\rho}$
up to a constant. Thus every intermediate term can be removed at
total absolute cost $o(Th)$.

The small-denominator argument [(T3)](three-diagonals-v20.md#3-very-small-denominators)
already bounds absolute errors summed over edges, using $F_C\ge0$.
The repeated vectors in [(T2)](three-diagonals-v20.md#2-a-subset-and-its-full-counts)
contribute at least $c_*U/N$ to every full inner product. This proves
(L2), hence (L1) by applying (L2) to edges below half this threshold,
since $(T^2/H)U/N=Th$.

## 2. Other positions of the shared entry

For $b=b'$ use $(y,x),(y,u)$ in (T2), with $u,x$ the two off-diagonal
entries. All estimates above apply with this fixed coordinate.
For a single test exhibiting both aligned and crossed families, take
the scaled box $(0,3c)\times(2c,5c)\times(c,2c)$ for sufficiently
small fixed $c$. Put $I_j=(2(j-1)c,(2j-1)c)$ in scaled diagonal
coordinates. Use the subboxes $(I_2,I_3)$ and $(I_1,I_2)$ with
$a=b'$ and $b,a'$ in the two outer intervals. Each selected minor
is unique even relative to the entire box. The swapped pair of
diagonals falls outside it, and unequal diagonal products cost
$\lesssim H^4=o(T)$ collisions as in (T2). The same subboxes each
supply both aligned families.

There are $\asymp T^2/H$ crossed pairs after selection. Among triples
of even diagonals and two odd off-diagonals the fraction removed by
$(ab,u)>1$ or $(a'b',x)>1$ is at most
$4\sum_{p\ {\rm odd\ prime}}p^{-2}+o(1)\le4(\pi^2/8-1)+o(1)<1$,
by progression counting up to $p\ll U$ as in (T2). Further exclusions
of $o(T)$ blocks lose $o(Tm)$ pairs. For a free odd $y\in(cU,2cU)$
use the matrix with diagonal $(a,b,a')$ and upper entries $(u,x,y)$
in positions $(12,13,23)$. The orders $(1,2,3)$ and $(3,1,2)$ give
vectors $(x,y),(y,u)$ of weight one and the same determinant $2n$.
The small-denominator and intermediate estimates use only the group
size, the unit-root counts and uniqueness, all valid here.

## 3. Necessary size of the weight

For any positive-density subset of one of these families the argument
of [the shift lower bound](obstruction-v22.md#3-forcing-a-global-shift-lower-bound)
applies verbatim by (L2). Thus (G) still fails if the retained tuples
include such a subset, even when every other family has been removed.

For the [physical gaps](shift-v22.md#1-weighted-reduction) allow arbitrary
weights $\omega_i\ge1$ and put $A=(D,E)$,
$\Omega_{\mathcal E}=(H/T^2)\sum_{\mathcal E}\sqrt A\,\omega_i$.
Cauchy on these edges and the $O(X)$ window starts gives
$$
 \frac{\mathcal D_w+2\mathcal V_w}{J}
 \gtrsim \frac{R^4 h^2 H}{X\Omega_{\mathcal E}}
 \asymp\frac{R^{4-4\beta}}{\Omega_{\mathcal E}}
$$
for $|\mathcal E|\gg T^2/H$. The diagonal proof there drops
$1/\omega_i\le1$, so at its specified $J$ the diagonal divided by
$J$ is $\lesssim R^{9-10\beta-1/4000}$. Thus (Gw) with saving
$\delta>0$ requires $\Omega_{\mathcal E}\gtrsim R^{6\beta-5+\delta_*}$,
$\delta_*=\min(\delta,1/4000)$. Since
$\sum_{\mathcal E}\sqrt A\lesssim T^2/H$ by the same unit-root count
as (D), all but $o(T^2/H)$ edges in each family must have
$\omega_i\ge R^{6\beta-5+\delta_*-\epsilon}$ for every fixed $\epsilon>0$.
In particular a uniform cap $O(H^\lambda)$ on one such family
requires $\lambda>(6\beta-5)/(1-\beta)$. This tends to one as
$\beta\uparrow6/7$. This is a necessity test only. It does not prove
(Gw) or force an obstruction after removing every shared entry.
