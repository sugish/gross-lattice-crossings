# Local sparsity and two orientations on the original rows

Use the notation of [the rectangle estimate](high-delay-rectangles.md)
with $X=P^x$, $XY=H^2$, $U=TX$ and $V=TY$. Work in the indicated
dyadic block. Row labels, windows and input sets are unchanged.
Let $D_u,D'_v$ be the degrees at $u,v$ of the support of $A_r$,
with the dependence on the fixed row suppressed.

**Proposition.** In any box with sides $O(X),O(Y)$ the number of
positive entries of $A_r$ is at most $P^{0.368}$ for all sufficiently
large $P$. In one row the number of entries for which **both**
$D_u>P^{0.123}$ and $D'_v>P^{0.123}$ is
$O(M_r P^{-0.0005+o(1)})$. Consequently, after splitting the
bilinear form into at most two pieces, every same-row term is
negligible in the appropriate squared sum. The two remaining
different-row sums have different masks. We do not claim a bound
for the whole same-row term in either single orientation at balance.

## 1. The case of a rational centre

Let $W$ count entries in a box centred at $u_0,v_0$, and put
$D=P^{0.028}$. Constants implicit in the side lengths are fixed.
Suppose some integer $1\le m\le D^3$ satisfies
$$
 \|mu_0/q\|\le (U/Q) P^{-0.135},\qquad
 \|mv_0/q\|\le (V/Q) P^{-0.135}.
$$
Write $a,b$ for the respective nearest integers. Fix an integer
point $u_*,v_*$ of the box. For every positive entry we have
$$
 m(uv+4j^2)-q(av+bu)= kq .
$$
The left hand side differs from its value at $u_*,v_*,j=0$ by
$O((UY+VX)P^{-0.135}+mH^2)$, by expansion at this point, so
there are $O(1+HP^{-0.135}+D^3H^2/Q)$ possible $k$. For fixed
$k,j$ the product
$$
         (mu-aq)(mv-bq)=mkq-4m^2j^2+abq^2
$$
is fixed and nonzero whenever a point occurs, since $uv$ is a
unit and $m<q$. There are $O(J_0)$ admissible $j$, giving
$W\ll P^{0.364625+o(1)}$ by the divisor bound.

## 2. Counting a fixed shift

In the remaining case partition the box into $O(D^2)$ smaller
boxes of side lengths at most $X/D,Y/D$. Count ordered pairs of
distinct entries with the same $j$ in the same small box. Write
$h,z$ for the differences in $u,v$. Both are nonzero since the
points are units and both side lengths are below $q$. We have
$$
               zu+hv+hz=\ell q.                                  \tag{1}
$$
For fixed $h,z$ only one $\ell$ occurs over the original box by
$XY=o(q)$. Put $g=(|h|,|z|)$, $h'=h/g$, $z'=z/g$. Use dyadic
$E\ge D$ with
$$
           1/(2E)<\max(|h|/X,|z|/Y)\le 1/E.
$$
Starting from a solution $u_*,v_*$, all positions have
$u=u_*+h'k$, $v=v_*-z'k$ with $|k|\ll L=gE$. The condition on
the input becomes
$$
      (2j)^2\equiv A k^2+B k+C\pmod q,\qquad
      A=h'z',\quad B=u_*z'-v_*h',\quad C=-u_*v_* .               \tag{2}
$$

Unless $A$ is a positive square, the number of positions for
these differences is $O(P^{o(1)}\sqrt L)$. Indeed choose
$1\le d\le\lceil\sqrt L\rceil$ and $b$ with
$|Bd-bq|\le q/\sqrt L$ by Dirichlet approximation. In each
class $k=k_0+dn$ the term $Bk$ becomes $Bk_0+(Bd-bq)n$ modulo
$q$. Partition each class into stretches of $O(\sqrt L)$ terms,
using $O(\sqrt L)$ stretches in total since $|k|\ll L$. The new
linear term varies by $O(q)$ on each, and
$|A|L^2\ll XY=o(q)$. Thus only $O(1)$ lifts of the congruence
are needed on each stretch, giving equations
$$
                (2j)^2=A d^2 n^2+B_1 n+C_1
$$
with coefficients of polynomial size. Completing the square gives
$s^2-A t^2=B_1^2-4A d^2 C_1$ with $s=2Ad^2n+B_1$, $t=4dj$.
The right side cannot vanish at a solution since $t\ne0$ and
$A$ is not a positive square.

For clarity, this last equation has $P^{o(1)}$ solutions of
polynomial size uniformly. Absorb the square part of $A$ into $t$
and remove $(s,t)$, whose square divides the nonzero right side.
For the resulting $s^2-A_0t^2=N$ in coprime integers, $t$ is a
unit modulo $|N|$, so $s/t$ belongs to one of $P^{o(1)}$ root
classes of $A_0$ there by squarefreeness and CRT. The ratio of
two elements $s+t\sqrt{A_0}$ from the same class has integral
coefficients and norm one. For negative $A_0$ there are at most
four such units. For positive $A_0$ the absolute value of any
such unit exceeding one is at least $2+\sqrt3$ by its integral
real part. Thus there are $O(\log P)$ possible elements per
class up to signs, since their absolute values and reciprocals
are polynomially bounded.

## 3. Summing the shifts

First consider $A$ not a positive square. For $g>D^2$ there are
$O(H^2/(E^2g^2))$ shifts per $g$, using that neither coordinate
vanishes. Multiplying by $\sqrt{gE}$ and summing costs
$O(H^2 E^{-3/2}/D)$ up to $P^{o(1)}$.

For $g\le D^2$, (1) requires
$$
               \|(z u_0+h v_0)/q\|\ll 1/D .
$$
Majorize this arc by a constant times $1/D$ times the Fejér
kernel of order $\lfloor cD\rfloor$, $c$ a sufficiently small
positive constant. Count all nonzero $h,z$ of the indicated
sizes divisible by $g$, dropping exactness of the gcd. The
constant term gives $O(H^2/(DE^2 g^2))$. For each positive
frequency $b<cD$ one geometric progression saves: apply the
failure of §1 with $m=bg$. If $\|mu_0/q\|>(U/Q)P^{-0.135}$,
the sum over $z/g$ costs $O((Q/U)P^{0.135})$ and the sum over
$h/g$ costs $O(X/(Eg))$. The other possibility gives the same
bound since $XQ/U=YQ/V=H$. Thus all nonconstant terms together
cost $O(HP^{0.135}/(Eg))$ as the majorant has bounded Fourier
coefficient sum. Multiply both estimates by $\sqrt{gE}$ and
sum over $g\le D^2$ and dyadic $E\ge D$. Including the larger
$g$, the cost is
$$
 \ll P^{o(1)}(H^2D^{-5/2}+HP^{0.135}\sqrt D)
 \ll P^{0.42975+o(1)}.                                           \tag{3}
$$

For $A$ a positive square, $|h'|,|z'|$ must both be squares by
coprimality. There are $O(H/(Eg))$ such directions for each
$E,g$. Use the trivial $O(gE)$ positions if $g\le P^{0.17}$,
for a total $O(P^{0.419875+o(1)})$. For larger $g$ there are
$O(H/(D P^{0.17}))$ possible directions in all. At each original
entry and fixed direction, (1) implies
$$
        z'u+h'v+g h'z'\equiv0\pmod{q/(q,g)} .
$$
Two different $g$ with the same $(q,g)$ are impossible. Indeed
if $g_*$ is the larger one, then $g_*^2|h'z'|\le XY/D^2<q$,
so the difference of the left sides is nonzero and smaller than
the modulus in absolute value. This part costs
$O(WP^{0.051875+o(1)})$ by the divisor bound.

Finally Cauchy on the $O(J_0D^2)$ choices of input and small box
shows that the total pair count is at least
$c_1 W^2/(J_0D^2)-W$ for an absolute constant $c_1>0$ depending
only on the box size bounds and the fixed model. At $W=P^{0.368}$
the quadratic term has exponent $0.43025$, strictly exceeding
(3) and the bounds for the square directions. The comparison
only improves for larger $W$, proving the local claim.

## 4. Very few edges have high degree at both ends

Tile the block with boxes of sides $X,Y$ on the two axes. For a
box meeting the support, let $W_i$ be its number of entries after
enlargement by a sufficiently large fixed factor, always restricted
to the original block. This includes all neighbours of either
endpoint of each original edge by $|uv-Z_r|\ll QH$. Thus
$$
          \max_i W_i\le P^{0.368},\qquad
          \sum_i W_i\ll M_r P^{o(1)},
$$
the second bound by bounded overlap and the divisor estimate for
the number of factorizations.

Put $L=P^\sigma$ with $0.123\le\sigma\le0.124$. Keep only edges
of the original box with both degrees exceeding $L$ in the full
row. On either side there are at most $n_i=W_i/L$ vertices with
such a retained edge. If $F_i$ counts the retained edges and
$C_i$ the ordered rectangles in the original box, then
$$
                 F_i\ll n_i+n_i^{3/2}+\sqrt{n_i C_i}.              \tag{4}
$$
Indeed, the sum of the squares of the retained degrees on one
side is at most $F_i+n_i^2+C_i$. For distinct vertices on the
other side the common-neighbour counts $d$ satisfy
$d\le1+d(d-1)$. Cauchy proves (4). The $C_i$ sum to at most
$M_r P^{o(1)}$ by the
[same-row rectangle bound](high-delay-rectangles.md).
Hence by another Cauchy the number of such edges is at most
$$
     M_r P^{o(1)}
     \left(L^{-1}+P^{0.184}L^{-3/2}+L^{-1/2}\right)
     \ll M_r P^{0.184-1.5\sigma+o(1)} .                          \tag{5}
$$
This gives the proposition at $\sigma=0.123$ and a saving of
$P^{0.002-o(1)}$ at $\sigma=0.124$.

## 5. Removing all same-row terms after a split

For $U\le P^{0.49965}$ use the conclusion of
[the earlier estimate, §4](high-delay-rectangles.md#4-offsets-and-choice-of-orientation)
with shared $u$ throughout. For larger $U$ put $L=P^{0.124}$
and split each $G_r$ as follows, with no changes to its entries
other than the indicated masks.
$$
     G_r^{(1)}=G_r\mathbf1_{D_u\le L},\qquad
     G_r^{(2)}=G_r\mathbf1_{D_u>L}.
$$
Use shared $u$ for the first form and shared $v$ for the second.
We have
$$
 \sum_u\left(\sum_v|G_r^{(1)}(u,v)|\right)^2+
 \sum_v\left(\sum_u|G_r^{(2)}(u,v)|\right)^2
                   \ll M_r L P^{o(1)} .                         \tag{6}
$$
The comparison entries have total $O(M_r)$ and sum to $O(1)$ in
any row or column of the matrix since $\max(X,Y)J_0/Q\ll1$
in this range. For $A_r$ the first estimate uses degree at most
$L$ and bounded entries. The second uses the same bound for
$D'_v\le L$. On the remaining columns the total number of
retained positive entries is $\ll M_r P^{-0.002+o(1)}$ by (5).
The maximum column degree is at most
$P^{o(1)}\sqrt X\ll P^{0.1249375+o(1)}$ by
[the degree bound (5)](high-delay-rectangles.md#4-offsets-and-choice-of-orientation),
so this part also satisfies (6).

For coefficients of modulus at most one apply Cauchy separately
to the two forms before squaring. The same-row terms then cost
at most
$$
       \frac{\max(U,V)}{\mathcal M^2}
                 \sum_r M_r L P^{o(1)}
                    \le P^{-0.000275+o(1)}
$$
in the squared relative estimate. The remaining terms are
$$
 \sum_{r\ne s,u,v,v'}\beta_v\overline{\beta_{v'}}
              G_r^{(1)}(u,v)G_s^{(1)}(u,v'),\qquad
 \sum_{r\ne s,v,u,u'}\alpha_u\overline{\alpha_{u'}}
              G_r^{(2)}(u,v)G_s^{(2)}(u',v).
$$
Thus sufficient upper bounds for the two terms are respectively
$o(\mathcal M^2/(U\log^2 P))$ and $o(\mathcal M^2/(V\log^2 P))$.
The masks depend on the row. No bound for unmasked signed sums
is assumed to persist under this operation.

## 6. Consequence for different-row offsets

In [the clustered-offset argument](cross-count.md) the total
absolute mass of the first factor in its box of side lengths
$O(XR/|s-r|),O(YR/|s-r|)$ is now
$$
       \ll P^{o(1)}\frac{R}{|s-r|}
                      \min\{X\sqrt H,P^{0.368}\}.
$$
Indeed cut the allowed $u$ interval into pieces of length $X$.
Within each, $uv=Z_r+O(QH)$ restricts $v$ to length $O(Y)$.
Use the proposition for $A_r$ and $XY J_0/Q\ll P^{0.2495}$
for $B_r$. Taking the minimum with the former estimate proves
the claim, also under either mask.

All the offset budgets there may therefore be multiplied by
$\max(1,P^{x-0.2430625})$. In particular at $U=\sqrt P$
either orientation admits $P^{0.131225}$ arbitrary offsets or
$P^{0.0062875}$ intervals of length $H$, chosen separately for
each ordered pair of distinct rows.

## 7. Localizing the remaining signed sums

Write $U\asymp P^a$, $0.3754\le a\le0.5$, absorbing the possible
factor $\sqrt2$ at the upper end. Put
$$
      \rho(a)=\max(0.49965-a,\ a-0.49810)\ge0.000775 .
$$
We may localize the different-row tests to pairs with matching
labels. For each common endpoint separately, assign at most
$O(P^\lambda)$ labels arbitrarily to the incident entries, including
their row indices. For each entry we may also exclude any
$O(P^\delta)$ partner rows, with no symmetry requirement. Here
$\lambda,\delta\ge0$ and $\lambda+\delta\le\rho(a)$.

For $a\le0.498875$ use the unsplit form with shared $u$.
Otherwise discard the positive $A_r$ entries with both degrees
above $P^{0.12268}$ **before** Cauchy. The counting argument for
(4) works for any threshold $L\ge1$. In the first bound in (5),
at $L=P^{0.12268}$ the largest term in parentheses is
$P^{0.184-1.5(0.12268)}=P^{-0.00002}$. Thus the total cost before
normalization is $O(\mathcal M P^{-0.00002+o(1)})$. Keep
all $B_r$ entries. Use the two masks in §5 with threshold
$P^{0.12268}$ and the original degrees. In either case write
$y\asymp W$ for the shared variable, $x\asymp F=P/W$ for the other,
and $K_r(y,x)$ for the resulting matrix in that orientation.
For any $|b_x|\le1$ a sufficient upper bound in each orientation is
$$
 \operatorname{Re}\sum_{y,r\ne s,x,x'}^*
 b_x\overline{b_{x'}}K_r(y,x)K_s(y,x')
 \ \le\ o\!\left(\frac{\mathcal M^2}{W P^\lambda\log^2 P}\right).
$$
The star requires matching labels and no exclusion from $(y,r,x)$
to row $s$. The factor $P^\lambda$ in the denominator is essential
to this reduction. No assertion of cancellation on this set is made.

Indeed $\sum_{r,y,x}|K_r(y,x)|\ll\mathcal M P^{o(1)}$ and
$\sum_x |K_r(y,x)|\ll P^{d+o(1)}$ for each $r,y$, with
$d=0.1249375$ in the unsplit case by
[the degree estimate (4)](high-delay-rectangles.md#4-offsets-and-choice-of-orientation)
and $d=0.12268$ otherwise. In the latter case this follows from
the masks and the initial deletion, since even at the extended
cutoff $\max(X,Y)J_0/Q\ll P^{0.00075}$. Cauchy in $y$ and the
label costs $O(WP^\lambda)$. The same-row and excluded terms in
the expanded square then cost, relative to $\mathcal M^2$, at most
$$
   \frac{W P^{d+\lambda+\delta+o(1)}}{\mathcal M}
          \le P^{-0.0000375+o(1)} .
$$
This proves the reduction.

For example label by $(\lfloor Bx/F\rfloor,x\bmod m)$ with positive
integers $B,m$ and $Bm\le P^{\rho(a)}$, taking $\delta=0$ and using
$Bm$ instead of $P^\lambda$. Only
$$
  |x'-x|\ll F/B,\qquad m\mid x'-x,\qquad |s-r|\ll R/B
$$
remain, since the windows imply
$|s-r|/R\ll |x'-x|/F+1/T$ and $B<T$. With $m=1$ and maximal $B$,
at $a=0.3759$ the row distance is $O(P^{0.00125})$, and at
$a=0.5$ it is $O(P^{0.1231})$. The matching-label restriction must
still be kept when testing a signed sum.

## 8. Formal scope

[CrossLocal.lean](../../../lean/GrossCrossings/Directional/CrossLocal.lean)
checks the small-box collision lower bound, product and shift identities,
the quadratic progression, the Pell equation and its integral quotient,
and uniqueness for the large square directions. The bounds on numbers
of solutions, the exponential sum and the passage to the two weighted
estimates are paper arguments.
