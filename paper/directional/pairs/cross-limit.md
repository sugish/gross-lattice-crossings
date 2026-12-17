# Cross-row ratios of small height

Use [the original rows](strip-balanced-model.md) and the two orientations in
[the repeated-neighbour estimate](high-delay-rectangles.md#4-offsets-and-choice-of-orientation).
The translations are zero. Write $R=P^{1/8}$, $Q=P^{1/2}$,
$T=P^{0.250125}$, $H=P^{0.249875}$, $J_0=P^{0.24975}$ and
$M_0=J_0 H=P^{0.499625}$. There are $P^{1/8+o(1)}$ rows.
As there, $A_r$ is restricted to inputs coprime to $q_r$,
$B_r$ is the unrestricted comparison and $G_r=A_r-B_r$.

**Proposition.** Take $W=U$ or $V=P/U$, where
$P^{0.3754}\le U\le\sqrt{2P}$. In the squared sum write $a,a'\asymp W$
for the two factors with common neighbour $b\asymp P/W$, so that the
two integers are $ab,a'b$. Set
$$
 D_*=\max\left\{ W P^{-0.250275},
                  \min\{H,\sqrt W P^{-0.0002}\}\right\}.
$$
Then
$$
 \sum_{r\ne s}\ \sum_{\substack{a,a',b\\
             \max(a,a')/(a,a')\le D_*}}
          |G_r(a,b)G_s(a',b)|
       \ll W P^{0.249225+o(1)} .                                  \tag{1}
$$
For example one can remove all reduced ratios up to height $P^{0.1875}$
throughout the range, and $P^{0.2498}$ when $W=\sqrt P$.
In the orientation $W=V$ the first cutoff alone handles
$(a,a')\gg P^{0.250275}$ up to constant factors. Multiplying (1) by
$(P/W)/\mathcal M^2$ costs $P^{-0.000025+o(1)}$ in the squared relative
estimate. This leaves the higher ratios and the relevant same-row terms.

## 1. Separation on the actual windows

Write $q_r=(13r^4+2r^2-3)/12$ and $Z_r=3q_r^2$.
Since $Z_r\in[1.2P,1.8P]$ and $Z_r\sim169r^8/48$, the prime indices
satisfy $4R/5\le r\le R$ for large $P$. Both supports have
$|n-Z_r|\ll QH=o(R^6)$, hence $|n-Z_r|\le r^6$. In particular
$$
     169r^8\le48n\le169(r^8+r^6)
$$
by $48Z_r=169r^8+52r^6-74r^4-12r^2+9$.
Let $n,m,n',m'$ lie in rows $r,s,r',s'$ respectively, with $r\ne s$.
If the ordered pairs differ, $A=rs'$ and $B=r's$ are distinct by
primality. For $A>B$,
$$
 \frac{48^2}{169^2}(nm'-n'm)
 \ge A^8-B^8-B^6(r'^2+s^2+1)\ge 3B^7 ,
$$
since $A\ge B+1$ and $r'^2+s^2+1\le5B$. Reverse the comparison for
$B>A$. Thus different ordered pairs have ratios $m/n$ separated by
$\gg R^{-2}$. In particular a given $a'/a$ picks at most one ordered
pair of distinct rows, even as the common neighbour varies.
See [CrossSeparation.lean](../../../lean/GrossCrossings/Directional/CrossSeparation.lean)
for the window comparison.

In particular every rectangle $a_i b_j$ ($1\le i,j\le2$) of supported
products has either constant row labels along each horizontal line or
constant labels along each vertical line. Indeed the two vertical
ratios agree, so either both columns have equal labels within the
column or both have the same ordered pair of distinct labels.

Write $a'/a=c/d$ in lowest terms with $c,d\asymp D$ in a dyadic block.
The number of admissible triples consisting of a row pair and a reduced
ratio is at most
$$
           \ll \min\{D^2,R^2(1+D^2/T)\}.                            \tag{2}
$$
Indeed each ratio occurs in at most one pair. Conversely each row pair
requires $c/d=Z_s/Z_r+O(1/T)$, and two distinct such fractions are
separated by $\gg D^{-2}$.

## 2. Counting the common multiples

The two integers are $dn,cn$ for some $n$, giving $P^{o(1)}$ choices
of $a,a',b$ by factoring $n$. For one ratio and row pair we have the
bound
$$
             \ll P^{o(1)}(M_0/D+\sqrt H).                           \tag{3}
$$
Indeed, all entries are bounded. To sum the $A_r$ factor, we may
assume $(d,q_r)=1$ and $d$ odd by the unit and parity conditions,
then use [the individual modulus estimate](high-count.md#1-a-square-root-error-at-each-modulus)
at $d$. Each $B$ entry is $O(J_0/Q)$, and there are $O(1+QH/D)$
possible $n$. In fact any product containing a $B$ entry costs at
most $O(P^{o(1)}(M_0/D+\sqrt H)J_0/Q)$ by summing the other factor.

For $D\le H$ we improve the bound to
$$
                 \ll P^{o(1)}J_0\sqrt{H/D}                          \tag{4}
$$
except when $(q_r,q_s)>P^{0.2}$. The $B$ terms already satisfy (4).
For $A_r A_s$, fix the first rounded input $j$ in row $r$ in
$O(J_0)$ ways. Since
$$
 dn=3q_r^2+4q_r(j-l)-4j^2,
$$
the integer $l$ lies in one residue class modulo $d$. Consider two
different solutions with this $j$ and put $z=(l-l')/d\ne0$. The second
row inputs $i,i'$ then satisfy
$$
           i^2-i'^2\equiv c q_r z\pmod {q_s},
              \qquad 0<|z|\ll H/D .
$$
The difference of squares is determined as an integer since $H^2=o(Q)$.
It is nonzero because $(c,q_s)=1$ and $q_s/(q_r,q_s)\gg P^{0.3}>|z|$.
Hence there are $P^{o(1)}$ possible pairs $i,i'$ by divisor counting.
Each $i$ determines $l$ uniquely if it occurs. Indeed two choices
would give a nonzero $z$ with $q_s\mid c q_r z$. It follows that the
number of ordered distinct solutions at fixed $j$ is
$O(P^{o(1)}H/D)$, giving (4).

For fixed $r$ only $P^{o(1)}$ indices $s$ are exceptional: one of the
divisors $g>P^{0.2}$ of $q_r$ must divide $q_s$. The polynomial
$13s^4+2s^2-3$ has at most $4^{\omega(g)}$ roots modulo $g$ by simple
lifting, since roughness excludes all primes dividing the leading
coefficient or the nonzero discriminant. Also $g>R$.

## 3. Two independent shifts

In fact for the same nonexceptional pairs and $D\le H$ we have
$$
               \ll P^{o(1)}(J_0+H/D) .                              \tag{5}
$$
For products with a $B$ entry this follows from the bound after (3).
For $A_r A_s$ count the solutions to
$cN_r(j,l)=dN_s(i,t)$ with the original input conditions.
We have $(c,q_s)=(d,q_r)=1$. Give each solution two independent
integer shifts $1\le h,k\le H$ and write $y=l+h$, $z=t-k$.
Then
$$
       cN_r(j,y)+4d q_s k = dN_s(i,z)-4c q_r h .                     \tag{6}
$$
The triples $(j,y,k)$ and $(i,z,h)$ recover the solution and both
shifts. Allow $|y|,|z|\le 3H$ on the two sides, retaining the rounding
conditions on $j,i$. By Cauchy the solution count times $\lfloor H\rfloor^2$
is bounded by the geometric mean of the two self-collision counts.

A collision of left triples satisfies
$$
       c\{q_r(j-j'-y+y')-(j^2-j'^2)\}+d q_s(k-k')=0.
$$
Thus $k-k'=c w$ and $j^2-j'^2\equiv d q_s w\bmod q_r$.
For $w=0$ this gives $j=j'$, contributing $O(J_0)$ pairs.
For each nonzero $|w|\ll H/D$ the residue is nonzero since
$q_r/(q_r,q_s)\gg P^{0.3}$, so we have $P^{o(1)}$ pairs by the
same integer difference argument as before. Each choice of $w,j,j'$
fixes $y-y'$ and $k-k'$, leaving $O(H^2)$ choices. The other side
has the same bound by interchanging the indices. Division by
$\lfloor H\rfloor^2$ gives (5).
See [CrossCollisions.lean](../../../lean/GrossCrossings/Directional/CrossCollisions.lean)
for the finite shift injection, squared Cauchy bound and collision
arithmetic. The divisor estimates and exceptional-pair count are
arguments on paper.

## 4. Exponents

When $D\ge T$, fix the two rows and $d$. There are $O(1+D/T)$
possible $c$ by the window widths. Sum the first row over multiples
of $d$, bounding the other entry by a constant. Summing over $d$
now costs only $M_0 P^{o(1)}$ before the factor $1+D/T$, as each
integer has at most $P^{o(1)}$ divisors and each row has mass
$O(M_0)$ including its comparison. Hence the block costs
$\ll P^{o(1)}R^2 M_0 D/T=P^{0.4995+o(1)}D$, independently of
any upper limit for the individual modulus estimate.

For $D<T$, (3) is $\ll P^{o(1)}M_0/D$. For $D\le H$ this follows
already by counting one class of $l$ modulo $d$ per $j$, so the
individual modulus estimate is needed only for $H<D<T$.
With (2) the total cost in a block is
$$
 \ll P^{o(1)} M_0(R+R^2D/T)
       =P^{o(1)}(P^{0.624625}+P^{0.4995}D).
$$
This gives (1) for $D\ll WP^{-0.250275}$.
For the second cutoff the exceptional pairs contribute at most
$P^{o(1)}M_0R(1/D+D/T)\ll P^{0.624625+o(1)}$ by (3).
For the others, (2) and (5) give
$$
 \ll P^{o(1)}(R^2J_0+RH+R^2D^2J_0/T+R^2DH/T)
 \ll P^{o(1)}(P^{0.49975}+P^{0.249625}D^2).
$$
This is admissible for $D\ll\sqrt W P^{-0.0002}$. Summing
dyadically finishes the proof.

## 5. Removing every repeated neighbour between rows

Use $W=V$ and put $X=U/T$. For fixed $v,v'$ let $D(v,v')$ count
the common $u$ at which $A_r(u,v)A_s(u,v')>0$ for some $r\ne s$.
The ordered pair of rows is unique whenever $D(v,v')>0$.
**If $U\le P^{0.41661}$, all terms with $D(v,v')\ge2$ can be
discarded** in the different-row part of this orientation, at the
cost in (1), without any height restriction.

Indeed, for this ordered row pair $r,s$, the total absolute product
of $G_r,G_s$ summed over $u$ is $O(D(v,v')+1)$: the terms involving
the comparison use $O(X)$ possible $u$, a pointwise bound $O(J_0/Q)$
for one entry and $O(1)$ for the other. By the rectangle property,
$$
 \sum_{v,v'}D(v,v')(D(v,v')-1)
   =\sum_{r\ne s}\sum_{u\ne u'} d_r(u,u')d_s(u,u'),                  \tag{7}
$$
where $d_r$ counts common $v$ in row $r$ with both $A$ entries
positive. All variables stay in the chosen block.
Use $ab\ll a(a-1)+b(b-1)+\mathbf1_{ab>0}$ for nonnegative integers.
The first two terms on the right of this inequality cost
$R^2 M_0 P^{o(1)}$ by
[the same-row rectangle count](high-delay-rectangles.md#1-a-multiplicative-and-an-additive-identity).

For the last term put $\delta=H^2/Q=P^{-0.00025}$.
Writing $h=|u'-u|$, the common window gives $1\le h\ll X$.
As in [the offset estimate](high-delay-rectangles.md#4-offsets-and-choice-of-orientation),
we need
$$
                \|3q_r h/u\|,\ \|3q_s h/u\|\ll\delta .
$$
Here $\|\cdot\|$ denotes distance to an integer. In fact replacing
the common $v$ in $hv/q_r$ by $3q_r^2/u$ costs $O(XY/Q)=O(\delta)$,
where $Y=V/T$. For fixed $h$, put $L=Qh/U\gg1$. The nearest integer
$k$ to $3q_r h/u$ is positive and $k\ll L$. Each $r,k$ permits
$O(1+U\delta/L)=O(U\delta/L)$ choices of $u$ by the derivative,
since $L\ll H$. Also $\|k q_s/q_r\|\ll\delta$.

The real numbers $\theta=q_s/q_r$ for $r\ne s$ belong to a fixed
compact interval and have spacing $\gg R^{-2}$ by §1 at the centres,
taking square roots. We claim that
$$
      \sum_{\theta}\#\{1\le k\ll L:\|k\theta\|\ll\delta\}
             \ll P^{o(1)}R^2 L\delta .                            \tag{8}
$$
For $L\le\delta^{-1}$, fixing $k$ gives $O(R^2\delta+k)$ by
spacing in $O(k)$ intervals of length $O(\delta/k)$, sufficient
since $R^2\delta^2\gg1$. Otherwise majorize the indicator by a
constant times $\delta$ times the Fejér kernel of order
$B=\lfloor c/\delta\rfloor$ with $c>0$ sufficiently small. Indeed
$B^{-1}|\sum_{j=1}^B e^{2\pi i j x}|^2\gg B$ on the required arc.
The zero frequency contributes $O(R^2 L\delta)$. For
$1\le b<B$ the geometric sums over $k$ cost at most
$$
 \sum_\theta\min(L,1/\|b\theta\|)\ll R^2\log(2L)+bL .
$$
This follows by dyadic subdivision from
$\#\{\theta:\|b\theta\|\le t\}\ll R^2t+b$ for $0<t\le1/2$.
The total nonzero-frequency cost is
$O(R^2\log(2L)+L/\delta)$, proving (8).

Thus the last term costs $P^{o(1)}R^2 U X\delta^2$ after summing $h$.
In total (7) is
$$
        \ll P^{o(1)}(P^{0.749625}+U^2P^{-0.000625})
        \ll V P^{0.249225+o(1)},
$$
since $3\cdot0.41661<1.24985$. In this range, after also using
[the same-row removal](high-delay-rectangles.md#4-offsets-and-choice-of-orientation),
each surviving pair $v,v'$ has at most one actual common neighbour.
Pairs having none still enter through the comparison terms.

For larger $U$ one still obtains a multiplicity cutoff. The last
term in the integer inequality following (7) also costs at most
$P^{o(1)}R^2 M_0\sqrt X$: use
$\sum_{u\ne u'}d_r(u,u')\ll P^{o(1)}M_0\sqrt X$ by the total number
of entries in a row and the
[column degree bound](high-delay-rectangles.md#4-offsets-and-choice-of-orientation)
$O(P^{o(1)}\sqrt X)$. Thus throughout the range one may discard
$$
 D(v,v')\ge 1+\max\{1,\min(U^3P^{-1.24985},U^{3/2}P^{-0.6246625})\}
$$
at the cost in (1), by dividing (7) by the lower bound for $D-1$.
The second cutoff inside the minimum beats the column degree exponent
when $\log_P U<0.4996$ by a fixed margin.
