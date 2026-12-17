# Removing pairs of rows with a common divisor

Use the [quadratic rows](strip-balanced-model.md) and the two Cauchy
orientations of [the rectangle count](high-delay-rectangles.md#3-exact-scope-in-the-bilinear-problem).
Write $U=P^a$, $V=P/U$, $P^{.3754}\le U\le\sqrt{2P}$,
$R=P^{1/8}$, $X=U/P^{.250125}$, $H=P^{.249875}$,
$\mathcal M=P^{.624625+o(1)}$. Set $d_{rs}=(q(r),q(s))$.
All estimates below are for the full row sums $G_r=A_r-B_r$
before the factor $P/\mathcal M$. We allow coefficients bounded
by $P^{o(1)}$. Costs are for the square of the normalized bilinear
sum divided by $P^2$, so a saving of $\delta$ here gives a saving
of $\delta/2$ in the original sum.

**Conclusions.** Fix the roughness parameter $\kappa>0$ of the
row family.

* In either orientation, one may first partition the rows into
  $O_\kappa(1)$ classes and apply Cauchy separately in each class.
  Every pair of distinct rows that then occurs has $d_{rs}<R$.
  This reduction keeps every row.
* Given $1\le G\le R$, use Cauchy on the shorter side, with $u$
  shared. If $U\le P^{.3746875-\delta}G$ for fixed $\delta>0$,
  **all** same-row terms and all different-row terms with
  $d_{rs}\ge G$ have total absolute cost
  $O(P^{-\delta+o(1)})$. This holds directly, without partitioning
  the rows. A partition into $O_\kappa(R/G)$ classes also works at
  this cost for the same-row terms, but multiplies the remaining
  within-class energies by the number of classes.
* For the original squared sums with no partition, all different-row
  terms with $d_{rs}\ge P^{.438}$ in the shared-$u$ orientation, or
  $d_{rs}\ge P^{.469}$ in the shared-$v$ orientation, have total
  absolute cost $O(P^{-.00038+o(1)})$ throughout the range of $U$.

These reductions do not supply cancellation between the remaining rows.
In particular the first assertion does not bound the absolute mass of
all the pairs omitted by colouring.

## 1. A finite partition

Join distinct $r,s$ if $d_{rs}\ge G$. There are $O_\kappa(1)$ divisors
of $q(r)$, since all its prime factors exceed $R^\kappa$ and
$q(r)\asymp R^4$. For any such divisor $d\ge G$, the condition
$d\mid q(s)$ forces $13s^4+2s^2-3\equiv0\bmod d$.
Outside the fixed primes dividing $2\cdot3\cdot5\cdot13$ the polynomial
has only simple roots, by its derivative $4s(13s^2+1)$.
Thus there are at most $4^{\omega(d)}=O_\kappa(1)$ roots modulo $d$
by lifting and CRT, even if $d$ has repeated prime factors. Each
root occurs $O(1+R/d)$ times in the range of $s$.

For $1\le G\le R$, the maximum degree is therefore $O_\kappa(R/G)$.
Greedy colouring uses at most one more colour than this degree.
For $K$ colours, write $z_r(u)=\sum_v\beta_v G_r(u,v)$. Then
$$
 \sum_u\left|\sum_r z_r(u)\right|^2
 \le K\sum_{i=1}^K\sum_u\left|\sum_{r:\,c(r)=i} z_r(u)\right|^2 .
$$
The analogous bound holds with $u,v$ interchanged. Take $G=R$
for the first assertion. The finite colouring, the square inequality,
and the short-side exponent in §2 are verified in
[CrossColour.lean](../../../lean/GrossCrossings/Directional/CrossColour.lean). The polynomial root count and the analytic
estimates are inputs to this formalization.

## 2. Direct removal in the squared sums

Per row the total absolute mass is $\ll P^{.499625+o(1)}$. The two
pointwise bounds [(4) and (5) of the rectangle note](high-delay-rectangles.md#4-offsets-and-choice-of-orientation)
are $\sum_v|G_r(u,v)|\ll P^{o(1)}\sqrt H$ and
$\sum_u|G_r(u,v)|\ll P^{o(1)}\sqrt X$.
Consequently any list of at most $P^{b+o(1)}$ ordered row pairs,
including possible equal rows, costs at most
$$
\begin{array}{ll}
 (U/\mathcal M^2)P^{b+.499625+o(1)}\sqrt H
     =P^{a-.6246875+b+o(1)} & (u\ \text{shared}),\\
 (V/\mathcal M^2)P^{b+.499625+o(1)}\sqrt X
     =P^{.1253125-a/2+b+o(1)} & (v\ \text{shared}).
\end{array}                                                     \tag{1}
$$
Indeed one may take absolute values before summing, using total mass
for one row and the corresponding pointwise bound for the other.

Write $G=P^g\le R$. The degree bound gives
$O_\kappa(R^2/G)$ pairs even including the diagonal.
Substituting $b=1/4-g$ in the first line gives $a-.3746875-g$.
For the coloured variant, only $O(R)$ diagonal terms occur before
the loss $O_\kappa(R/G)$, giving the same exponent. The direct
version leaves the signed sum on all remaining pairs with coefficient one.

## 3. A bound for very large common divisors

For every $D\ge1$ the number of ordered pairs of **distinct** rows with
$d_{rs}\ge D$ is
$$
                         \ll P^{1+o(1)}D^{-2}.                  \tag{2}
$$
To prove this take $r>s$ and write $q(r)=Ad_{rs}$, $q(s)=Bd_{rs}$.
There are $O(P/D^2)$ possible coprime pairs $A>B\ge1$. Since
$(13r^2+1)^2=156q(r)+40$, put
$$
 w=(13r^2+1,13s^2+1),\quad x=(13r^2+1)/w,\quad y=(13s^2+1)/w .
$$
Then $x>y>0$, $(x,y)=1$ and
$$
                    Bx^2-Ay^2=n=40(B-A)/w^2\ne0 .
$$
For fixed $A,B$, there are $P^{o(1)}$ choices of $w$ since
$w^2\mid40(B-A)$. Roughness gives $(AB,40)=1$ for large $P$,
hence $(AB,n)=1$. Now $y$ is a unit modulo $|n|$ by primitivity.
The ratio $x/y\bmod |n|$ satisfies $B(x/y)^2\equiv A\bmod |n|$,
giving $P^{o(1)}$ possibilities, with one class if $|n|=1$.

Two solutions in the same class with $y,y'$ in the same dyadic interval
satisfy
$$
     \frac{|xy'-x'y|}{|n|}
        =\frac{|y'^2-y^2|}{B(xy'+x'y)}
        \le \frac{3}{4B}<1 .
$$
The left side is an integer. Thus the primitive positive pairs coincide.
There are $O(\log P)$ intervals and each pair recovers $r,s$ at most
once. This proves (2).

For $D=P^{.438}$ one has $b=.124$, so the first line of (1) gives
at most $P^{-.0006875+o(1)}$. For $D=P^{.469}$ one has $b=.062$,
so the second gives at most $P^{-.0003875+o(1)}$.
