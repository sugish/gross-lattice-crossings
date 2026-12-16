# Isolation at the square-root scale

Use [the upper endpoint notation](unequal-sharp.md). In particular,
$U(p)$ is the maximum first excess over ordered pairs with unequal
minima,
$M=4/\sqrt3$, $C=\sqrt{16M/13}$, $z_*=C/M$ and
$D_0=4/(13\sqrt3)=M/13$.

**Theorem.** There is an absolute $\epsilon>0$ such that, at every
sufficiently large prime $p$, at most one ordered pair of distinct
types with unequal minima satisfies

$$
 h_X\ \ge\ Cp^{3/4}-(D_0+\epsilon)\sqrt p .
 \tag{1}
$$

In particular, whenever the prime parameters in
[the polynomial construction](unequal-second.md) are sufficiently
large, its pair is the **unique maximizer** and $U(p)=r^2 e$ exactly.
That implication is unconditional. Simultaneous primality infinitely
often is a separate conjectural input. We give no explicit numerical
threshold for (1).

## 1. Equality at the next order

Take any sequence of primes tending to infinity and ordered pairs with
unequal minima satisfying

$$
 H=\frac{h_X}{p^{3/4}}=C-D_0 t+o(t),\qquad t=p^{-1/4}.
$$

Here $H$ includes the entire first excess. By
[Sections 1–4 of the upper bound](unequal-sharp.md), we have
$d=d_X>e=d_Y$, $a=e/\sqrt p\to M$, $b=d/\sqrt p\to M$,
$k=r^2$ with $r$ prime and $z=k/p^{1/4}\to z_*$. The transferred
plane in $Y$ has a saturation with basis $x,w$ of norms $d,e$.
The same plane before saturation has basis $x,rw$. The second
component $W$ of the completion label in $X$ satisfies
$|W|\le k-1$ in the centered interval. It is unchanged by subtracting
multiples of $x$ from the second basis vector.

Set $f(v)=1/v+v/b$, $l=k-|W|$ and
$D_l=(2l-l^2/k)/b-b/4$. Equations (5) and (6) there give

$$
 H\le az,\qquad H\le f(z)-tD_l,\qquad
 D_l\ge D_1\longrightarrow 1/(2\sqrt3).
$$

The loss in the optimization admits the following exact decomposition.
Put $J=1-1/(ab)$, so $J\to13/16$. Then

$$
 C^2-H^2=
 \left(C^2-\frac{a^2}{a-1/b}\right)
 +\frac HJ\left[
    f(H/a)-f(z)+ f(z)-tD_l-H
    +t(D_l-D_1)+tD_1
 \right].
$$

The first parenthesis is nonnegative by (7) of the upper bound.
The first three differences inside the brackets are nonnegative
because $f$ decreases up to $z$ and $H/a\le z$.
The last term including its prefactor is $2CD_0t+o(t)$, already
equal to the entire left side to this precision. Hence each remaining
loss is $o(t)$.

As in (10) of the upper bound, the derivatives in the two shape
variables give $M-a=o(t)$ and $b-a=o(t)$. The nonzero slope of $f$
near $z_*$ gives $z-H/a=o(t)$. Moreover $D_l-D_1=o(1)$ forces
$l=1$ eventually since for $2\le l\le k$ we would have
$D_l-D_1\ge(2-3/k)/b$. In particular

$$
 k=z_*p^{1/4}-1/13+o(1),\quad |W|=k-1,\quad
 d=M\sqrt p+o(p^{1/4}),\quad d-e=o(p^{1/4}).
 \tag{2}
$$

## 2. Recovering the ordered pair

The first formula of (2) determines the integer $k$ by rounding. Since
$M/z_*^2=13/3$, the next two give

$$
 d=\tfrac{13}3 k^2+\tfrac23 k+o(k),\qquad
 d\equiv-(k-1)^2\bmod 4k.
$$

For large $p$, $r$ is a prime greater than three, so $k\equiv1\bmod3$.
The only possible integer in this class within $o(k)$ of the displayed
center is

$$
 d=4k\,\frac{4k-1}{3}-(k-1)^2.
$$

In particular $4\mid d$. Choose signs so $u=\langle x,w\rangle\ge0$.
Since $w$ is shortest in $Y$, $\|x-w\|^2\ge e$ gives $u\le d/2$.
Also $u^2=de-4p$ and (2) give
$u=d/2+o(k)$, using $M^2-4=M^2/4$.
The nonnegative integer $m=d/2-u$ thus satisfies

$$
 0\le m^2<d,\qquad m^2\equiv-4p\bmod d
$$

eventually. It is uniquely recovered by taking the square root of the
least nonnegative residue. This determines $u$ and $e=(4p+u^2)/d$.
The two Gram matrices on the bases $x,w$ and $x,rw$ are now fixed.
Each has at most one saturated completion up to isometry by
[the label count](fixed-planes.md#1-completion-labels), with parameters
one and $r^2$ respectively. The two Gross lattice types therefore
determine a single ordered pair.

If (1) failed for every $\epsilon>0$, choose increasing primes with two
different pairs satisfying (1) for $\epsilon=1/n$. By the universal
lower bound on $(Cp^{3/4}-U(p))/\sqrt p$, both sequences must satisfy
the expansion of Section 1. The recovery procedure assigns them the
same pair for all sufficiently large $n$, a contradiction. Finally
the polynomial construction satisfies precisely that expansion, so it
lies in (1) for all sufficiently large prime inputs. Any larger or tied
first excess would also lie in (1), proving the assertion about $U(p)$.
