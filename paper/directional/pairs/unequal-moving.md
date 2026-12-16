# The moving endpoint and the marked vector

Use the [high-end counting theorem](unequal-integral.md) and the
[endpoint coordinates](unequal-edge.md). Thus $h_F$ is the class
number of $\mathbb Q(\sqrt{-p})$, $M=4/\sqrt3$,
$C=\sqrt{64/(13\sqrt3)}$, $R=C/M$ and

$$
 K=\frac{3\sqrt3\,13^4}{143360\pi R^{7/2}},\qquad
 \delta_p=\begin{cases}
 1/2 & p\equiv1\bmod4,\\
 2 & p\equiv3\bmod8,\\
 1 & p\equiv7\bmod8 .
 \end{cases}
$$

**Range.** The proof below first gives $\delta<1/60$. The
[hybrid moment bound](cm-hybrid.md) and [second moment for the roots](unequal-sieve.md)
extend all three conclusions to $\delta<1/24$.

**Theorem.** Fix $0<\delta<1/60$. As $p$ tends to infinity through
the primes, let $p^{-\delta}\le\eta=\eta(p)=o(1)$. Then

$$
 N_p(C-\eta)
 =\#\{(X,Y):d_Y<d_X,\ h_X>(C-\eta)p^{3/4}\}
 \sim 4\delta_p K\,h_F\frac{p^{1/8}}{\log p}\eta^4 .           \tag{1}
$$

Choose a pair uniformly from this set. The following three statistics
are mutually independent in the limit.

* In $Y$, the marked norm $d_X$ is the second distinct primitive
  norm with probability tending to $16/23$ and the third with
  probability tending to $7/23$.
* The first excess in $X$ occurs through loss of primitivity in
  $Y$ with limiting probability $5/13$ and through a vector outside
  the transferred plane with limiting probability $8/13$.
* The normalized gap $(C-h_X/p^{3/4})/\eta$ has limiting distribution
  function $x^4$ on $0\le x\le1$.

Ties between the two mechanisms have limiting probability zero.
The assertion also holds in the iterated limit, first $p\to\infty$
and then $\eta\downarrow0$. For that version one can use the
fixed-threshold box count directly and omit all shrinking estimates.

## 1. Boxes on the shrinking scale

The geometric reduction in
[Sections 1–2 of the count](unequal-integral.md#1-counting-the-shorter-plane)
applies uniformly here. Indeed one may first work at a fixed threshold
strictly between $4/\sqrt6$ and $C$. Every eventual success is
encoded by a plane in $Y$ with a reduced basis $w,y$, a marking
$x=y+nw$ with $n=0,-1$, a prime $r$ and a root $0<W<r^2$. Write

$$
 \alpha=\|w\|^2/\sqrt p,\qquad \beta=\|x\|^2/\sqrt p,\qquad
 z=r^2/p^{1/4},\qquad \lambda=W/r^2.
$$

The [localization estimates (10)–(11)](unequal-sharp.md#4-loss-from-the-integer-lift)
put every success in a fixed bounded box in the **scaled** variables

$$
 a=(M-\alpha)/\eta,\quad b=(\beta-M)/\eta,\quad
 q=(z-R)/\eta,\quad l=(1-\lambda)/\eta.                      \tag{2}
$$

In fact $p^{-1/4}=o(\eta)$. Conversely any allowed marking, prime and
root in a fixed bounded box in (2) gives a distinct pair for large $p$.
The two heights there tend uniformly to $C$, and $3R^2<M$, so the
strict conditions (6) in the count hold at the auxiliary fixed
threshold. We may therefore count such parameters before imposing
the moving threshold.

In the reduced shape coordinates $u,v$ one has
$\alpha=2/v$, $\beta=4/\alpha+\alpha t^2$ where $t=u$ or $1-u$.
After joining the markings the shape density is
$3\,d\alpha\,dt/\pi$. In (2) the limiting shape sector is

$$
 \mathcal S=\{a\ge0,\ -a\le b\le2a\}.
$$

The two markings split it along $b=a/2$. Indeed $t=1/2$ corresponds
to $\beta=4/\alpha+\alpha/4$, of derivative $-1/2$ at $M$. The
other two faces follow from the endpoint derivatives in
[the local calculation](unequal-edge.md#1-local-coordinates).
Denote the two parts by $\mathcal S_0$ for $b<a/2$ and
$\mathcal S_{-1}$ for $b>a/2$.

For a fixed bounded rectangle $B$ in $a,b$, the number of planes
with marking $n$ in $B$ is

$$
 \delta_p h_F\eta^2
 \left(\frac3{\pi M}\operatorname{area}(B\cap\mathcal S_n)+o(1)\right).
                                                               \tag{3}
$$

Use the [shrinking CM packet estimate](cm-shrinking.md) for the
primitive negative-sign component and the fundamental packet
estimate in [Section 1 of the rate proof](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice)
for content four. Folding and forgetting orientation give the
factor $\delta_p h_F$ as in the fixed count. The change from $t$
to $\beta$ has derivative $2\alpha t=M+O(\eta)$. To justify sharp
cutoffs, first omit a strip of fixed width $\xi$ in scaled coordinates
along the finitely many limiting faces, including the edges of $B$.
The true faces differ by $O(\eta)$ in the scaled box. Smooth tests
from inside and outside the limiting regions can be chosen with
derivatives $O_{j,\xi}(\eta^{-j})$ and integral discrepancy
$O(\xi\eta^2)$. At the corner one works on a local disk and sums over
the finitely many sectors, using an invariant smooth majorant on the
boundary strips. The strips have the same area bound there. Taking
the prime limit first and then $\xi\downarrow0$ gives (3).

Let $J,I$ be fixed intervals for $q,l$ in a bounded set, with
$I\subset[0,\infty)$. The prime count for $q\in J$ is

$$
 \left(\frac{8|J|}{2\sqrt R}+o(1)\right)
 \frac{\eta p^{1/8}}{\log p}
$$

by the short-interval theorem applied in
[Section 3 of the rate proof](unequal-rate.md#3-the-two-remaining-small-intervals).
Indeed the endpoints for $r/p^{1/8}$ are obtained by applying
$q\mapsto\sqrt{R+\eta q}$. For each parity of the marked norm the
mean fraction of residue classes giving $l\in I$ at this prime is
$\eta|I|/2+O(1/r)$, with $1/r=o(\eta)$. The same large sieve argument
as there gives total nonconstant contribution
$O(p^{9/16+o(1)}\eta^2)$. It applies to each restricted rectangle by
(3) and the $p^{o(1)}$ bound on multiplicity at a marked norm. This
error is $o(h_F p^{1/8}\eta^4/\log p)$ because $2\delta<1/16$.
Summing the equal main terms of the two parity counts with their
respective multiplicities, and then joining both markings, proves
that after division by $4\delta_p h_F p^{1/8}\eta^4/\log p$ the
parameter counts on bounded boxes converge to

$$
 \frac3{2\pi M\sqrt R}\,da\,db\,dq\,dl
 \qquad ((a,b)\in\mathcal S,\ l\ge0).                       \tag{4}
$$

## 2. The simplex and three independent observations

On bounded boxes in (2), the two actual competing heights divided
by $p^{3/4}$ are

$$
 C+\eta(Mq-Ra)+O(\eta^2),\quad
 C+\eta(-Dq-Rb/M^2-2Rl/M)+O(\eta^2+p^{-1/4}),
 \qquad D=M-2/M .
$$

The first one is $r^2 d_Y/p^{3/4}$ and the second uses the least
norm outside the plane. The actual delay is the smaller one times
$p^{3/4}$. By (4), strips of vanishing scaled width about any of the
linear comparison faces have vanishing limiting mass, by first
bounding them with strips of small fixed width. We can thus use all
the linearized inequalities at once, including a comparison between
the two heights. The difference between strict and weak inequalities
does not affect the resulting measure.

Use the [simplex change of variables](unequal-edge.md#2-volume-and-the-two-mechanisms)
with unit threshold width in the scaled variables. Set

$$
 t'=a+b,\quad s=a-t'/3,\quad v=q-(Ra-1)/M,\quad
 A=\frac{7R}{10M},\quad B=\frac{8R}{15M},\quad
 L=\frac{3R}5,\quad E=\frac1D+\frac1M .
$$

The limiting region is
$s,t',l,v\ge0$, $As+Bt'+Ll+v\le E$. It is bounded. Its volume
times the density in (4) is $K$, proving (1). The resulting
conditional law on the simplex is uniform.

For the marking, $n=0$ gives the second distinct primitive norm
and $n=-1$ gives the third. Indeed the two candidates $y,y-w$
have strictly increasing norms in that order. The only primitive
direction on the line of $w$ is $w$ itself up to sign. With
coefficient of $y$ equal to one, all other translates have
$|u+n|\ge1$ and hence normalized norm at least $4/\alpha+\alpha$.
With absolute coefficient at least two the projected norm alone
is at least $16/\alpha$. Both bounds exceed $M$ by a fixed margin
near the corner. Outside the plane the norm in $Y$ is at least $p$.

Write $U=As$, $V=Bt'$, $T=E-U-V-Ll$. Conditional on $U+V,l,v$,
the variable $V$ is uniform from zero to $U+V$. Therefore the
probability of the second norm is

$$
 \Pr(b<a/2)=\Pr(t'<3s)=\Pr(V<16U/7)=16/23 .
$$

It is independent of the other observations, which depend only on
$U+V,l,v$. In fact the two excesses over the moving threshold, in
units of $\eta p^{3/4}$, converge to $Mv$ and $D(T-v)$. Given
$U,V,l$, the variable $v$ is uniform on $[0,T]$. The first excess
is smaller on the fraction $D/(M+D)=5/13$ of this interval. On
each of the two subintervals their minimum is uniform on $[0,T/E]$.
Thus the mechanism is independent of the limiting normalized gap
$1-\min(Mv,D(T-v))$. The probability that this gap is at most
$x\in(0,1)$ is $x^4$ by applying (1) at $x\eta$ and taking the ratio.
For this application one may increase $\delta$ slightly while
keeping it below $1/60$. The endpoints follow by continuity.

## The four cells

With rows for the second and third primitive norms, and columns for
loss of primitivity and escape from the plane, the limiting fractions
with normalized gap at most $x$ are

$$
 \frac{x^4}{299}
 \begin{pmatrix}80&128\\35&56\end{pmatrix}
 \qquad(0\le x\le1).
$$

[EdgeVolume](../../../lean/GrossCrossings/Directional/EdgeVolume.lean)
and [EdgeMarks](../../../lean/GrossCrossings/Directional/EdgeMarks.lean)
evaluate the linearized iterated integrals and the four fractions in
Lean. The correspondence with the lattice labels, boundary estimates
and limit over primes are on paper.
