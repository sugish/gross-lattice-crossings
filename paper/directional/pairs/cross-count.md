# Different rows with clustered offsets

Use the notation of [the rectangle estimate](high-delay-rectangles.md),
including $X=P^x$, $XY=H^2$, $U=TX$ and $V=TY$. The following
deletions are valid in its §4 with the same normalized error
$O(P^{1-0.0000125+o(1)})$. For each ordered pair $r\ne s$ choose
arbitrary sets of offsets, independently of all other pairs.

* With shared $u$, one may discard up to $P^{0.6241625-2x}$
  individual values of $z=v'-v$. Alternatively, one may discard
  up to $P^{0.499225-2x}$ intervals of length $Y$ in this variable.
* With shared $v$, one may discard up to $P^{0.1244125-x/2}$
  intervals of length $X$ in $h=u'-u$.

An interval allowance less than one is vacuous. The two choices of
shared variable are separate. In either orientation a more general
cost, given below, permits mixtures of singletons and clusters.

**Proof.** Put $d=|s-r|$. For shared $u$ the two windows give
$z=(Z_s/Z_r-1)v+O(Y)$. Fixing $z$ within an interval of length $Y$
restricts $v$ to an interval of length $O(YR/d)$, and hence $u$
to an interval of length $O(XR/d)$ by $u=Z_r/v+O(X)$.
For each such $u$, the sum of $|G_r(u,v)|$ over $v$ is
$O(P^{o(1)}\sqrt H)$ by (4) there. For fixed $u,v$ and $m$ allowed
offsets in this interval, the sum of $|G_s(u,v+z)|$ over these
offsets is $O(P^{o(1)}\min(m,\sqrt H))$ by the same estimate and
boundedness. Thus the absolute cost per interval is
$$
             \ll P^{o(1)}(XR/d)\sqrt H \min(m,\sqrt H).
$$
For shared $v$ the offset interval alone restricts $u$ to the same
length, and $|G_s(u+h,v)|$ summed over $h$ uses (5) instead.
The bound is the same with $\min(m,\sqrt X)$ in the last factor.

Sum either minimum over a cover by the respective intervals, with
$m$ the number of offsets assigned to that interval. If the resulting
cost is at most $P^{0.6241625-2x}$ for shared $u$ or $P^{0.1244125}$
for shared $v$, summation in $s$ uses $\sum_{s\ne r}1/d\ll\log P$.
Indeed $XR\sqrt H=P^{x+0.2499375}$, so for each $r$ the result
is at most $VP^{0.124225+o(1)}$ or $UP^{0.124225+o(1)}$, respectively.
The normalization in §4 now gives the stated error. In particular
at $U=P^{0.3754}$ the reversed estimate allows $P^{0.3736125}$
individual offsets, or $P^{0.248675}$ intervals of length
$P^{0.374475}$. The cost bound does not control the remaining
different-row correlations.
