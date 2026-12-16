# Quantitative stability of the delay bound

This is the real optimization step in the
[unequal-minimum argument](unequal-sharp.md). In the transferred plane
case take $a=d_Y/\sqrt{jp}$, $b=d_X/\sqrt{jp}$, $z=k/p^{1/4}$ and
$H=(h_X-d_X/4)/p^{3/4}$. The estimate below only uses the displayed
inequalities, so the index $j$ can even be real.

**Proposition.** Set

$$
 M=4/\sqrt3,\qquad C=\sqrt{16M/13},\qquad
 F=\min\left\{\frac{za}{\sqrt j},\frac1z+\frac z{b\sqrt j}\right\}.
$$

Suppose $0<a\le b$, $4\le ab$, $a\le M$, $j\ge1$, $z>0$ and
$3z^2\le b\sqrt j$. Then $F^2\sqrt j\le C^2$. Equality $F=C$
holds precisely at $j=1$, $a=b=M$, $z=C/M$.

For any $0<H\le F$ put $\Delta=C^2-H^2$. If $\Delta\le 1/6$, then

$$
 j-1\le\Delta,\qquad M-a\le\frac{13}3\Delta,\qquad
 b-a\le\frac{26}3\Delta,\qquad |z-C/M|\le6\Delta.
$$

In particular, if $j$ is integral, the whole interval
$\sqrt{C^2-1/6}\le H\le C$ forces $j=1$. The bound controls the
rate of approach in all four parameters. The maximizer belongs to
the continuous model, since the actual minima are distinct.

**Proof.** Put $t=\sqrt j$ and $U=ab-1$. The two constraints on $H$
enter an identity

$$
 z(a^2b-H^2tU)=Ha(bt+z^2-Hzbt)+(za-Ht)(ab-Hz).
$$

Both terms on the right are nonnegative. Indeed $Hz\le az^2/t\le ab/3$.
Thus $H^2t\le a^2b/U$. If $a\le2$ then $a^2b/U=a(1+1/U)\le8/3$.
For $a>2$, use $3M^2=16$ to write

$$
 13(C^2U-a^2b)
 =(M-a)(13a^2-3Ma-16)+(b-a)a(16M-13a).
$$

The multipliers of $M-a$ and $b-a$ are both at least $13$, using
$2<a\le M$ and $221/96<M<3$. This proves the bound by taking $H=F$.
Direct substitution gives $F=C$ at the stated parameters, where the
two terms of the minimum coincide and $13z^2=3M$.
Necessity follows from the stability estimate at $\Delta=0$.

Now $H^2\ge C^2-1/6>8/3$, so $a>2$ and $t-1\le 3\Delta/8$
by $H^2t\le C^2$. In particular $j-1=(t-1)(t+1)\le\Delta$.
The second identity gives

$$
 M-a+(b-a)\le C^2U-a^2b\le\Delta U
 \le\Delta\left(13/3+3(b-a)\right).
$$

Absorbing the last term gives the two bounds on the minima.
They imply $b<5$, hence $z<2$ from $3z^2\le bt$.
Return to the first identity and use $ab-Hz\ge 2U/3$ to get
$za-Ht\le3z\Delta/2$. Since $H>1$, we have $Ht-H\le\Delta$ and
$C-H\le\Delta$. Therefore

$$
 -\Delta\le zM-C\le z(M-a)+(za-Ht)+(Ht-H)\le13\Delta.
$$

Divide by $M>13/6$ to finish.

[DelayOpt.lean](../../../lean/GrossCrossings/Directional/DelayOpt.lean)
verifies the sharp bound and equality case.
[DelayStability.lean](../../../lean/GrossCrossings/Directional/DelayStability.lean)
verifies the quantitative inequalities and the integral index conclusion.
The geometric reduction and the construction at primes are separate
paper arguments.
