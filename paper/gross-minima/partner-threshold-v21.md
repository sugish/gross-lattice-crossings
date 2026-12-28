# A sharp width for counting actual partners at the critical scale

Fix $\beta=6/7$. Retain every primitive block in the local box and
the nonnegative nonzero smooth test defining $A_D$ in the
[individual grid estimate](short-partners-v21.md). Use
$X\asymp R^{1+\eta}$, $0\le\eta\le6/7$, $\delta=X/R^2$ and the
same weights $W_{D,j}=D|A_D(j/D)|^2$ at unit numerators (zero
elsewhere). These weights already combine every dual norm at $D$.
Here $B\asymp R^{8/7}$, $T\asymp R^{6/7}$, $H\asymp R^{1/7}$.

For fixed $0<a<b$ count the partners of a reduced source fraction by
$$
 K_{D,j}=\sum_{(E,D)=1}m_E
 \#\{n\in\mathbb Z:(n,E)=1,\quad a X<Ej-Dn\le b X\}.
$$
The sum is over occurring determinants. In particular the partner is
counted with its **integer block multiplicity**, irrespective of the
value or sign of its Fourier coefficient. Take $0\le j<D$. The
integer representatives $n$ are unique when they occur for a given
$E$, since $X=o(D)$. Set
$$
 L_D=(b-a)\frac{X}{D}\sum_{(E,D)=1}m_E\frac{\varphi(E)}{E},
 \qquad
 \mathcal E=\frac{\sum_{D,j}W_{D,j}|K_{D,j}-L_D|}
                   {\sum_{D,j}W_{D,j}L_D}.
$$
This is the continuous mean for the exact gap interval, with $D$
in place of $R^2$. The denominator is positive for large $R$ by
[the mass estimate](short-partners-v21.md#4-restoring-the-source-energy).

**Corollary.** For every fixed $\eta>1/7$ in this range,
$\mathcal E\to0$. For $\eta<1/7$, $\mathcal E\ge1$ eventually.
At $\eta=1/7$ the latter conclusion holds for all sufficiently
small fixed lengths $b-a$ (with the upper scale constant in $X$
fixed). The [critical-width theorem](critical-width-v21.md) proves
$\liminf\mathcal E>0$ at equality for **each** fixed $0<a<b$,
however large $b-a$ is. Thus, for every such interval, convergence
to zero holds exactly when $\eta>1/7$. The lower bound at equality
can depend on the interval. No distribution at equality is asserted.

**Proof.** Above the threshold,
$\delta T\asymp R^{\eta-1/7}$ and $B/X\ll1$. Fix a small
$\epsilon>0$. Choose nonnegative smooth minorant and majorant
tests on $(0,\infty)$ of integrals within $\epsilon$ of $b-a$
which bracket the indicators of
$(aR^2/D,bR^2/D]$ for every occurring $D$ once $R$ is large.
Indeed $D/R^2=1+O(h)$ uniformly. One may first shrink and enlarge
the fixed interval by $\epsilon/8$ at each end, then convolve with
a nonnegative smooth kernel of mass one supported within
$[-\epsilon/16,\epsilon/16]$. Take $\epsilon$ small compared with
$a$ and $b-a$.

Apply the individual grid estimate to the two **fixed** tests.
Each weighted sum of absolute deviations from its own circle mean
is $o(\sum W_{D,j}L_D)$, by the power saving and the lower bound
there. The two means differ from $L_D$ by at most
$O((\epsilon+h)L_D/(b-a))$ uniformly. Sandwiching $K_{D,j}$,
taking the upper limit in $R$, then sending $\epsilon$ to zero
proves the assertion. The power saving for a fixed smooth test
has only been used here to obtain convergence for a sharp interval.

At and below the threshold,
$0\le L_D\ll (b-a)\delta T\asymp(b-a)R^{\eta-1/7}$.
In the stated cases $L_D\le1/2$ uniformly. For every nonnegative
integer $n$ and $0\le m\le1/2$,
$|n-m|\ge m+(1-2m)n\ge m$.
Take $n=K_{D,j}$, $m=L_D$ and sum with the nonnegative weights.
[PartnerThreshold](../../lean/GrossCrossings/Directional/PartnerThreshold.lean)
checks this weighted discrete step in Lean. The
[passage to sharp intervals](window-v22.md) is now formalized
given the estimates for smooth tests.

## Probability of finding at least one partner

Place probability $W_{D,j}/\sum W$ on each reduced source label.
This is a finite distribution on frequencies, with the box and the
two tests held fixed. For every fixed $0<a<b$ we have
$$
 \Pr(K_{D,j}>0)\ \longrightarrow\
 \begin{cases}
 0,&\eta<1/7,\\
 1,&\eta>1/7.
 \end{cases}
$$
Below the transition, for each $D$ and each coprime $E$, an integer
gap determines $j\bmod D$ uniquely. Thus at most $O(XT)$ grid
points at $D$ have a partner, counting even the partner block
multiplicities in this upper bound. By the fourth moment in
[Section 4 of the grid proof](short-partners-v21.md#4-restoring-the-source-energy)
we have $\sum_j W_{D,j}^2\lesssim D h^2 m_D^4$. Cauchy on each
grid and $\sum_D m_D^2\lesssim T$ bound the weight of positive
counts by $\lesssim R h T\sqrt{XT}$. Dividing by
$\sum W\gg R^2Th/(\log R)^2$ gives $\lesssim\sqrt{\delta T}$,
which tends to zero.

Above the transition fix a nonzero smooth nonnegative test
supported strictly inside $(a,b)$. For large $R$, a missing partner
forces its smoothed count $N_D(j/D)$ to vanish. Since the circle
mean is uniformly $\gg\delta T/(\log R)^2$, the weight of missing
partners times this lower bound is at most the weighted absolute
deviation in (2) of the grid proof. Dividing by the total weight
and using that estimate gives a probability of absence
$\lesssim R^{-(\eta-1/7)/2}$.
[PartnerPresence](../../lean/GrossCrossings/Directional/PartnerPresence.lean)
checks the finite inequalities converting counts and errors to
weights of events. The [limiting implications](partner-scale-v22.md)
are now formalized with specified analytic inputs.

## Why this does not decide the prime exponent

At $\beta=6/7$ the transition $X\asymp R^{8/7}$ is $Y=X/R\asymp H$
in the [positive-part bound](absolute-v21.md). The scales coincide.
In the wider windows there are enough partners for their **number**
to concentrate, but the cumulative positive-part sum up to that
scale is already too large. The latter is a lower bound on a whole
arc, with no assertion for each individual subinterval $(aX,bX]$.
The [signed correlation](diagonal-v20.md#6-what-remains)
weights the same geometry with a moving complex coefficient at the
partner, its relative phase and the triangle. Its required upper
bound remains open.
