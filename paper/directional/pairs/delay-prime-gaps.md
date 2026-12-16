# Long runs of primes away from the unequal-minimum endpoint

Use $U(p)$, $C$, $M$ and $\Delta(p)=Cp^{3/4}-U(p)$ from the
[upper bound](unequal-sharp.md). Put $\lambda=\sqrt{C/M}$ and write
$\mathcal P$ for the set of primes. Set

$$
 G(P)=\frac{\log P\ \log_2 P\ \log_4 P}{\log_3 P},
$$

where $\log_i$ means $i$ iterated logarithms. All statements are
unconditional.

**Theorem.** For every sufficiently large prime $p$,

$$
 \Delta(p)\ \ge\ \frac{\lambda}{12C}p^{5/8}
 \operatorname{dist}(\lambda p^{1/8},\mathcal P)-O(\sqrt p).
 \tag{1}
$$

For arbitrarily large $P$, **every** prime $p$ in an interval

$$
 P<p\le P+cP^{7/8}G(P)
$$

satisfies $\Delta(p)\gg P^{5/8}G(P)$, with absolute constants including
$c>0$. This gives runs of $\gg P^{7/8}G(P)/\log P$ consecutive primes
with the stated deficit. In particular

$$
 \limsup_{p\to\infty,\ p\in\mathcal P}
   \frac{\Delta(p)}{p^{5/8}\log p}=+\infty .
$$

**Proof.** Choose a fixed threshold strictly between $4/\sqrt6$
and $C$ and sufficiently close to $C$ that its square exceeds
$C^2-1/6$. If $U(p)$ divided by $p^{3/4}$ is below this threshold,
(1) follows immediately since the prime number theorem gives
$\operatorname{dist}(x,\mathcal P)=o(x)$.

Above the threshold take a maximizing pair and set $d=d_X$.
By [Sections 1–3 of the upper bound](unequal-sharp.md), the transferred
plane has prime index $r$ in its saturation and $d=O(\sqrt p)$.
With $u=p^{1/8}$, $z=r^2/u^2$ and $H=(U(p)-d/4)/u^6$, the hypotheses
of the [stability estimate](delay-stability.md) hold for large $p$.
Consequently

$$
 \lambda |r-\lambda u|
 \ \le\ u |z-\lambda^2|
 \ \le\ 6u(C^2-H^2)
 \ \le\ 12Cu(C-H).
$$

Multiplication by $u^5$ gives (1), since
$u^6(C-H)=\Delta(p)+d/4$.

By [Ford, Green, Konyagin, Maynard and Tao, Theorem 1](https://arxiv.org/pdf/1412.5029#page=2)
there are consecutive primes $q<q'$ with $q\to\infty$ and
$q'-q\gg G(q)$. Indeed the largest gap below $X$ is $\gg G(X)$
and its left endpoint tends to infinity. Set
$x=(q+q')/2$ and $P=(x/\lambda)^8$. Since $q'\sim q$ we have
$G(P)\asymp G(q)$. For $P<p\le P+cP^{7/8}G(P)$ the mean value
theorem gives $0<\lambda p^{1/8}-x\le\lambda c G(P)/8$.
Choosing $c$ small keeps the entire image in the middle half of
the gap. Now (1) proves the claim for each prime there.

Finally [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2)
gives an asymptotic count of $cP^{7/8}G(P)/\log P$ primes in
the interval, since its length lies between $P^{17/30+1/10}$
and $P^{0.99}$ for large $P$.

[DelayPrimeGap.lean](../../../lean/GrossCrossings/Directional/DelayPrimeGap.lean)
checks the transfer from a prime-free interval on the $r$ scale to
the explicit inequality with error $d/4$, assuming the real constraints
and the prime index. The prime index argument and both prime distribution
theorems are used on paper.
