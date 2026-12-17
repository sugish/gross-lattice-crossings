# A log-scale second moment for prime cofactors

Use [the positive pair test](cross-rough-sieve.md), including its
normalization and cofactor range. Let $\delta=P^{-\sigma}$ with
$0.028\le\sigma\le0.060$. Divide the real line into intervals of
length $\delta$ and let $x_i$ be the total weight $t_e$ for
$\log v$ in interval $i$. Then
$$
                 \sum_i x_i^2\ll \delta P^{0.000625+o(1)}.        \tag{1}
$$
In particular, even without the coprimality conditions **between**
entries, the cost including $N$ of all pairs satisfying
$$
               |\log(v'/v)-b|\ll P^{-0.0297}
$$
is $O(P^{-0.000075+o(1)})$ for any fixed centre $b$, uniformly
even if $b$ varies with $P$. Indeed each interval has only $O(1)$
possible partners in either direction, so apply Cauchy. If the
centre is allowed to depend arbitrarily on the first entry,
$P^{-0.0587}$ instead gives $O(P^{-0.0000375+o(1)})$ by the
maximum bound from (1) and $\sum_e t_e\le\log(2P)$.
This does not give the required constant at the full bin width.

## 1. Reduction to a single row

Let $q=q(r)\asymp Q=P^{1/2}$, $H=P^{0.249875}$,
$T=Q/H=P^{0.250125}$, $J_0=P^{0.24975}$ and
$M_r\asymp HJ_0$. Use the support, unit restriction and unique
input $j$ of [the original matrices](high-delay-rectangles.md).
There are $O(J_0)$ possible $4H<j<5H$ with $C_r(j)=1$.
By the triangle inequality in $\ell^2_i$ it suffices to prove
(1) in each row with denominator $M_r$ and with the logarithms
omitted. We can also work dyadically in either factor, paying
only $P^{o(1)}$.

Write $m=\min(p,v)$ and separate the two ways to choose it.
For dyadic $m\asymp M\ll P^{0.375}$ the window $pv=3q^2+O(qH)$
restricts $m$ to length $O(M\delta)$ in each interval. By
[the individual bound](high-count.md) at the unit divisor $m$,
the normalized mass per interval is
$$
 \ll P^{o(1)}(1+M\delta)(1/M+P^{-0.3746875})
 \ll \delta P^{0.0003125+o(1)}
$$
since $M\gg P^{0.075}$. The total mass is $P^{o(1)}$ by counting
factorizations, giving (1) on these blocks. In the remaining range
write $v\asymp V$ with $P^{0.375}\ll V\ll P^{0.625}$.

## 2. Completing the two factors

Drop primality and roughness, retaining the allowed set $\mathcal J$
of unit inputs $j$. Write $u$ in place of $p$.
Choose a fixed smooth majorant $W\ge0$ of the window in
$(uv-3q^2)/(qH)$ and smooth majorants $F_i(w)$ of the indicated
log intervals for $w=v/V\asymp1$. All supports are compact,
the $F_i$ have length $O(\delta)$, bounded overlap even under a
fixed enlargement, and derivatives $O_a(\delta^{-a})$ of order $a$.
The unnormalized mass is bounded up to a constant by
$$
  S_i=\sum_{j\in\mathcal J}\sum_{uv\equiv-4j^2\bmod q}
              W((uv-3q^2)/(qH))F_i(v/V).
$$
Set $e(t)=\exp(2\pi i t)$, $\widehat W(t)=\int W(x)e(-tx)\,dx$
and $\mathrm{Kl}_q(a,b)=q^{-1/2}\sum_{y\bmod q}^{*}
e((a\bar y+by)/q)$. Summing $u$ first by Poisson in the class
$-4j^2\bar v\bmod q$ and then $v$ in each unit class gives
$$
 S_i=\frac H{\sqrt q}\sum_{h,k\in\mathbb Z}
   I_i(h,k)\sum_{j\in\mathcal J}\mathrm{Kl}_q(-4h j^2,k),
\qquad
 I_i=\int F_i(w)\widehat W(hH/(Vw))
        e(-3hq/(Vw)-kVw/q)\frac{dw}{w}.                          \tag{2}
$$
The terms $h=0$ before the second Poisson cost $O(HJ_0\delta)$
per interval by direct summation. For $k=0,h\ne0$ use the
Ramanujan bound $(h,q)/\sqrt q$ and rapid decay in $hH/V$.
Since $\sum_{h\le B}(h,q)\le B\tau(q)$ this costs
$O(P^{o(1)}HJ_0\delta V/(Hq))$ per interval. Both contributions
are admissible since there are $O(1/\delta)$ intervals in this block.

## 3. Product frequencies and their second moment

For nonzero $h,k$ put $g=(h,k,q)$, $q'=q/g$, $n=(h/g)(k/g)$.
Then
$$
 \sum_{j\in\mathcal J}\mathrm{Kl}_q(-4hj^2,k)
 =\frac{\varphi(q)}{\sqrt g\,\varphi(q')}\,B_{q'}(n),\qquad
 B_{q'}(n)=\sum_{j\in\mathcal J}\mathrm{Kl}_{q'}(-4nj^2,1).
$$
Projection of units gives the prefactor, at most $\sqrt g$.
At each prime power dividing $q'$ at least one reduced coefficient
is a unit. A local change of the unit variable, interchanging it
with its inverse when necessary, makes the linear coefficient one
and the inverse coefficient the product. These changes combine by
CRT without any extra unit multiplier. The modulus one convention
is $\mathrm{Kl}_1=1$. For any $B\ge1$,
$$
 \sum_{|n|\le B}|B_{q'}(n)|^2
   \ll P^{o(1)}(q'+B)J_0(1+H/q').                               \tag{3}
$$
Indeed in one full period write the Kloosterman sum after changing
$y$ to $j^2 y$. Parseval in $n$ gives a sum over unit $y$ of
$|\sum_j e(j^2 y/q')|^2$, as $-4\bar y$ runs through the units.
Extend to all $y$ and count $j^2\equiv j'^2\bmod q'$ using at most
$2^{\omega(q')}$ roots for odd unit squares. This proves (3).

## 4. The integral and the bin count

Take dyadic $S$ with $S\le\max(|h|q/V, |k|V/q)<2S$.
The maximum is at least one. For arbitrarily small fixed
$\epsilon>0$ the range $S>TP^\epsilon$ has negligible total
contribution. If $|h|q/V\gg S$ use rapid decay of $\widehat W$
at scale $S/T$; otherwise integrate by parts in the dominating
linear phase with the full phase derivative $\gg S$.
All fixed-order derivatives of $\widehat W(hH/(Vw))$ in $w$ are
uniformly bounded, and each integration by parts saves
$O((\delta S)^{-1})$ in the latter case. The number of pairs per
dyadic $S$ is $O(S^2)$.

If $S\ge\delta^{-3}$ we may retain only pairs with $h,k$ of
the same sign and
$$
            w_*=\sqrt{3h/k}\,q/V
$$
within $O(\delta)$ of the interval supporting $F_i$. Indeed the
derivative elsewhere is $\gg S\delta$, higher phase derivatives
are $O_j(S)$ and integration by parts saves
$O((S\delta^2)^{-1})$ at each step. On retained pairs the second
derivative has magnitude $\asymp S$, so $|I_i|\ll S^{-1/2}$
by the second derivative test and bounded total variation.
Each pair occurs in $O(1)$ intervals. For one interval and fixed
$g$, their number is
$$
              \ll \delta S^2/g^2+ S/g.                           \tag{4}
$$
In fact $|h/g|\ll SV/(gq)$ and $|k/g|\ll Sq/(gV)$, and
$k/h$ is restricted to relative width $O(\delta)$. Fix the
coordinate with smaller range first to obtain (4).

## 5. Summation

Write $S_i(g,S)$ for the retained block of (2). For
$S\ge\delta^{-3}$ apply Cauchy in $(h,k)$ using (4) and sum
over $i$. Each $0<|n|\ll S^2/g^2$ has $P^{o(1)}$ representations.
By (3) this gives
$$
\begin{aligned}
 \sum_i |S_i(g,S)|^2
 &\ll P^{o(1)}\frac{H^2g}{qS}
   \left(\frac{\delta S^2}{g^2}+\frac Sg\right)
   \left(\frac qg+\frac{S^2}{g^2}\right)J_0(1+Hg/q)\\
 &\ll P^{o(1)}H^2J_0(\delta S+1)(1+S^2/q).
\end{aligned}
$$
For $S<\delta^{-3}$ take $|I_i|\ll\delta$, $O(S^2/g^2)$
pairs and all $O(1/\delta)$ intervals instead. The analogous
bound is $P^{o(1)}H^2J_0\delta S^2(1+S^2/q)$, admissible for
$\sigma\le0.04$ since then $S^2\le P^{0.24}<T$.
For $0.04<\sigma\le0.060$, use the same proof with the split
at $\delta^{-2}P^{0.001}$ throughout, which still saves a power
at every integration by parts and has $S^2\le P^{0.242}<T$
below the split.

There are $P^{o(1)}$ blocks. Letting $\epsilon$ tend to zero and
dividing by $M_r^2$ gives (1), since
$$
              \frac{T}{J_0}(1+T^2/Q)\ll P^{0.000625}.
$$

[CrossDual.lean](../../../lean/GrossCrossings/Directional/CrossDual.lean)
proves the product identity at the reduced modulus even when
neither coefficient is individually a unit, the full-period
Parseval identity and the bound from a given product multiplicity.
The reduction to $q'$, the arithmetic bounds on multiplicities and
roots, Poisson summation and the integral estimates are paper arguments.
[Combining the rows](cross-upper-poisson.md) improves the exponent
in (1) to $.000125$ for the stated rough quartic family.
