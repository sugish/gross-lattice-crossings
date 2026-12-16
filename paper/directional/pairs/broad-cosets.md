# Prime counts in a single interval of length close to the full scale

Let $Q=P^{a+o(1)}$ with any fixed $a>0$, where $Q$ is eight times
an odd squarefree number and $P^+(Q)\ll\log Q$. Let $E$ be a coset
of index $h$ in the units modulo $Q$, with quotient of exponent
dividing two. For any $(X,X+H]\subset[P,2P]$ with $H=P^{1-o(1)}$,

$$
 \#\{X<p\le X+H:\ p\text{ prime},\ p\bmod Q\in E\}
 =(1+o(1))\frac{H}{h\log P}(1-s_E P^{-\delta_1})
 =P^{1-o(1)}.                                                     \tag{1}
$$

Use the exception convention of [the near-one estimate](near-one.md#relative-saving).
If $1-\delta_1$ exists, $s_E$ is its character's coefficient in
$h\mathbf1_E$, and otherwise omit the exceptional term. This expansion
has $h=P^{o(1)}$ real characters with coefficients $\pm1$, by
orthogonality and the Chinese remainder theorem. The estimate holds
uniformly along such sequences, with ineffective thresholds.

**Proof.** First apply [the near-one estimate (4)](near-one.md#relative-saving)
at the fixed height exponent $1/8$ and density parameter $d=3/4$.
Choose $0<s_0<1/8$ within its resulting width, then put $T=P^{s_0/4}$.
Write $\omega=\min(1,\delta_1\log Q)$ or $\omega=1$ without an
exception. We have $1-s_E P^{-\delta_1}\gg_a\omega=P^{-o(1)}$
by [Siegel's bound (1.2)](https://arxiv.org/pdf/2108.10878#page=2)
at the primitive conductor. Outside that reference's narrower
exceptional region, $\delta_1\gg1/\log Q$ already.

Put $b=H/X$ and $g(y)=f((y-1)/b)$ with $f$ fixed, real and smooth,
compactly supported in $(-1/2,3/2)$. Its Mellin transform satisfies
$|\widehat g(\sigma+it)|\ll_f b(1+b|t|)^{-2}$ for $0\le\sigma\le1$
by integration by parts. Use [Helfgott, Lemma 4.1](https://arxiv.org/pdf/1305.2897#page=31)
with additive frequency zero for each primitive inducer including
conductor one. Since $g(0)=0$, $\|g'\|_1\ll_f1$ and
$\|g'\|_2\ll_f b^{-1/2}$, the error per character is
$O_f(1+(\log P)/\sqrt H)$ before deleting prime powers and omitted
Euler factors. Those cost $O_f(\sqrt P\log^2 P)$ per character.

The nonexceptional terms $X^\rho\widehat g(\rho)$ up to height $T$
with $\Re\rho\ge1-s_0$ cost $o(H\omega)$ in total by the cited
estimate (4), since $T<P^{1/8}$. Others up to that height cost
$O_f(H P^{-s_0}hT\log P)$ by the [unit-interval zero count](../spectrum/smooth.md#2-a-density-bound-near-one).
The tail costs $O_f(Hh\log P/(b^2T))$ by the same count. Both
are $o(H\omega)$.

The principal term is $H\int f$. The signed exceptional contribution
is $-s_E P^{-\delta_1}H\int f+O_f(H\delta_1)$ since the support is
at scale $P$. Here $\delta_1=o(\omega)$ because $\delta_1=o(1)$.
Divide by $h$, squeeze the weighted prime sum between fixed smooth
minorants and majorants of $\mathbf1_{(0,1]}$ with integrals tending
to one, and use $\log p\sim\log P$ on the interval. This proves (1).
