# The last part of the unequal-minimum distribution

How rare is an almost maximal delay? Which of the two competing
obstructions ends it? Use the ordered pairs in
[the high-end count](unequal-integral.md). Put

$$
 M=\frac4{\sqrt3},\qquad C=\sqrt{\frac{64}{13\sqrt3}},
 \qquad R=\frac CM,\qquad
 K=\frac{3\sqrt3\,13^4}{143360\pi R^{7/2}}
   =0.99127056\ldots .
$$

**Endpoint law.** The integral in (1) of that count satisfies

$$
 I(C-\epsilon)=K\epsilon^4+O(\epsilon^5).
$$

In particular, with $N_p(c)$ the number of ordered pairs with
$d_Y<d_X$ and $h_X>cp^{3/4}$,

$$
 \lim_{\epsilon\downarrow0}\lim_{p\to\infty}
 \frac{N_p(C-\epsilon)\log p}{4\delta_p h_F p^{1/8}\epsilon^4}
 =K.
$$

The inner limit runs over primes. In this order of limits, choose a
pair uniformly from those above $C-\epsilon$. Then

* the fraction whose excess first occurs because a plane vector
  loses primitivity in $Y$ tends to $5/13$,
* the fraction whose excess first occurs at a vector outside that
  plane tends to $8/13$,
* the normalized distance $(C-h_X/p^{3/4})/\epsilon$ has limiting
  distribution function $x^4$ on $[0,1]$, also within either group.

No rate in $p$ is needed for this iterated limit.

## 1. Local coordinates

Use (7) of [the counting proof](unequal-integral.md#3-the-root-and-prime-measures).
Join the two markings into $t=u$ or $t=1-u$. The shape parameters now
have measure $3\,d\alpha\,dt/\pi$ on

$$
 2<\alpha<M,\qquad
 \sqrt{1-4/\alpha^2}<t<1-\sqrt{1-4/\alpha^2}.
$$

Write $\beta=4/\alpha+\alpha t^2$, $z=\sigma^2$. The other measure
is $dz\,d\lambda/(2\sqrt z)$. The competing heights are

$$
 H_1=\alpha z,\qquad H_2=1/z+z\lambda^2/\beta.
$$

For $c=C-\epsilon$ the restrictions are $H_1,H_2>c$ and
$3z^2<\beta$. The latter is strict with room at the limiting point.
By [the optimization](unequal-sharp.md#2-optimizing-the-two-obstructions)
and its [stability estimate](delay-stability.md), with $j=1$,
$a=\alpha,b=\beta$ and $H=c$, we have
$M-\alpha,\beta-\alpha,|z-R|=O(\epsilon)$. Consequently
$t=1/2+O(\epsilon)$, and $H_2>c$ forces $1-\lambda=O(\epsilon)$.

Set $a=M-\alpha$, $b=\beta-M$, $q=z-R$, $l=1-\lambda$ and
$D=M-2/M$. The two endpoints for $\beta$ are
$\alpha$ and $2\alpha(1-\sqrt{1-4/\alpha^2})$. Their derivatives
at $\alpha=M$ are $1$ and $-2$. Thus to first order our region is

$$
 a\ge0,\quad -a\le b\le 2a,\quad l\ge0,\qquad
 Mq-Ra\ge-\epsilon,\quad
 -Dq-Rb/M^2-2Rl/M\ge-\epsilon.
$$

The measure in $a,b,q,l$ is
$(3/(2\pi M\sqrt R)+O(\epsilon))\,da\,db\,dq\,dl$ since
$\partial\beta/\partial t=2\alpha t$. Each linearized face has an
error $O(\epsilon^2)$ and nonzero normal. The true region lies in a
box of diameter $O(\epsilon)$, as does the simplex below.
The volume of each possible discrepancy inside this box is therefore
$O(\epsilon^5)$. The density error contributes the same order.

## 2. Volume and the two mechanisms

Use the variables

$$
 t' = a+b,\qquad s=a-t'/3,\qquad
 v=q-(Ra-\epsilon)/M .
$$

Together with $l$ this is a change with absolute Jacobian one.
The region becomes the positive simplex

$$
 s,t',l,v\ge0,\qquad A s+B t'+L l+v\le E\epsilon,
$$

where

$$
 E=\frac1D+\frac1M=\frac{13}{5M},\qquad
 A=\frac{7R}{10M},\qquad B=\frac{8R}{15M},\qquad L=\frac{3R}5 .
$$

The volume is $(E\epsilon)^4/(24ABL)$. Multiplication by
$3/(2\pi M\sqrt R)$ gives $K\epsilon^4$.

Set $T=E\epsilon-As-Bt'-Ll$. In each slice $0\le v\le T$ the two
excesses above the threshold are $Mv$ and $D(T-v)$ to first order.
The first is smaller on a fraction $D/(M+D)=5/13$ of the slice.
The same face estimate applies to this extra comparison.

Indeed the proof of the counting formula identifies the actual
first norm with $\min(r^2 d_Y,L_X)$, where $L_X$ is the least norm
outside the transferred plane. Their normalized values are $H_1$
and $H_2+O(p^{-1/4})$ on this compact region. The equality surface
has measure zero since $H_1$ increases and $H_2$ decreases in $z$
when $3z^2<\beta$. The box approximation for fixed $c$ therefore
also works with either strict comparison imposed. In fact an exact tie at large $p$ would give independent vectors of
$X$ of the same norm below $p$, contrary to uniqueness up to sign. Replacing $\epsilon$ by $x\epsilon$
for fixed $0<x<1$ gives the last distribution function by taking
ratios, both overall and after either restriction.

[EdgeSimplex.lean](../../../lean/GrossCrossings/Directional/EdgeSimplex.lean)
checks the change of variables, the linear inequalities, the coefficient
identity and the slice fraction.
[EdgeVolume.lean](../../../lean/GrossCrossings/Directional/EdgeVolume.lean)
evaluates the linearized iterated integrals. The passage to the integral and the
Taylor estimates above are on paper.
