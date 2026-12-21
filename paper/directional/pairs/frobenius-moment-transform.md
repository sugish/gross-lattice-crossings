# Integrating the two parts of the moving tail

Fix $n\ge2$ and one largest denomination $q\ge2$. Use the sample,
positive-coefficient exception $f$, normalized variable $Z$, and
probability weights $\nu_q(k)$ of the
[relative tail formula (2)](frobenius-profile.md#main-term).
In particular $k\mid q$ and

$$
 \nu_q(k)=\frac{\varphi(q/k)}q\,
 \frac{\prod_{p\mid k}(1-p^{1-n})}{\prod_{p\mid q}(1-p^{-n})}.
$$

Set $B=q^{1-1/n}$, $c_n=(n+1)/(2\zeta(n))$ and $m=n-1$.
Write $I_\lambda(x)=\int_0^x e^{-\lambda t}\,dt$ for $x\ge0$.
Thus $I_0(x)=x$ and otherwise $I_\lambda(x)=(1-e^{-\lambda x})/\lambda$.

## A finite identity

Let $h_m(S,x)$ be the slice density for Lebesgue measure on
$[0,x]^m$, zero outside $0<S<mx$. Use zero density when $x=0$.
For $x\ge0$, $K_b(x)=h_m(nb-x,x)$, and every real $\lambda$,

$$
 n\int_0^\infty e^{-n\lambda b}K_b(x)\,db
   = e^{-\lambda x}\int_{[0,x]^m} e^{-\lambda\sum_i t_i}\,dt
   = e^{-\lambda x}I_\lambda(x)^m . \tag{1}
$$

The substitution is $S=nb-x$. In the tail profile $x=\log k$
and $b=\log L$ with $L=B/R$. The profile's second term is exactly
$\sum_k\nu_q(k)K_b(\log k)$. Thus its integral at $\lambda=0$
is the divisor term of the [critical expansion (1)](frobenius-remainder.md).
For $n\ge3$ and $\lambda>0$ the same integral, multiplied by
$\lambda^m$, is the main expression of the [optimization memo (A)](frobenius-optimization.md).
These statements concern the profile at a finite modulus. The error
in the critical expansion needs the separate estimates of that proof.

## Approaching the critical moment from either side

**Theorem.** Along every sequence $q\to\infty$ and $\lambda\to0$,
including either sign and $\lambda=0$, put $s=n(1+\lambda)$.
Then

$$
 \boxed{\displaystyle
 B^{-n\lambda}\mathbf E_q Z^s
 \ \sim\ (1+\lambda)\sum_{k\mid q}\nu_q(k)
 \left[c_n \mathbf1_{k\le B}\,k^{-n\lambda}
        I_\lambda\big(n(\log(B/k))_+\big)
       +k^{-\lambda} I_\lambda(\log k)^m\right].} \tag{2}
$$

The prefactor $B^{-n\lambda}=q^{-(1-1/n)(s-n)}$ is the same
normalization as in the [fixed supercritical formula](frobenius-supercritical.md).
The proof uses a moving tail directly and requires no uniformity
in that formula's fixed-$s$ error term.

**Proof.** For $s>0$, put $P_q(L)=(B/L)^n\Pr_q(Z>B/L)$. Exactly,

$$
 B^{-n\lambda}\mathbf E_q Z^s
       =s\int_0^\infty L^{-n\lambda}P_q(L)\,\frac{dL}L . \tag{3}
$$

Replace $P_q$ by the two parts of the relative tail formula,
integrating the interior term $c_n\sum_{k\le L}\nu_q(k)$ on $1\le L\le B$
and the slice term on $1\le L<\infty$. Direct integration of the first
and (1) for the second give the right side of (2), denoted by $J$.

We justify this replacement even if $J$ is small.
Let $\Phi_q=\varphi(q)/q$ and
$A=\min(\log B,1/|\lambda|)$ with $1/0=+\infty$.
The interior term alone gives
$J\gg_n\Phi_q A$ by retaining $k=1$, since $\nu_q(1)\ge\Phi_q$.
Also $J\gg_n B^{-n\lambda}A$, by restricting to
$\sqrt B\le L\le B$. Indeed
$\sum_{k>\sqrt B}\nu_q(k)\le\zeta(n)\tau(q)/\sqrt B=o(1)$,
where $\tau$ counts divisors. Both bounds follow by integrating
within logarithmic distance $A/2$ of the corresponding endpoint,
and $A\to\infty$.

Fix $M>1$. For $L\le M$, the actual integral is $O_{n,M}(\Phi_q)$.
In fact $P_q$ vanishes below a positive constant by the cutoff
in [the critical proof](frobenius-critical.md). By monotonicity of
the unnormalized probability it suffices to bound $P_q$ at a fixed
$L_*\ge\max(M,L_0(n))$. Apply the
[two-sided formula (1)](frobenius-uniform.md#profile).
For bounded $k$ one has $w_k=\varphi(q/k)/q\le\Phi_q/\varphi(k)$
and $\nu_q(k)\le\zeta(n)w_k$. This gives the bound both for $P_q$
at $L_*$ and for the two profile integrals below $M$.

For $L\ge B/M$, the actual integral is $O_{n,M}(B^{-n\lambda})$
by $P_q(L)\le(B/L)^n$. The truncated interior integral has the
same bound. In the slice integral this range requires $k\ge B/M$
and $L\le k\le q$. Hence its contribution is at most

$$
 O_{n,M}\big(B^{-n\lambda}q^{n|\lambda|}(1+\log q)^m
                  \tau(q)/B\big)=o(B^{-n\lambda}).
$$

Here the slice integral without its exponential factor is at most
$(\log k)^m/n$ by (1). Both ends are therefore $o(J)$ at fixed $M$.

On $M\le L\le B/M$, both $L$ and $R=B/L$ are at least $M$.
The relative tail formula has relative error bounded by a quantity
tending to zero as $M\to\infty$, uniformly on this range by its
sequential statement. All weights are nonnegative. First let
$q\to\infty$ and $\lambda\to0$ with $M$ fixed, then let $M$ tend
to infinity. This proves (2).

## A supremum over the actual finite samples

For $\lambda>0$, direct optimization over all moduli satisfies

$$
 \lim_{\lambda\downarrow0}\lambda^{n-1}
 \sup_{q\ge2} q^{-(n-1)\lambda}\mathbf E_q Z^{n(1+\lambda)}
 =
 \begin{cases}
  9/\pi^2,&n=2,\\
  \mathcal M_n,&n\ge3,
 \end{cases} \tag{4}
$$

where $\mathcal M_n$ is the interval optimization in
[the optimization memo (B)](frobenius-optimization.md).
The supremum is finite for fixed $\lambda>0$ by the fixed-order
supercritical estimate. Formula (4) uses the sequential result (2)
to justify allowing the optimizing modulus to vary with $\lambda$.

Indeed bounded moduli contribute zero in the limit. For $q\to\infty$
put $y=k^{-\lambda}$. After multiplication by $\lambda^{n-1}$ the
bracket in (2) becomes

$$
 c_n\lambda^{n-2}(y^n-B^{-n\lambda})_+ + y(1-y)^{n-1}.
$$

This is bounded uniformly as $\lambda\downarrow0$, so (2) incurs
only $o(1)$ absolute error after scaling, including the factor
$1+\lambda$. For $n\ge3$ the first term vanishes uniformly.
The second term averaged against $\nu_q$ is the expression in
(A) of the optimization memo. Its supremum tends to $\mathcal M_n$
by (A) and (B) there. The prime selections in that memo have
$q\to\infty$ and attain this limit, proving both bounds.
In particular, four denominations admit the asymptotically optimal
choice $q=\prod_{p<\exp(b_*/\lambda)}p$ of Section 6 there.

For $n=2$ the displayed bracket is at most
$y+(c_2-1)y^2\le c_2$ for $0\le y\le1$, since $c_2=9/\pi^2>1/2$.
Along primes with $\lambda\log q\to\infty$, the weight at $k=1$
tends to one and $B^{-2\lambda}\to0$, giving equality in the limit.
These bounds on all sequences apply in particular to a choice of
moduli approaching the scaled supremum up to $o(1)$.
