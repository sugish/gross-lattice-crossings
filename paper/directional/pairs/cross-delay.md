# Longer Mellin bands from a hybrid sum over pairs

Use the notation and normalization of [the short band estimate](high-right-low.md).
Write $\delta=\max(0,\log_P(\sqrt P/U))$, so that
$U\asymp P^{1/2-\delta}$, $V\asymp P^{1/2+\delta}$, and
$0\le\delta\le0.1246$. All bounds below allow factors $P^{o(1)}$.
The intervals may depend on the row and have arbitrary centres.

**Proposition.** Fix $0<\eta\le0.001$. For a height band of length
$O(Z)$, $Z=P^\tau$, $\tau\ge0$, the left side of
[the short band estimate (1)](high-right-low.md)
is $O(P^{-\eta+o(1)})$ if
$$
 \max(0.95\tau-0.2\delta,\ 0.45\tau+0.3\delta)\le0.049875-\eta.       \tag{1}
$$
For $\eta=0.0002$ one can take $\tau=0.0273$ uniformly, or
$0.02765$ when $U\ge P^{0.3759}$. At $U\asymp\sqrt P$ one can
take $0.05225$, and at $\delta=0.0662$ one can take $\tau=0.0662$.
The assertion also bounds arbitrary subcollections since the
integrand is taken in absolute value. It does not control the full
height range $P^{0.250125}$.

We keep the two heights in the Gram matrix when applying the
double-sum estimate. This saves a factor $Z^{1/4}$ in its last
squared term compared with integrating a pointwise estimate.
The argument works within one row and makes no assertion about
cancellation between rows.

## 1. A continuous Gram estimate

The input is [Heath-Brown's large values estimate](https://doi.org/10.1112/jlms/s2-20.1.8)
as stated in [Chen–Gupta–Li, Theorem 10.1](https://arxiv.org/pdf/2507.08296v2#page=40).
For a set of $M$ pairs $(t,\chi)$ with $\chi$ primitive of the
**same** modulus $f$, $|t|\le L$, $L\ge1$, and heights 1-separated
when the character is the same, it gives
$$
 \sum_{(t,\chi),(t',\chi')}
 \left|\sum_{n\sim N}c_n\chi(n)\overline{\chi'(n)}n^{i(t-t')}\right|^2
 \ll (fL)^{o(1)}
 (MN^2+M^2N+M^{5/4}\sqrt{fL}\,N)\max_{n\sim N}|c_n|^2.             \tag{2}
$$
Here $n\sim N$ denotes $N<n\le2N$. There is no lower length
hypothesis as in their large-values theorem for individual polynomials.

Let $\mathcal S$ be any $m$ high characters in a row and $I$ the
height interval. We claim
$$
 \sum_{\chi\in\mathcal S}\int_I |A_\chi(t)|^2\,dt
 \ll P^{o(1)}
 \left[1+\left(
 \frac{m q Z^2}{U^2}+\frac{m^2 Z^2}{U}
       +\frac{m^{5/4}\sqrt q\, Z^{7/4}}{U}\right)^{1/2}\right].      \tag{3}
$$
Partition by $f=\operatorname{cond}(\chi)$, retaining the bound $m$
for each part. There are $P^{o(1)}$ parts. For fixed $f$ the inducing
primitive characters are distinct. Use the vectors
$U^{-1/2}W(n/U)\chi(n)(n/U)^{it}$ for a smooth real compactly
supported $W$ on $(0,\infty)$ equal to 1 on $[1,2]$.
The coefficient vector has norm $P^{o(1)}$. For equal characters the
absolute Gram kernel is
$$
 \ll (1+|t-t'|)^{-2}+P^{o(1)}(1+|t-t'|)/U
$$
by the sum-integral comparison in [the energy estimate, §3](high-right-energy.md#3-the-narrow-range-of-nearly-equal-factors).
This portion has bounded operator norm by Schur since (1) gives
$\tau\le0.0665$ and $Z^2\ll U$. It suffices to bound the squared
Hilbert–Schmidt norm of the different-character part by the three
terms inside parentheses in (3).

### Completion and separation of the heights

Put $z=t-t'$ and partition $|z|$ dyadically at scale $L$ from 1
to $O(Z)$, including $|z|\le2$ in the first piece.
Group distinct characters by $h=\operatorname{cond}(\chi\overline{\chi'})>1$,
so $h\mid f$. Write $\psi$ for the primitive character of conductor
$h$ inducing the ratio. As in [the completed eighth moment](high-right-low.md#1-the-off-diagonal-eighth-moment)
remove the extra nonunits by inclusion-exclusion over squarefree
$d\mid q$ coprime to $h$, so $dh\mid q$.
Poisson summation gives, up to scalars of modulus at most one,
$$
 \frac1{d\sqrt h}\sum_{n\ne0}\overline{\psi(n)}
      F_z(nU/(dh)),\qquad
 F_z(v)=\int_0^\infty W(x)^2 x^{iz}e(-vx)\,dx .                  \tag{4}
$$
The zero frequency vanishes. All divisor splits cost $P^{o(1)}$
by Cauchy. The sum may be truncated at
$|n|\le P^\epsilon dhL/U$ for any fixed $\epsilon>0$ with negligible
error by repeated integration by parts. Use a fixed sign and write
$|n|=a b$, with $a$ supported on primes dividing $f$ and $(b,f)=1$.
Terms with $(a,h)>1$ vanish. For the rest, the character on $b$
is exactly $\overline{\chi_f(b)}\chi'_f(b)$ for the two primitive
inducers at $f$. There are $O_\kappa(1)$ possible $a$, since each
prime factor exceeds $P^{\kappa/8}$ and the truncation is polynomial.
This step permits applying (2) even when the ratio is imprimitive.

For either sign and fixed $j\ge0$,
$$
 \left|(v\partial_v)^j\big[v^{iz} F_z(\pm v)\big]\right|
      \ll_j L^{-1/2}\qquad(v>0).                                  \tag{5}
$$
In fact on substituting $y=vx$ the derivatives hit only
$v^{-1}W(y/v)^2$. After scaling back, each resulting integral has
a bounded smooth amplitude on the same fixed compact set and phase
$z\log x\mp2\pi vx$, up to a constant. Its second derivative has
size comparable to $L$ for $|z|\asymp L$ with $L>1$.
Use the second derivative test there and the trivial bound on the
first piece.

On $b\sim N$ apply Fourier inversion in $\log(b/N)$ with a smooth
cutoff equal to 1 on $[0,\log 2]$ to the expression in brackets in
(5) with $v=abU/(dh)$. This leaves $b^{-iz}$ times a superposition
of $(b/N)^{i\theta}$ with coefficients bounded by
$O(L^{-1/2}(1+|\theta|)^{-2})$ by (5). Cauchy in $\theta$ thus
costs $O(1/L)$ in the square, with a common integrable weight.
The upper truncation of $b$ depends only on the fixed parameters of
the group. For a nonempty block $N\ll P^\epsilon dhL/U$.

### Applying the double sum

Partition $I$ into $O(Z/L)$ intervals of length at most $L$.
Each has only $O(1)$ partners with $|t-t'|\ll L$.
For one such pair write $t=j+\rho$, $t'=j'+\rho'$ relative to
a common origin, with $j,j'$ integers of size $O(L)$ and
$0\le\rho,\rho'<1$. At fixed fractional parts and $\theta$ absorb
$b^{-i(\rho-\rho')}(b/N)^{i\theta}$ and the truncation into $c_b$.
These coefficients are now independent of the two characters and
both integers. After squaring we can drop the restrictions on the
pair, including its ratio conductor and the dyadic difference
condition. Apply (2) to all pairs $(-j,\overline{\chi_f})$
with $|j|\ll L$, giving $M\ll mL$. Integrating over $\rho,\rho'$
and the common weight in $\theta$ costs a constant. The singleton
$b=1$ is covered by the $M^2N$ term directly with $N\asymp1$.

The cost for this scale, using (4) and (5), is at most
$$
 \frac{P^{o(1)} Z}{d^2hL^2}
 \left(mL N^2+(mL)^2N+(mL)^{5/4}\sqrt{fL}\,N\right)
 \ll P^{2\epsilon+o(1)}
 \left(\frac{m q ZL}{U^2}+\frac{m^2 ZL}{U}
      +\frac{m^{5/4}\sqrt q\, Z L^{3/4}}{U}\right).
$$
Use $h,f\le q$ and $d\ge1$. Summing dyadic scales, taking $\epsilon$
arbitrarily small and taking the operator norm proves (3).

## 2. Integrating the weighted product

With $d_\chi$ as in [the energy estimate](high-right-energy.md),
the normalized expression on one row is bounded by
$P^{o(1)}\sum_\chi\int_I d_\chi |A_\chi B_\chi|$. This uses the
same bound on the Fourier transform of the short window as in
[the short band estimate, §3](high-right-low.md#3-integrating-the-larger-factor).
Set
$$
 b=(\tau-\delta)_+/2,\qquad a=(\tau+\delta)/2+b+\eta .
$$
Cauchy on $d_\chi<P^{-a}$ gives the exponent
$-a+(\tau+\delta)/2+b=-\eta$, by pointwise orthogonality for $A$
and the integrated second moment of $B$.

Split the rest into dyadic levels of size $m$, with maximum $D$
of $d_\chi$. The input estimates give
$$
 D\ll P^{-0.020675+o(1)},\quad Dm^{1/4}\ll P^{0.000125+o(1)},
 \quad m\ll P^{4a+0.0005+o(1)} .
$$
Subdivide also at $P^{-0.028}$. For the constant term in (3),
$D\le P^{-0.028}$ costs at most $P^{-0.028+b+o(1)}$ by Cauchy.
By (1), $b\le0.02625$. On $d_\chi\ge P^{-0.028}$ the size is
$\ll P^{0.1125+o(1)}$. The integrated $B$ estimate on this set
is $P^{o(1)}$ by the Schur argument of
[the energy estimate, (6)](high-right-energy.md#3-the-narrow-range-of-nearly-equal-factors):
$0.1125+3\tau/2-1/4\le-0.03775$ and $Z^2\ll V$.
This handles the constant term in both cases.

For the other three terms in (3) use the general $B$ cost $P^b$
after Cauchy. After taking fourth roots and multiplying by $D P^b$
the exponents are at most
$$
 a-0.124875-\eta,\qquad
 2a-0.12475-\delta/4-\eta,\qquad
 5a/4-0.06234375-\delta/4-\tau/16-\eta .
$$
Condition (1) is equivalent to $a\le0.049875+0.2\delta+0.05\tau$,
so the last exponent is at most $-\eta$. The first two have slack:
$a<0.08$, and
$2a-\delta/4\le0.09975+0.15\delta+0.1\tau
\le0.09975+0.15\delta+0.1(0.049875-0.3\delta)/0.45<0.12475$.
This proves the proposition by summing the levels and averaging the rows.

[CrossHybrid.lean](../../../lean/GrossCrossings/Directional/CrossHybrid.lean) checks the exponents in (3), the region (1) and the stated examples. The analytic estimates remain paper inputs.
