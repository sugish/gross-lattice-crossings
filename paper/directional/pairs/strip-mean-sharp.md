# Type I up to the mass exponent of a single strip

We use the original modular inverse in the quadratic phase.
Exact coincidences are counted by two-dimensional lattices.
Cauchy–Schwarz bounds the multiplicity of every shifted coincidence
by the same count, and a second derivative estimate saves on the
larger shifts.

## 1. Statement

Use [the notation of the Type I estimate](strip-mean.md#1-statement).
In particular $d\asymp\sqrt P$ is odd, $V_0(v)=V((v-v_0)/H)$,
$T=P^t$, $H=\sqrt P/T$, $Y=P/T$, $X\asymp P$.
Assume

$$
             1/6\le t<1/5,\qquad M\le P^\alpha,\qquad
             \alpha<1-2t .
$$

Let $Q\ge1$ be fixed with $(Q,d)=1$ and let $(a,Q)=1$.
Put $K=dM/Y$, $J=d/H$, $\mu_d=d^{-1}\sum_v V_0(v)$.
For arbitrary $|\alpha_m|\le P^{o(1)}$ we have

$$
\begin{aligned}
 &\sum_{\substack{m\sim M\\(m,d)=1}}\alpha_m
 \sum_{mn\equiv a\bmod Q}
 W\left(\frac{mn-X}{Y}\right)
 \left(\sum_{4mn+v^2\equiv0\bmod d}V_0(v)-\mu_d\right)\\
 &\hspace{30mm}\ll P^{o(1)}\frac{YH}d\,\mathcal E,\qquad
 \mathcal E^2=
 \frac{KJ}d\left(1+\frac{d\sqrt T}{M}\right)
   +\frac Kd\left(1+\frac KT\right).
                                                        \tag{1}
\end{aligned}
$$

The inner sums are over integers $n$ and $v$ respectively, without
unit restrictions. The estimate permits either $Q=1$ or a fixed
progression and does not require squarefreeness of $d$. On taking
$M=P^\alpha$ the exponents in $\mathcal E^2$ are

$$
 \alpha+2t-1,\quad 5t/2-1/2,\quad
 \alpha+t-1,\quad 2\alpha+t-3/2.
$$

All are negative, the last being strictly below $1/2-3t$.
The upper bound for $\alpha$ equals the exponent of $YH/d$.
Section 6 explains the strict inequality in this general setting.

## 2. The mean square

Use [the two Poisson expansions](strip-mean.md#2-completing-the-two-smooth-variables)
at $c=1$ and [their fixed-class form](strip-classes-i.md).
Separate $m$ into unit classes modulo $Q$. The zero frequency
in the first expansion cancels the comparison term up to a negligible
error, since $Y/(MQ)$ grows by a power. At frequency $k\ne0$ write
$g=(k,d)$, $k=g l$, $f=d/g$, and set

$$
           K_g=fM/Y=K/g,\qquad J_g=f/H=J/g .
$$

For fixed $g$ keep $0<|l|\le QP^\epsilon K_g$ with $(l,f)=1$
and $|s|\le P^\epsilon J_g$, at negligible cost, where $s$ is the
second dual variable. Take $\epsilon>0$ arbitrarily small.
Absorb the Jacobi symbol $(m/f)$ and $M/m$ in the coefficient,
apply Cauchy in $m$, and enlarge the resulting square to every
integer $m$ with a smooth nonnegative majorant on $[M/2,3M]$.
All factors involving the fixed class are now independent of $m$.
The contribution of this block to the **squared** relative error
is bounded, up to $P^{o(1)}$, by

$$
 \frac1f\frac1M\sum_m W_1(m/M)
 \left|\sum_{l,s} c_{l,s} \widehat W(-lY/(mfQ))
       e\left(-\frac{mQ\bar l s^2}{f}+\frac{lX}{mfQ}\right)
 \right|^2 .                                             \tag{2}
$$

Here $\bar l$ is the inverse modulo $f$, $W_1$ is the majorant,
$e(z)=\exp(2\pi i z)$, and $c_{l,s}$ have bounded modulus.
The divisor choices for $g$ cost $P^{o(1)}$.
Separate $s=0$ before squaring. By [the zero dual variable
argument](strip-mean-plus.md#zero-dual-variable) this part costs
$\ll P^{O(\epsilon)+o(1)}(K/d)(1+K/T)$.

For the remaining pairs $s,s'\ne0$ we have
$|s|^2,|s'|^2=o(f)$ since $P^{2\epsilon}J_g^2/f\ll
P^{2\epsilon+2t-1/2}$. Thus $f>1$. For a pair put

$$
 \beta\equiv Q(s^2\bar l-{s'}^2\overline{l'})\pmod f,\qquad
 |\beta|\le f/2,\qquad
 D=\max(1,T|l-l'|/K_g)\ll P^\epsilon T .
$$

The normalized $m$ sum in (2) before the factor $1/f$ is negligible
to arbitrary power unless

$$
                   |\beta|\ll P^{4\epsilon} fD/M .       \tag{3}
$$

In that range it is $O(P^{O(\epsilon)}D^{-1/2})$.
Indeed nonempty blocks have $M\gg P^{1/2-t-\epsilon}$
since $K_g\gg_Q P^{-\epsilon}$. Hence $P^{4\epsilon} D/M=o(1)$.
After Poisson in $m$ and writing $m=Mu$, the phase of the zero
translate is

$$
             -M\beta u/f+(l-l')X/(MfQ u).
$$

The reciprocal term has all fixed derivatives bounded by $O_j(D)$
on $[1/2,3]$. The smooth amplitude has derivatives
$O_j(P^{j\epsilon})$. Repeated integration by parts gives (3)
and disposes of all nonzero translates, whose linear slopes
are at least half the absolute translate times $M$. If $D>1$,
the second derivative has magnitude comparable to $D$.
On the subinterval where the first derivative has absolute value
below $\sqrt D$, use the length bound $O(1/\sqrt D)$.
On the at most two remaining intervals a single integration by parts
suffices, since the derivative is monotone. For $D=1$ use the
trivial bound.

## 3. Exact coincidences

For $\beta=0$, we count all pairs without the second derivative
saving. Put $e_0=(|s|,|s'|)$, $s=e_0 u$, $s'=e_0 v$,
$F=f/(e_0^2,f)$. Thus

$$
 u^2 l'\equiv v^2 l\bmod F,\qquad
 |u|,|v|\le S=P^\epsilon J_g/e_0,\qquad
 S^2=o(F).
$$

The last assertion follows from $(e_0^2,f)\le e_0^2$.
The numbers $u,v$ are units modulo $F$ by the congruence and
coprimality. Each slope $\rho=v/u\bmod F$ fixes the primitive pair
$(u,v)$ up to its overall sign, since the determinant of any two
such pairs is divisible by $F$ and $O(S^2)$. There are $O(S^2)$
slopes.

Let $\lambda_\rho$ be the shortest length in the lattice
$l'\equiv \rho^2 l\bmod F$ of determinant $F$.
With $A=QP^\epsilon K_g$, the number of nonzero pairs in the
box of radius $A$ is

$$
                 \ll A^2/F + A/\lambda_\rho .
$$

Indeed if the box contains such a pair then $\lambda_\rho\ll A$.
Count parallel lines spaced by $F/\lambda_\rho$ and points on
each line spaced by $\lambda_\rho$.
The number of unit slopes with $\lambda_\rho\le z$ is
$\ll P^{o(1)}z^2$ for $1\le z\ll\sqrt F$. A nonzero short
vector $(i,j)$ has both coordinates nonzero for large $P$.
For $b=(i,F)$ we have $b\mid j$ and $\rho^2$ is prescribed
modulo $F/b$, giving at most $bP^{o(1)}$ slopes by the elementary
unit square-root bound at odd prime powers. Sum over $b\mid F$
using $O((z/b)^2)$ vectors with both coordinates divisible by $b$.
Here $F\to\infty$ since $S\ge1$ and $S^2=o(F)$.
Summing $1/\lambda_\rho$ dyadically up to $S$ and trivially
beyond $S$ now gives $O(P^{o(1)}S)$ over the slopes in question.

Thus at fixed $e_0$ the cost is
$\ll P^{o(1)}(A^2S^2/F+AS)$. Sum over $e_0$ using

$$
 \sum_{e_0\ge1}\frac{(e_0^2,f)}{e_0^2}
 \le \zeta(2)\sum_{b\mid f}\frac{b}{(b^\sharp)^2}
 \le \zeta(2)\tau(f),\qquad
 b^\sharp=\prod_{\ell^j\parallel b}\ell^{\lceil j/2\rceil}.
$$

Indeed $b\mid e_0^2$ forces $b^\sharp\mid e_0$.
After division by $f$ in (2) the total for $\beta=0$ is

$$
 \ll P^{O(\epsilon)+o(1)}
 \left(\frac{K_g^2J_g^2}{f^2}+\frac{K_g J_g}{f}\right).
$$

## 4. Shifted coincidences

Let $A(j)$ count the retained $(l,s)$ with $s\ne0$ and
$Qs^2\bar l\equiv j\bmod f$. For each residue $\beta$ the number
of pairs is at most

$$
 \sum_{j\bmod f} A(j)A(j-\beta)
 \le \sum_{j\bmod f} A(j)^2
 \ll P^{O(\epsilon)+o(1)} K_g J_g .
$$

Indeed the last sum is the exact count of Section 3 before division
by $f$, and $K_gJ_g/f\le KJ/d=o(1)$. This bound is valid for the
full set of pairs, hence also for each subset on which $D$
belongs to a given dyadic interval $D_0\le D<2D_0$.

For $\beta\ne0$, (3) leaves $O(P^{4\epsilon}fD_0/M)$ possible
shifts in this interval, without an additive constant because
zero is excluded. Combine the count with the
$O(P^{O(\epsilon)}D_0^{-1/2})$ oscillatory bound of Section 2.
Including the factor $1/f$ from (2), the result is at most

$$
 P^{O(\epsilon)+o(1)}\frac{K_g J_g\sqrt{D_0}}M
 \ll P^{O(\epsilon)+o(1)}\frac{K J\sqrt T}M.
$$

Together with the exact coincidences and the $s=0$ term this
proves (1) on taking $\epsilon$ arbitrarily small.

## 5. Maximal intervals

For the [interval form (7)](strip-mean.md#5-arbitrary-intervals-and-divisor-weights),
assume additionally $P^-(d)>P^\kappa$ for some small fixed
$\kappa>0$ and nonnegative test functions. Then (7) holds on
$1/6\le t<1/5$ for every fixed $\gamma<1-2t$, with the
additional indicator $mn\equiv a\bmod Q$ allowed.
Indeed apply (1) in dyadic blocks with $\alpha$ strictly between
$\gamma$ and $1-2t$. The terms with $(m,d)>1$ are bounded absolutely
as in the cited proof and give a power saving.

For the remaining terms partition the argument of $W$ into smooth
cells of width $P^{-\epsilon/2}$. The first frequency cutoff still
has a negligible tail. After rescaling $m$ the transformed amplitudes
in Section 2 have $j$th derivatives $O_j(P^{j\epsilon})$ on the retained
modes, since their Fourier arguments are $O(P^\epsilon)$ and the
moments of the cutoffs are uniformly bounded. The comparison sum
has a negligible nonzero tail since $Y/(MQ)$ grows by a fixed power.
For endpoint cells use the same nonnegative majorants as in (7).
Their main terms have a factor $1/Q$ and each $m$ meets only
boundedly many such cells, saving $P^{-\epsilon/2}$ before divisor
losses. The strict margins in (1) absorb the $P^{O(\epsilon)}$
losses, including the total number of cells, on taking $\epsilon$
small enough. This proves the stated maximum over independent
intervals. The result controls one smooth factor only.

## 6. An obstruction for a single modulus

For fixed nonnegative $W,V$ with positive integrals and $Q=1$,
no uniform power saving in (1) relative to $YH/d$ can hold for
all coefficients on every dyadic block up to $P^\alpha$ with
$\alpha>1-2t$. Choose $1-2t<\alpha'<\min(\alpha,1-t)$ and
$M=P^{\alpha'}$. At most

$$
                 P^{o(1)}H(1+Y/d)=P^{1-2t+o(1)}
$$

values of $m$ can have even one pair $(n,v)$ contributing to
the congruence sum. Indeed there are $O(H)$ possible $v$, each
selecting one class for the integer $mn$ in a window of length
$O(Y)$, and each such integer has $P^{o(1)}$ divisors.

Take coefficient one on the remaining $m$ coprime to $d$ and
zero elsewhere. There are at least $M P^{-o(1)}$ such $m$ by
inclusion-exclusion, since $\varphi(d)/d\ge 2^{-\omega(d)}$
and the counting error is $O(2^{\omega(d)})$. Only the negative
comparison term survives. It has magnitude
$\gg P^{-o(1)}YH/d$ by smooth summation, since $Y/M$ grows by
a power and $\mu_d\asymp H/d$.

Even at $\alpha=1-2t$ a power saving cannot hold uniformly in
the parameters of Section 1. Take $M=P^{1-2t}/2$, any fixed
$X\asymp P$ and a prime $d\in[A\sqrt P,2A\sqrt P]$ for a
sufficiently large constant $A$. There are
$O_W(\sum_{m\sim M}(1+Y/m))=O_W(Y)$ possible pairs $(m,n)$
in the support of the first weight. For each such pair there
are at most two admissible residue classes of $v$ modulo $d$.
With $v_0$ uniform on $[0,d]$, the probability that the support
of $V_0$ meets either class is $O_V(H/d)$ by periodicity.
The expected number of contributing pairs is therefore
$O_{W,V}(YH/d)=O_{W,V}(M/A)$, with constants independent of $A$.
Choose $A$ large enough that some $v_0$ leaves at most $M/4$
contributing pairs. Since $d$ is prime, $\gg M$ values of $m$
remain coprime to $d$ and free of contributing pairs. With their
indicator as coefficient, the comparison term alone has magnitude
$\gg YH/d$, since $Y/M=2P^t$ and smooth summation of $V_0$ is
uniform in its center.

These obstructions concern the general single-modulus problem
with arbitrary coefficients. The endpoint example uses freedom
in $d$ and $v_0$ that the Gross lattice application does not
provide. Neither argument obstructs a sum over many moduli
with the same coefficients.
