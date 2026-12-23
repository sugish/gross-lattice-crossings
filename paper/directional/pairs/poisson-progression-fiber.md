# Two moment windows for selected primes

Restricting the inputs to primes congruent to $1\bmod 4$ doubles the
critical ratio $2^{r-1}/(m\log m)$. The separation of the two windows,
measured in numbers of inputs, keeps the same logarithmic term **and**
the same constant term. This note gives the changes to the paper proofs
for the Haar experiment. The last section specifies the extra input
needed for moving arithmetic levels.

[Lean results and replay](window-verification.md) · [Prior work](window-comparison-v09.md)

## 1. Statement

Fix an increasing sequence of primes
$$
                  a_i\sim c\,i\log i,\qquad 1\le c<\infty .
$$
Use the [whole-surface model](poisson-fiber-law.md#1-result) with
pairwise coprime orders $N_i\ge3$. Require that their **least** prime
factors, sorted increasingly, are at least $a_1,\ldots,a_m$ term by term.
The *selected list* takes $N_i=a_i$ except that $a_i=2$ gives $N_i=4$.
Write
$$
 L=\log m,\quad M=2^{m-1},\quad w=2^{r-1},\quad d_m=\frac{w}{cmL},
 \quad f(d)=(1+d)\log(1+d)-d\log d,\quad f(d_*)=\log2.
$$
Thus the density relative to all primes is $\alpha=1/c$. Put
$n_i=N_i/\gcd(2,N_i)$, $\psi(n)=n\prod_{p\mid n}(1+1/p)$ and
$$
 Q=\frac6{\pi^2M}\prod_{i\le m}\left(1+\frac{w-1}{\psi(n_i)}\right),
 \qquad D=Q\frac r{r-3}\quad(r>3).
$$
Let $s$ be the shortest length, $u^2=x/(\pi M)$, $Y_x$ the number of
signed labels up to reversal hitting the radius-$u$ disk, and
$B_x(b)=\mathbb E[(Y_x)_r\,;s\le bu]$.

**Proposition.** Along integer pairs with $m\to\infty$ and $d_m\to d_*$,
for some $\gamma>0$,
$$
 \mathbb E(Y_x)_r=x^r+x^2D+O(e^{-\gamma m}),\qquad
 B_x(b)=x^2QK_r(b)+O(e^{-\gamma m}).
 \tag{1}
$$
These bounds are uniform in the allowed orders, shift laws,
$1/2\le x\le2$ and $0\le b\le B$ for each fixed $B<\infty$.
Here $K_r$ is the [same geometric integral](poisson-fiber-law.md#7-the-shape-seen-by-a-tuple-of-hits).
For $\limsup d_m<d_*$ the unit-window moment tends uniformly to one.
For $\liminf d_m>d_*$ and $r=O(L)$ it diverges on the selected list.

The two exact centers of the selected list are the zeros $\mu,\nu_f$
of the linearly interpolated logarithms of $D,QR_r$, respectively, where
$R_r=r/(r-3)-K_r(2)$. Both centers $z$ satisfy
$w/(z\log z)\to c d_*$. If
$$
                a_i=c\,i(\log i+O(\log\log i)),                 \tag{2}
$$
then, with $\theta=\log2-\log(1+d_*)$ and $A_0=8\sqrt{2/\pi}$,
$$
               \mu-\nu_f=\frac{\tfrac32\log r-\log A_0}{\theta}+o(1).
               \tag{3}
$$
Section 4 proves the exact-center laws even without the rate (2).

## 2. Which prime bounds change

Use [T](poisson-threshold.md), [IW](poisson-inner-window.md) and
[N](poisson-normal.md) for the three counting arguments. In their
decreasing order of least prime factors use
$$
 i=m+1-v,\quad t=i/m,\quad q_v=a_i,\quad z_v=\log q_v,\quad
 A_v=2w/q_v,\quad l_v=1+w/q_v.
$$
Using the first $m$ unrestricted primes for $q_v$ would introduce an
extra factor $c$ in $A_v$ and can destroy the exponential savings.
Even clipping at $mL$ as in T §3 would change the envelope. We use
the full $\log a_i$, which is $O(L)$.

At criticality, uniformly for $t\ge\xi>0$,
$A_v\to C_*/t$ in the sense of a vanishing additive error, where
$C_*=2d_*$. For $i\le\sqrt m$ the sum of $\log(1+A_v)$ is
$O(\sqrt m L)$. For larger $i$ we have $a_i\gg iL$,
so the contribution of $t<\xi$ divided by $m$ is
$O(\xi(1+|\log\xi|))+o(1)$. In particular, for every fixed $h>0$,
$$
 \frac1m\sum_i\log(1+h w/a_i)\longrightarrow
 \int_0^1\log(1+h d_*/t)\,dt=f(hd_*).
 \tag{4}
$$
The same proof works with any positive finite limit of $d_m$.
Consequently $\prod l_v=\exp(m\log2+o(m))$ and $Q\le\exp(o(m))$,
since $\psi(n_i)\ge a_i+1$ after reordering. In fact $n_i>1$ and
every prime dividing it divides $N_i$.

**Ordinary region and small $X$.** In IW §§2–3 keep their $H,k,j,X$
and normalized count $\mathcal W$. The proof above $s=M^{-1/8}$
only requires $r/L\to1/\log2$ and pairwise coprimality.
For (IVa) the marked-step deficit at the cutoff $L$ is bounded by
$\sum_{p\le m}\log(m/p)=O(m/L)$ over **all** primes because the
actual least factors are distinct. Also $r\log2=L+\log L+O(1)$.
Thus $X=O(m)$ allows the same replacement of $L$ by $r\log2$
at cost $o(m)$ in the exponent. The late-record count is unchanged,
including at $X\le4\log H$ as used in N §3.

**The rank gaps.** In T (4)–(5) a marked index at unchanged dimension
is at least $q_v$ except at the one possible even order. The errors for
dimension drops and that order are still $O(rL)$. In T (6) use
$2^r=A_v q_v$ exactly. The cut bound is
$A_v^{u/(j+u)}2^{-u(k-u)/r}$ for $u>0$. Thus the block splitting,
which uses ranks alone, has the same exceptional-position cost by the
tail estimate above. For $k/r\to0$ the late-record bound uses
$(k/r)\sum\log^+ A_v=o(m)$. For $k/r\to\lambda\in(0,1)$ the log rate
is at most $\lambda\int_0^1\log^+(C_*/t)\,dt=\lambda C_*$.
For $k/r\to1$, $j=0$ gives at most $1+\log C_*$. For $j\ge2$,
the two splits of IW §5 give exactly the envelopes
$$
 h(t)=C_*/t,\qquad
 l(t)=\max(1/2+C_*/(2t),\,1+C_*/(4t)).
$$
Indeed the union of large cuts at starting rank at most $r-b$ costs
at most $(1+o(1))(A_v/2^b)^{k/(r-b)}$ for $b=0,1,2$ away from the
small-$t$ tail. The estimate of the variation across those cuts
uses $z_v=O(r)$ there. The ratio $l/h$ is increasing, so the maximum
over split positions occurs at an endpoint. Both log integrals
are strictly below $\log2$ since $C_*<\log2$ and
$l(t)<1+C_*/(2t)$. This restores (IVb).

For the strict subcritical assertion take any $d\in(0,d_*)$ above
the limsup and use T with $R=\lfloor\log_2(2dc mL)\rfloor$.
For $R/2\le r\le R$ take $A_v=2dc mL/q_v$ instead. This dominates
$2^r/q_v$ and has the same tail bound with $2d$ replacing $C_*$.
T §7 needs just one split for $j\ge1$, with low envelope $1+d/t$.
The maximal log rate is at most $f(d)<\log2$, since $2d<f(d)$.
The reduction in T §2 uses $R/L\to1/\log2$ and handles smaller $r$
by the leading-order bound. This proves the strict upper assertion.

**Codimension one.** Return to criticality. In IW §6 the fixed-plane
suffix index is at least $q_v$ when nontrivial. The prefix estimate
(VIII) uses $q_v\le a_m\ll w$ and hence
$q_v^{1/(r-\lfloor\sqrt r\rfloor)}\le2+o(1)$ uniformly. Compare that
estimate to $l_v$. The bounding logarithms $\log(2w/(w+q_v))$ increase
with $v$ and have mean tending to
$$
          \int_0^1\log\frac{2d_*}{t+d_*}\,dt
          =1+\log C_*-f(d_*)<0 .
$$
Thus **every** prefix of length $n$ gains $e^{-\gamma_0 n}$
for some $\gamma_0>0$ after absorbing the uniform $o(1)$ per step.
For $X_n\ge n\log w$ the trivial bound one also saves exponentially
relative to the prefix product, since $\min l_v\to1+d_*>1$.
The recorded-length cost and interval losses in IW (VII)–(IX)
are unchanged. This gives (IVc) with $S=\sum_v\log l_v-m\log2$.

For a non-sign normal in N §2, the divisibility argument still uses
$\log N_v\ge(1-o(1))L$ on $m/4\le v\le m/2$. On at least $m/8$
positions the improvement factor is at most
$d_* /(d_*+1/2)+o(1)<1/2$ because $q_v\ge(c/2+o(1))mL$ there.
Thus N (1) and its shape summation apply, with (4) absorbing the
subexponential factor. This excludes multiple fibers and the far
part of the cusp as in N §§3–4.

## 3. The surviving fiber

Write $J$ for the free signs and $j=|J|$. In the
[two tail estimates](poisson-fiber-law.md#3-the-two-tails-of-the-free-sign-count)
replace $p_i$ by $a_i$. For fixed $0<v<1$ the bounds before the
factor $v^{-\delta m}$ are $\prod(1+vw/a_i)$ and $\prod(v+w/a_i)$.
By (4) their log rates tend to $f(vd_*)$ and $\log v+f(d_*/v)$.
As $v\downarrow0$ these tend to $0$ and $1+\log d_*<0$.
Choosing $v$ and then $\delta$ gives exactly the two exponential
savings of that argument, including the all-free case. The
[conditional arc estimates](poisson-fiber-inputs.md#2-conditional-arc-estimates)
require only coprimality and the bound on the product of any $h$
orders by $h!$ from below. Hence the horizontal concentration and
integration in §§4–5 of the fiber proof use the same $Q\le\exp(o(m))$
and $r=O(L)$. Inserting the cutoff $s\le bu$ only truncates an
integral with absolute error bounds. This proves (1).

For the strict lower assertion use the selected list. Choose
$d_*<d<\liminf d_m$ and $r'=\lceil\log_2(2dc mL)\rceil\le r$
eventually. Set $w'=2^{r'-1}$, so $w'/(cmL)\in[d,2d]$.
Under reweighting by $(w')^j$ the free indicators are independent
with probabilities $w'/(w'+a_i)$. On the last half of the list these
stay away from both zero and one. Thus $j,m-j\ge\delta m$ with
probability tending to one for some $\delta>0$, by the variance
bound for independent indicators. For $x=1$, $u/2\le s\le u$,
each fiber on this event passes $|v|\le us/2$ with conditional
probability $\gg M^{-1}$ by the vertical arc estimate, where $v$
is its centered second coordinate. Every horizontal choice then
passes. Each such fiber gives $(2^j)_r\ge(2^j)^{r'}/2$ for large $m$
since $r=O(L)$ and $2^j$ grows exponentially. The $M/2^j$ fibers
and shape mass $\gg M^{-1}$ give a lower bound
$\gg\mathbb E[(w')^j]/M$. Its lower log rate is at least
$f(d)-\log2>0$ by (4) and $\sum_{i\le m}\log(1+1/a_i)=o(m)$.

## 4. The centers and the rate

On the selected list
$$
 Q=\frac{12}{\pi^2}\prod_{i\le m}\frac{a_i+w}{2(a_i+1)} .
$$
For large fixed $r$ both scores $D,QR_r$ start above one at $m=1$
since $R_r\sim A_0 r^{-3/2}$ by the
[geometric calculation](poisson-window-shape.md#a-thinner-region-just-beyond-two).
Their successive ratios decrease to $1/2$. For fixed $d>0$ take
an integer near the solution of $w=cdm\log m$. The log rates of
both scores tend to $f(d)-\log2$ by (4), since $\log r=o(m)$.
Bracketing by $d$ on either side of $d_*$ proves the center ratios
in §1. Between the centers and at bounded offsets from them the log
increments are uniformly $-\theta+o(1)$ by $a_i\sim c i\log i$.
The two interpolated scores have constant log difference
$$
      \log\frac{r}{(r-3)R_r}=\tfrac32\log r-\log A_0+o(1).
$$
This proves $\mu-\nu_f\sim(3/(2\theta))\log r$.

For the additive precision in (3), assume (2). Uniformly for $d_m$
in a compact subinterval of $(0,\infty)$,
$$
             \frac{\log D}{m}=f(d_m)-\log2+O(\log L/L).
$$
Indeed for $i\ge\sqrt m$ replace $a_i$ by $ciL$. The error in
$\log(1+w/a_i)$ is at most $|\log(a_i/(ciL))|$ by differentiation,
hence $O((\log L+|\log(i/m)|)/L)$. The remaining indices cost
$O(L/\sqrt m)$ on average. The decreasing integrand
$\log(1+d_m/t)$ gives a Riemann sum error $O(L/m)$ by integrating
the first cell separately. The normalization by $\prod(1+1/a_i)$
costs $O(L/m)$ since $a_i\ge i+1$. The same estimate holds for
$\log(QR_r)/m$ here. At the integer just above either zero the log
score has magnitude at most $\log2$. As $f'(d_*)>0$ this gives
$d_m=d_*+O(\log L/L)$ at both such indices and throughout the
intervening range by monotonicity. Thus each step has slope
$-\theta+O(\log L/L)$ by (2). The accumulated error over the
$O(\log r)$ steps is $O((\log L)^2/L)=o(1)$, proving (3).

For any fixed nonempty union of reduced residue classes modulo
$q\ge3$, [Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.3,
(1.13)](https://arxiv.org/pdf/1802.00085#page=5) and the expansion of
$\operatorname{Li}$ in [Lemmas 5.8–5.9](https://arxiv.org/pdf/1802.00085#page=58)
give the prime count
$\alpha X/\log X+O_q(X/\log^2 X)$, where $\alpha$ is the fraction
of reduced classes used. Substitution of $X=a_i$ first gives
$\log a_i=\log i+O(\log\log i)$ and then (2) with $c=1/\alpha$.
Finite insertions or deletions do not affect (2). No uniformity in
the modulus is claimed. In particular, summing over the two reduced
classes modulo 3 and restoring 3 yields $p_i=i(\log i+O(\log\log i))$
for the $i$th prime. Thus every fixed real $c\ge1$ is realized by
$a_i=p_{\lfloor ci\rfloor}$, which also satisfies (2).

**Frobenius classes.** Fix a nontrivial finite Galois extension
$E/\mathbb Q$ with group $G$ and a nonempty union $C$ of conjugacy
classes. Take the unramified rational primes with Frobenius in $C$.
[Thorner and Zaman, Theorem 1.1](https://arxiv.org/pdf/1803.02823#page=2)
gives the same count with $\alpha=|C|/|G|$ and a field-dependent
error $O_E(X/\log^2 X)$ after summing the constituent estimates.
Indeed, the discriminant and degree are fixed, so both exponential
errors in that theorem decay faster than $1/\log X$. Any exceptional
zero $\beta_1<1$ is fixed too, and
$\operatorname{Li}(X^{\beta_1})=o(X/\log^2 X)$. Hence (2) and (3)
apply without GRH. This is a restriction on the input primes in the
same planar experiment.

For example, take primes for which $X^3-2$ has no root modulo $p$.
The polynomial is Eisenstein at 2 with nonsquare discriminant $-108$,
so its splitting field has group $S_3$. At $p>3$ the three roots
remain distinct modulo a prime above $p$. Frobenius acts there by
raising to the $p$th power, so a root lies in $\mathbb F_p$ exactly
when the permutation fixes it. The two 3-cycles give $\alpha=1/3$.
For computation the cube map is bijective when $p\equiv2\bmod3$.
For $p\equiv1\bmod3$ cyclicity gives the no-root condition
$2^{(p-1)/3}\not\equiv1\bmod p$. Both 2 and 3 have a root.

At $x=1$, bias the experiment by $(Y_1)_r$. If $m-\mu\to h$ then
$D\to e^{-\theta h}$, so the probability of $s/u\le2$ tends to
$1/(1+e^{\theta h})$. If $m-\nu_f\to h$ then $QR_r\to e^{-\theta h}$.
Given $s/u>2$, the CDF of $(r-3)\log(s/(2u))$ at any fixed $t\ge0$
tends to $(1-e^{-t})/(1+e^{\theta h})$. Indeed, subtract the two
cutoffs in (1) at $2$ and $2e^{t/(r-3)}$ and use
$K_r(2e^{t/(r-3)})-K_r(2)=R_r(1-e^{-t})$.
Only bounded-step slopes are needed for these exact-center statements.
The offset hypotheses are subsequential.

## 5. Arithmetic scope and finite checks

The transfer here concerns (1) and the two center laws for $d_m\to d_*$.
For the [Gross plane sampling convention](poisson-fiber-law.md#6-moving-gross-planes)
take squarefree $k=\prod_{i\le m}a_i$ and an available content.
The order at two is 4 when present. The fixed-level identification
applies first at each fixed $k$. For simultaneous limits the same
external [moving-level estimate (1)](poisson-level.md#1-result-and-external-input)
is required, with $k\le p^\eta$, $\eta<1/3$ and $\eta(A+1)<\delta$
in its notation. The smoothing cost is unchanged because
$k\ge m!$, $M^r\le k^{1+o(1)}$, $M=k^{o(1)}$ and $Q\le e^{o(m)}$.
The height tail uses (IVa–c) above. Under smoothing at $1/M$, each
restricted moment is sandwiched separately using $x=e^{\pm2/M}$
with the same normalized cutoff $b$. Thus the absolute errors remain
exponentially small. The argument retains the dependence on
[Venkatesh, Theorem 7.1](https://arxiv.org/pdf/math/0506224#page=47),
whose proof is omitted in that source.

Run [the product check](check_poisson_progressions.py) from the repository root

    python3 -B -O paper/directional/pairs/check_poisson_progressions.py

The computation uses $I_0=2$, $I_1=\pi/2$,
$I_r=rI_{r-2}/(r+1)$ and $K_r(2)=(r-8I_r/\pi)/(r-3)$.
At $r=21$ it gives the following finite main-term values.

| Effective primes | $\alpha$ | $\mu$ | $\nu_f$ | $\mu-\nu_f$ |
|---|---:|---:|---:|---:|
| All | 1 | 285988.604555 | 285982.663781 | 5.940774 |
| Odd | 1 | 285961.505605 | 285955.564537 | 5.941068 |
| $1\bmod4$ | 1/2 | 142732.345061 | 142726.400133 | 5.944928 |
| $3\bmod4$ | 1/2 | 143229.775289 | 143223.838274 | 5.937014 |
| $1\bmod3$ | 1/2 | 142731.059009 | 142725.115499 | 5.943510 |
| $1\bmod5$ | 1/4 | 71367.329388 | 71361.383934 | 5.945454 |
| $X^3-2$ has no root | 1/3 | 95334.920607 | 95328.981710 | 5.938898 |

The leading expression in (3) is $6.229188$ at this order. The
discrepancy is visible even though the numerical enclosures for the
centers have width below $10^{-32}$. The script checks finite products
and the kernel. The moment estimates and their extension here are paper
arguments.
