# A shared odd prime in the vertical coordinate

Two mechanisms give the leading probability that many independent sign
rows have the same vertical sum. All the shared vertical components may
vanish. Otherwise sufficiently many nonzero components spread the signs
almost uniformly over the residue field. We estimate the entire range
between these mechanisms.

The calculation concerns **equality of vertical coordinates**. It does
not give a disk moment, a Haar limit, or an extension of the analytic
estimates in the [coprime model](poisson-fiber-law.md).

## 1. Independent sign rows, with replacement

Let $\ell$ be an odd prime. Draw $h$ independent uniform nonzero vectors
in $\mathbb F_\ell^2$ **once**. Write $b_i$ for their vertical components.
Thus $\Pr(b_i=0)=1/(\ell+1)$, and conditional on $b_i\ne0$ the component
is uniform in $\mathbb F_\ell^\times$. Given these inputs put
$$
 p_v=2^{-h}\#\{\sigma\in\{-1,1\}^h:\ \sum_i \sigma_i b_i=v\},
 \qquad C_r(b)=\sum_{v\in\mathbb F_\ell}p_v^r,\qquad C=\mathbb E C_r(b).
$$
For $r\ge2$ this is the probability that **$r$ uniform rows sampled with
replacement** give one common value. A fixed additive offset cancels.
There is no identification of $v$ and $-v$ here.

**Proposition.** Put $A=(\ell+1)^{-h}$ and $B=\ell^{1-r}$. As $r\to\infty$,
uniformly for all $h\ge0$,
$$
                         C=(1+o(1))(A+B).                     \tag{1}
$$
For fixed $\ell$ the relative error is exponentially small in $r$.
The same asymptotic holds when $\ell$ varies with
$\ell^2\log\ell\log r=o(r)$. The two terms are equal at the real value
$h_*=(r-1)\log\ell/\log(\ell+1)$. At integer $h$ the ratio $A/B$ is
$(\ell+1)^{h_*-h}$, so rounding matters.

**Proof.** Jensen's inequality gives $C_r(b)\ge B$. If $t$ components
are nonzero, $t=0$ gives $C_r(b)=1$ and occurs with probability $A$.
Consequently $C\ge A+(1-A)B$. For $t\ge1$, conditioning on all signs
but one active sign gives $\max_v p_v\le1/2$ and $C_r(b)\le2^{1-r}$.

First take $h\le2r$. Let $\delta=\log(4/3)/\log(8\ell)$. Since
$\Pr(t=j)=A\binom hj\ell^j$, the contribution with $1\le t\le\delta r$
is at most
$$
 A\,2^{1-r}\sum_{j\le\delta r}\binom hj\ell^j
 \le A\,2^{1-r}(8\ell)^{\delta r}(1+1/8)^{2r}
 =2 A(27/32)^r .
$$
For $t>\delta r$, every nontrivial Fourier coefficient of the sign sum
is a product of cosines $\cos(2\pi a b_i/\ell)$ with $a\ne0$.
Each active factor has absolute value at most $\rho=\cos(\pi/\ell)$
because $\ell$ is odd. Fourier inversion gives
$$
 C_r(b)\le(\max_v p_v)^{r-1}
 \le B\big(1+(\ell-1)\rho^{\delta r}\big)^{r-1}.
$$
The last multiplier is $1+o(1)$ since
$\rho\le\exp(-\pi^2/(2\ell^2))$. For fixed $\ell$ its excess over one
decays exponentially. Together these estimates prove (1) for $h\le2r$.
Increasing $h$ convolves the mass function with another probability
measure. Convexity shows that its sum of $r$th powers cannot increase.
At $h=2r$ we have $A/B\le4^{-r}$, so the upper bound there and the
lower bound $B$ suffice for every $h\ge2r$. This proves the proposition.

## 2. Distinct labels and a pinned sign

Allow $f$ additional freely varying signs whose shared component is zero.
There are $N=2^{h+f}$ labels with counts $n_v=Np_v$. Given $b$, choose
$r\le N$ ordered **distinct** labels. With $(n)_r$ the falling factorial,
their collision probability satisfies
$$
 \left(1-\binom r2\frac{\ell}{N}\right) C_r(b)
 \ \le\ D_r(b)=\sum_v\frac{(n_v)_r}{(N)_r}\ \le\ C_r(b).       \tag{2}
$$
The upper bound follows term by term. In independent sampling, a specified
pair being identical and all $r$ vertical values agreeing has probability
$C_{r-1}(b)/N$, by merging that pair. Hölder gives
$C_{r-1}(b)\le\ell^{1/r} C_r(b)^{(r-1)/r}\le\ell C_r(b)$.
Subtract the union bound for repeats. Conditioning on distinctness
divides the remaining probability by a number at most one. This proves
(2), including the same lower bound for the **unconditional** probability
of both distinctness and collision. Near $h=h_*+O(1)$,
$r^2\ell/2^h=o(1)$ in the stated regimes, so (1) holds for
$D=\mathbb E D_r(b)$ as well.

A sign already fixed outside the $h$ shared inputs costs no shared
degree of freedom. If the pin is instead one of the $h$ inputs, use
$h-1$ in (1) and $N=2^{h-1+f}$ in (2). The pinned component becomes
a common offset. These statements use pins fixed independently of the
shared inputs. Fixing a representative under reversal does not by itself
justify merging opposite target values.

## 3. All vertical fibers in a product of levels

Take the first $m$ odd primes $p_i$ excluding $\ell$. On the torus take
independent uniform points of exact orders $\ell p_i$ for $i\in H$ and
$p_i$ otherwise, where $H$ is any deterministic subset. Each point of
order $\ell p_i$ decomposes by CRT into independent uniform nonzero
vectors at its two primes. A common translation killed by two does not
affect vertical equality up to sign.

Count ordered $r$-tuples of **distinct** labels modulo global reversal
whose vertical coordinates agree up to sign. Let $W_r$ be this count,
with $M=2^{m-1}$, $w=2^{r-1}$ and
$$
 P=\prod_{i=1}^m\frac{p_i+w}{p_i+1},\qquad
 q_i=\frac{w}{p_i+w},\qquad
 R_H=\prod_{i\in H}\left(1-\frac{\ell}{\ell+1}q_i\right).
$$
**Corollary.** For fixed $\ell$ and $w/(m\log m)\to d\in(0,\infty)$,
uniformly in $H$,
$$
                       \mathbb E W_r=(1+o(1))\,M P (R_H+B).     \tag{3}
$$

**Proof.** Let $J$ index the vanishing vertical components at the private
primes $p_i$, and set $j=|J|$, $h=|H\cap J|$. First suppose $j<m$.
By CRT the private vertical coordinates agree up to sign exactly when
all signs outside $J$ agree up to simultaneous reversal. Pin the first
such sign positive. The pinned vertical component is nonzero of odd
order, so opposite values cannot match after pinning. Each of the
$M/2^j$ external rows thus gives a block of $2^j$ labels in which equality
reduces to exact equality at $\ell$. Shared inputs outside $J$ give a
common offset in this block. The $h$ shared inputs in $J$ still have
their original independent law.

For each external row apply the unconditional version of (2) with
$N=2^j$. This also works for $N<r$ with zero distinct tuples, since
the lower factor is then nonpositive. The expected contribution of
all rows conditional on $J$ is
$$
 M w^j\left(C+O\left(\binom r2\ell\,2^{-j}\right)\right)
$$
with $C$ from (1) at $h=|H\cap J|$. The all-free case $j=m$ has no such
pin. Bound its count directly by $M^r\le M w^m$.

The indicators of $J$ are independent with probabilities $1/(p_i+1)$.
Weighting by $w^j/P$ makes them independent with probabilities $q_i$.
Under this law the mean of $(\ell+1)^{-h}$ is $R_H$, so the uniform
estimate (1) gives the claimed main term. After division by $MP$ the
errors from the all-free case and repeats are bounded by a constant times
$$
                  \prod_i q_i+\binom r2\ell\prod_i(1-q_i/2).
$$
By the prime number theorem, on $m/2\le i\le m$ the $q_i$ stay bounded
away from zero and one. Both errors are exponentially small in $m$,
whereas $B$ is only polynomially small since $r=O(\log m)$. This
establishes (3).

**Location matters.** If $H$ consists of the first $a=O(r)$ indices,
$R_H=(1+o(1))(\ell+1)^{-a}$ since
$\sum_{i\le a}(1-q_i)\le\sum_{i\le a}p_i/w=o(1)$. In contrast, if
the $a$ indices are the last ones, their $q_i$ tend uniformly to
$d/(1+d)$. For $a\ge1$,
$$
 \frac{\log R_H}{a}\longrightarrow
 \log\left(1-\frac{\ell d}{(\ell+1)(1+d)}\right).
$$
This gives a different leading location of the competition. The last
limit is logarithmic and alone gives no bounded-error location.

## 4. Exact finite sums and checks

The [checker](check_poisson_shared.py) starts with the count vector
$c=(1,0,\ldots,0)$. For a sequence of $t$ nonzero vertical inputs it
iterates $c'_v=c_{v-b}+c_{v+b}$ modulo $\ell$. Let $m_t(c)$ count the
sequences giving $c$. For each $t,c$ the number of input **vector** tuples is
$$
             \binom ht(\ell-1)^{h-t}\ell^t m_t(c).
$$
Divide by $(\ell^2-1)^h$ and sum the corresponding probabilities
$C_r(b),D_r(b)$ with $n_v=2^{h-t+f}c_v$. The two outside multiplicities
come from the horizontal choices at zero and nonzero vertical coordinates.

Run

~~~sh
python3 -B -O paper/directional/pairs/check_poisson_shared.py
~~~

The independent checks enumerate 15,008 vector tuples with both choices
of pin and 9,240 tuples of vertical residues for the CRT reduction,
including the all-free bound. For $f=0$ the output shows the normalized
remainder $[C-A-(1-A)B]/(A+B)$ and the relative loss from distinctness.

| $\ell$ | $r$ | $h$ | Remainder | $1-D/C$ |
|---:|---:|---:|---:|---:|
| 7 | 8 | 7 | 2.6921 | 0.46567 |
| 3 | 32 | 25 | $9.209\cdot10^{-7}$ | $1.909\cdot10^{-5}$ |
| 5 | 64 | 57 | $3.7044\cdot10^{-15}$ | $3.7829\cdot10^{-14}$ |

Small orders can have large corrections. The finite table checks the
formulas. The limiting claims rely on the proofs above.
