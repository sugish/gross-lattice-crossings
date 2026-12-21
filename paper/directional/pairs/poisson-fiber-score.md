# Two centers for the vertical-fiber contribution

For an excess of order one, the prime list starting with 2 and the
list starting with 3 give different centers. The separation grows
linearly with the moment order. Its fractional part has a uniform
limiting distribution even though we do not know the distribution
of either center separately.

## 1. The finite scores

We use the [fiber law](poisson-fiber-law.md) for the full Haar model
and the unit disk test $Z\le1$. Let $Y$ count the labels passing the
test. Keep the input and common-shift hypotheses of that law. In
particular the $N_i\ge3$ are pairwise coprime. Write
$$
 M=2^{m-1},\qquad w=2^{r-1},\qquad L=\log m,\quad \ell=\log L,
 \qquad d_m=\frac{w}{mL}.
$$
We consider integer pairs with $m\to\infty$ and $d_m\to d_*$, where
$f(d)=(1+d)\log(1+d)-d\log d$ and $f(d_*)=\log2$. Thus $r>3$
eventually. The only moment input needed here is
$$
 \mathbb E(Y)_r=1+\frac{r}{(r-3)\zeta(2)}\frac{P}{M}+O(e^{-cm}),
 \qquad
 P=\prod_{i=1}^m\left(1+\frac{w-1}{\psi(n_i)}\right),\quad
 n_i=\frac{N_i}{\gcd(2,N_i)},\quad
 \psi(n)=n\prod_{p\mid n}(1+1/p).                            \tag{1}
$$
Here $c>0$ and $\zeta(2)=\pi^2/6$. All statements about the moments
below use (1). The arithmetic of the scores is independent of it.

Write $p_i$ for the $i$th prime, with $p_1=2$. For $m\ge2$ consider
the two lists
$$
 U=(4,3,5,\ldots,p_m),\qquad O=(3,5,\ldots,p_{m+1}).
$$
Equivalently $U$ consists of 4 and the primes $p_2,\dots,p_m$.
They maximize $P$ among all inputs and among odd inputs, respectively.
Indeed every $n_i\ge2$, their least prime factors are distinct, and
for the least prime factor $q$ of $n$ one has $\psi(n)\ge q+1$
with equality only at $n=q$. Ordering those primes proves both
claims since $w>1$. Equality forces precisely the indicated lists
up to permutation. In the first case $n=2$ forces $N=4$, so every
other order is odd. This comparison is exact for the main terms
of (1).

For $A=U,O$ put $e_U=0$, $e_O=1$ and set
$$
 P_A=\prod_{i=1}^m\frac{p_{i+e_A}+w}{p_{i+e_A}+1},\qquad
 T_A(m,r)=\log\left(\frac{r}{(r-3)\zeta(2)}\frac{P_A}{M}\right).
$$
We center at $T_A=0$, corresponding to a main term of **two**
for the factorial moment. These are scores for the excess over one.

## 2. Relation to the prime sum

Use the [prime sum and expansions (I), (XI), (XII)](poisson-inner-window.md#8-approaching-the-critical-ratio)
with $S=\sum_{i\le m}\log(1+w/p_i)-m\log2$. Then
$$
 \begin{aligned}
 T_U &= S-\ell+\log C_U+o(1), & C_U&=2e^{-\gamma},\\
 T_O &= S-L-2\ell+\log C_O+o(1), & C_O&=6e^{-\gamma}(1+d_*)/d_* .
 \end{aligned}                                                \tag{2}
$$
Here $\gamma$ denotes Euler's constant. Indeed
$$
 \frac{P_U}{M}=2e^S\prod_{p\le p_m}(1+1/p)^{-1},\qquad
 \frac{P_O}{P_U}=\frac{3}{2+w}\frac{p_{m+1}+w}{p_{m+1}+1}.
$$
By [Mertens' product theorem](https://doi.org/10.1515/crll.1874.78.46)
(also [Garcia and Lee, p. 1](https://arxiv.org/pdf/2007.10313#page=1)),
the product of $(1-1/p)$ up to $p_m$ is asymptotic to
$e^{-\gamma}/\log p_m$. Dividing by the product of $(1-1/p^2)$
gives $\zeta(2)e^{-\gamma}/L$ asymptotically. The second ratio
is asymptotic to $3(1+d_*)/(d_*mL)$. This proves (2).

Since $S=o(m)$, both scores are $o(m)$ and the error in (1) is
negligible compared with either excess. In the two families
$$
                 \mathbb E_A(Y)_r-1\sim e^{T_A}.               \tag{3}
$$
In particular, **bounded $S$ gives convergence to one uniformly
over every input list**, by (1) and maximality of $P_U$. For bounded
$S$ the excesses in $U$ and $O$ are asymptotic to $C_U e^S/L$ and
$C_O e^S/(mL^2)$, respectively. More generally, the excess for $U$
has limit $C_U e^z$ if $S-\ell\to z\in\mathbb R$, and the one for
$O$ has limit $C_O e^z$ if $S-L-2\ell\to z$. The values zero and
infinity correspond to shifts tending to minus and plus infinity.

## 3. The integer transition

Hold $r$ fixed and large, viewing both scores as functions of
integer $m\ge1$. Extend $U$ at $m=1$ by the single order 4. Each
score starts positive and its increments
$$
 T_A(m+1,r)-T_A(m,r)
 =\log\frac{p_{m+1+e_A}+w}{2(p_{m+1+e_A}+1)}
$$
are decreasing to $-\log2$. Hence its piecewise linear interpolation
has a unique zero $\mu_A(r)$. The first nonpositive index is exactly
$\lceil\mu_A\rceil$.

Write $m_0$ for the first positive integer with $S(m_0,r)\le0$,
as in [the inner-window note](poisson-inner-window.md#8-approaching-the-critical-ratio).
Use $L_0=\log m_0$, $\ell_0=\log L_0$, $S_0=S(m_0,r)$, and
$$
 \theta=d_* f'(d_*)=\log2-\log(1+d_*),\qquad
 h=-\frac{B_1(d_*)}{f'(d_*)}<0,\qquad
 B_1(d)=\int_0^1\frac d{x+d}\log(1/x)\,dx .
$$
Define the corrected step size
$$
               \kappa_0=\theta-\frac{h}{(1+d_*)L_0}.
$$
Then as $r\to\infty$ through the positive integers,
$$
 \begin{aligned}
 m_0-\mu_U&=\frac{\ell_0-\log C_U-S_0}{\kappa_0}+o(1),\\
 m_0-\mu_O&=\frac{L_0+2\ell_0-\log C_O-S_0}{\kappa_0}+o(1).
 \end{aligned}                                                \tag{4}
$$
The correction to $\theta$ affects the constant term in the second
line.

**Proof.** We have $-\log2<S_0\le0$ and $w/(m_0L_0)\to d_*$ by
the crossing argument for $S$. Write $b_*=1+B_1(d_*)/\theta$.
Bracketing by the two fixed values $-b_*\pm1$ of
$L_0\log(w/(m_0L_0d_*))-\ell_0$ in (XII) first places this
parameter in a bounded interval. The comparison varies only the
real argument $w$ of $S$. Applying (XII) there gives
$$
 \frac{w}{m_0 L_0}
 =d_*\left(1+\frac{\ell_0-b_*}{L_0}\right)
  +O(\ell_0^2/L_0^2).
$$
For any fixed $C>0$, uniformly for $|i-m_0|\le C L_0$,
[Cipolla's expansion in Axler, (1.2)](https://arxiv.org/pdf/1706.03651#page=1)
gives
$$
 \frac{p_i}{m_0 L_0}
 =1+\frac{\ell_0-1}{L_0}+O(\ell_0/L_0^2).
$$
Indeed $i/m_0=1+O_C(L_0/m_0)$, negligible at this precision.
Thus $w/p_i=d_*+h/L_0+O_C(\ell_0^2/L_0^2)$ since
$d_*(1-b_*)=h$. A single increment of $S$ in this range equals
$$
 \log(1+w/p_i)-\log2=-\kappa_0+O_C(\ell_0^2/L_0^2).
$$
Summing at most $C L_0$ steps costs $O_C(\ell_0^2/L_0)=o(1)$.
Consequently at $m=m_0-t$, uniformly for $|t|\le C L_0$,
$$
 \begin{aligned}
 T_U&=S_0+\kappa_0 t-\ell_0+\log C_U+o(1),\\
 T_O&=S_0+\kappa_0 t-L_0-2\ell_0+\log C_O+o(1).
 \end{aligned}                                                \tag{5}
$$
Here (2) holds uniformly because all the ratios in the range tend
uniformly to $d_*$. Linear interpolation preserves the error bounds.
Taking $C>2/\theta$ brackets both zeros, proving (4).

**Rounding.** For integer $m$ with $m-\mu_A=o(m_0)$ the single
step of $T_A$ tends uniformly to $-\theta$ on the intervening
indices. In particular, for bounded $m-\mu_A$,
$$
            \mathbb E_A(Y)_r=1+\exp(-\theta(m-\mu_A))+o(1).
                                                                    \tag{6}
$$
If $m-\mu_A$ tends to plus or minus infinity in this regime,
the moment tends to one or infinity, respectively. For a fixed
integer $j$, take $m=\lceil\mu_A\rceil+j$. On any subsequence
where $\lceil\mu_A\rceil-\mu_A\to\tau\in[0,1]$, the limit is
$1+\exp(-\theta(j+\tau))$. Equation (4) alone cannot determine
the integer crossing if the approximation approaches an integer.

## 4. The relative phase of the centers

The difference of the **real** centers is uniformly distributed
modulo one as $r$ runs through the integers. In fact,
$$
 \mu_U-\mu_O=
 \frac{(r-1)\log2-\log(3(1+d_*))}{\theta}
 +\frac{h}{(1+d_*)\theta^2}+o(1).                              \tag{7}
$$
Subtract (4) and use $C_O/C_U=3(1+d_*)/d_*$ and
$L_0+\ell_0=(r-1)\log2-\log d_*+o(1)$. Expanding
$1/\kappa_0=1/\theta+h/((1+d_*)\theta^2 L_0)+O(L_0^{-2})$
gives (7).

The slope $\log2/\theta$ is irrational. Otherwise
$v=1-\theta/\log2\in\mathbb Q\cap(0,1)$ and $1+d_*=2^v$,
so $d_*$ is algebraic irrational by unique factorization. But
$$
              \frac{1+d_*}{d_*}=2^{(1-v)/d_*}
$$
would then be transcendental by the
[Gelfond–Schneider theorem](https://arxiv.org/pdf/2603.24823#page=2),
a contradiction. For any nonzero integer frequency the exponential
averages of the affine expression in (7) tend to zero by the
geometric sum formula. An $o(1)$ perturbation leaves these limits
unchanged. Uniform approximation of continuous periodic functions
by trigonometric polynomials proves the assertion. This argument
makes no distributional assumption on either individual phase.

## 5. After rounding

For each integer $r$ evaluate the two moment excesses
$E_A(r)=\mathbb E_A(Y)_r-1$ at their **own** integers
$m=\lceil\mu_A(r)\rceil$. Put $b_A(r)=\lceil\mu_A(r)\rceil-\mu_A(r)$.
The two excesses are eventually positive and
$E_A(r)=\exp(-\theta b_A(r))+o(1)$ by (6).

**Corollary.** The set of subsequential limits of $E_U(r)/E_O(r)$
contains a nondegenerate interval. At least one of the two individual
excess sequences has a limit set of upper box dimension at least $1/2$.

Indeed the compact set $K\subset[-1,1]$ of subsequential limits of
$b_U-b_O$ projects onto the whole circle modulo one, by §4 and
compactness. The two closed sets $K\cap[0,1]$ and
$1+(K\cap[-1,0])$ cover $[0,1]$ (first check the open interval).
One of them contains an interval. Taking $\exp(-\theta K)$ gives
the assertion about the ratio.

For the dimension statement let $N_A(\epsilon)$ be the number of
intervals of length $\epsilon$ needed to cover the limit set of
$b_A$. Differences of the two covers give at most
$N_U(\epsilon)N_O(\epsilon)$ intervals of length $2\epsilon$
covering $K$, by taking simultaneous subsequences. Hence
$2\epsilon N_U(\epsilon)N_O(\epsilon)\ge1$. Taking upper limits
of the logarithms divided by $\log(1/\epsilon)$ proves the bound,
since $b\mapsto \exp(-\theta b)$ is bi-Lipschitz on $[0,1]$.
This reasoning gives no interval assertion for either excess alone.
