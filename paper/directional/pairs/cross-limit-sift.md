# A bounded second moment at fixed rounding width

Use the [rough pair test](cross-rough-sieve.md), with $X=2P$,
$L=\log X$, $N=\lfloor P^{.029}\rfloor$ and
$\delta=.849L/N$ the **actual** width in $\log v$.
Take [the prime rows](cross-quartic.md) with $P^-(q)>P^{.03}$
and total number $R^{1+o(1)}$. Partition $[.075L,.924L]$ into
$N$ equal bins $I_i$, assigning endpoints consistently. For the
odd [prime columns](cross-weighted-prime.md) set
$$
 x_i=\sum_{\substack{\log v\in I_i\\P^-(v)\ge X^{.075}}}d_v .
$$
In particular the prime column $v=1$ is excluded.
Keep $H=R^{1.999}$, $R=P^{1/8}$, and replace only the rounding
condition by $\|2j/r-1/2\|\le\omega$, where
$R^{-.001}\le\omega\le1/10$. Recompute $M_r,\mathcal M,x_i$ at
this width. Uniformly,
$$
                 N\sum_i x_i^2\ll 1/\omega .                    \tag{1}
$$
This includes all pairs, even the bad ones. At fixed width the
bound is independent of $P$, but its constant does not settle the
prime test. In [the limit of shrinking widths](cross-cm-width.md), the factor
$1/\omega$ remains. For the original width (1) gives $O(P^{.000125})$.

## 1. Two elementary sieve factors

Write $S(n)=\sum_{d\mid n}c_d$ for the
[nonnegative Selberg square](cross-weighted-prime.md#2-an-explicit-weight-and-its-harmonic-mass)
at cutoff $P^{.00005}$. Then $|c_d|\le\tau(d)^2$, the support
is odd $d\le P^{.0001}$, and $\sum c_d/d\ll1/L$. In particular
$S=1$ on both factors $u=p,v$ of every tested entry, and on
$n=uv$. For intervals of length $A$,
$$
                \sum_{n\text{ in interval}} S(n)
                    \ll A/L+P^{.0001+o(1)}.                    \tag{2}
$$

We have $M_r\asymp\omega H^2$ by complete periods. For odd $m$
coprime to $q=q(r)$, the [individual divisor estimate](high-count.md)
gives $\sum_{m\mid n}A_{r,n}=M_r/m+O(P^{o(1)}\sqrt H)$ uniformly
in $\omega$: the Fourier coefficient sum for any rounding arc
is $O(\log r)$. Applying this to $S(n)$ on all inputs gives
$\sum_i x_i\ll1$. Indeed $P^-(q)>P^{.03}$, so every sieve divisor
is coprime to $q$. The error $P^{.0001+o(1)}\sqrt H$ is negligible
compared with $M_r/L$, and the logarithms at each $n$ sum to at
most $L$.

## 2. The two ends

When $m=\min(u,v)\le P^{.374}$ separate the two orientations.
In a row and a dyadic block $m\asymp M$, each bin restricts $m$
to an interval of length $O(M\delta)$, with bounded overlap
over bins. Indeed the relative row width is $O(P^{-.250125})$.
Retain only rough $m$ coprime to $q$, numbering $O(M\delta/L)$
per bin by (2), since $M\gg P^{.075}$. At fixed $m$ majorize
the other factor by $S$ and use positivity to extend to the full
row without its unit restriction. The individual estimate gives
$$
 \sum_{m\mid n} A_{r,n}S(n/m)
   \ll M_r/(mL)+P^{.0001+o(1)}\sqrt H\ll M_r/(mL)
$$
since $.374+.0001+.1249375<.499625$. Thus after multiplying by $L$
and dividing by $M_r$ the bound is $O(\delta/L)$ per bin.
Only boundedly many dyadic blocks meet a bin in one row.

## 3. The middle and its zero frequency

Here $P^{.374}\ll v\asymp V\ll P^{.626}$. Assign each bin to
the dyadic scale $V$ of its left endpoint. Use the positive
smooth majorant of [the between-row Poisson estimate](cross-upper-poisson.md),
with its unit condition on $j$, and insert $S(u)S(v)$ before
dropping primality and roughness. Use $L$ in place of $\log p$.
For $d\mid u$, $e\mid v$ put $C=de\le P^{.0002}$. All such
divisors on the sieve support are coprime to every $q$ by roughness.
Poisson in $u/d$ with $v$ fixed gives at frequency zero
$H\widehat W(0)/(dv)$ for $(v,q)=1$, times the bin cutoff
and the smooth $j$ weight. Sum over $d$ first, drop the unit
restriction on $v$ by positivity of $S(v)$, and bound the remaining
$v$ sum by (2) with length $O(V\delta)$.
Thus the zero frequency costs $O(H^2\delta/L^2)$ per row and bin,
before multiplying by $L$. After normalization this gives
$O(\delta/(\omega L))$ per bin.

For clarity, we verify the uniformity of the nonzero-mode saving
under these two sieve insertions. Use $Q=P^{1/2}$, $T=Q/H$.
With $h\ne0$, Poisson in $v/e$ now gives
$$
 \frac{H}{C\sqrt q}\sum_{h\ne0,k} I_i(h,k)
    \sum_{(j,q)=1} W_0(j/H)\mathrm{Kl}_q(-4h\bar C j^2,k),
$$
$$
 I_i(h,k)=\int F_i(w)\widehat W(hH/(dVw))
   e\left(-\frac{3hq}{dVw}-\frac{kVw}{e q}\right)\frac{dw}{w}.
$$
Here $e(\cdot)$ denotes the additive exponential. The $k=0$
Ramanujan estimate saves $V/(eHq)\ll P^{-.123875}$ compared
with $H^2\delta$ per row and bin. For $hk\ne0$ take scale
$U\asymp\max(|h|Q/(dV),|k|V/(eQ))\ll TP^\epsilon$ up to
negligible tails as in the [two-factor calculation](cross-ratio-poisson.md).
Write $g=(h,k,q)$. There are $O(CU^2/g^2)$ pairs for fixed $g$,
and $U\gg C^{-1/2}$ on nonempty blocks.

For $U<\delta^{-2}P^{.001}$ use $|I_i|\ll\delta$ and (3) of
that calculation with $H$ replacing $J_0$, period $q/g$ and
argument $(hk/g^2)\bar C$. Multiplication by $\bar C$ permutes
each full period. As there, the squared bin norm per row is
$$
 \ll P^{o(1)}\delta H^3 \frac{U^2}{Cg^2}
   (1+CU^2/(Qg))(1+Hg/Q).
$$
Here $U^2\ll P^{.118}$ since $\delta=.849L/N$.
Above the split, stationary phase retains
$O(\delta CU^2/g^2+\sqrt C U/g)$ pairs per bin (fix the shorter
coordinate first) and $|I_i|\ll U^{-1/2}$ with bounded bin
multiplicity. The same Cauchy estimate is then
$$
 \ll P^{o(1)} H^3
     \left(\frac{\delta U}{Cg^2}+\frac1{C^{3/2}g}\right)
     (1+CU^2/(Qg))(1+Hg/Q).
$$
For $g>1$ we have $g>P^{.03}$, so this also saves a power
relative to $\delta(\omega H^2)^2$.

For $g=1$ above the split use (3) of the
[Jacobi measure argument](cross-upper-poisson.md).
In its Gauss completion change $a$ to $Ca$, absorbing
$\chi_q(C)$ into the row coefficient. The new frequency is
$16hk+C\ell^2$. Use smoothing length $CT^2P^{4\epsilon}$ and
replace $\ell^2$ by $C\ell^2$ in the polynomial $K$.
Its fourth moment is unchanged. The measure bounds there
still apply (the Burgess length only decreases), so its (3)
costs at most an additional factor $C^2$ in the squared norm.
The nonunit Parseval error also fits this bound.
Stationarity now occurs at $v=q\sqrt{3he/(kd)}$, so the same
bounded block multiplicity holds, with identical variation
estimates after $w=qx/V$. There are $O(CU^2)$ compatible
frequency and block choices per bin. Thus the final squared
bound there acquires only the factor $C^{-2}C^2 C=C$:
$$
 \ll\delta C P^{-.014+O(\epsilon)+o(1)}
$$
after division by $\mathcal M^2$, using
$\omega H\gg P^{.24975}$. The same dyadic prefix argument
handles the restriction $g=1$. Summing the $d,e$ terms costs
at most $P^{.0004+o(1)}$ in squared norm by the triangle inequality.
Together the nonzero modes have squared error $O(\delta P^{-.006})$,
including logarithms, for sufficiently small fixed $\epsilon$.

Finally we have $x_i\ll\delta/(\omega L)+E_i$ with
$\sum E_i^2\ll\delta P^{-c}$ for some $c>0$.
Multiply by $x_i$, sum, use $\sum_i x_i\ll1$ and absorb the
Cauchy error. Since $N\delta=.849L$, this proves (1).

## 4. Coprime selections in many bins simultaneously

These conclusions are unconditional and uniform over the widths
above. Let $G$ be $N$ times the sum of products over ordered
[good pairs in the same bin](cross-rough-sieve.md#a-test-with-four-pairwise-coprime-integers).
Then for all sufficiently large $P$, with a constant $K>0$
independent of the width,
$$
                 18.4<G\le N\sum_i x_i^2\le K/\omega .          \tag{3}
$$
In particular at any fixed positive width the good-pair sum with
this normalization has order one.

Here is the lower bound. The [direct lower sieve](cross-cm-rough.md)
and [width uniformity](cross-cm-width.md#2-uniformity-of-the-prime-test)
give $\sum_i x_i+d_1\ge14.9305-o(1)$. An upper linear sieve
on the same integers with threshold $X^{.188}$ and level
$X^{.376}$ has parameter two. Since $F(2)=e^\gamma$, multiplying
by the upper weight $\log X$ on primes gives
$d_1\le 4/.376+o(1)<10.64$. Hence $\sum_i x_i>4.29$.
Cauchy and the normalized bad-pair cost $P^{-.001+o(1)}$
give (3), since $4.29^2=18.4041$.

Call a bin heavy if $x_i>2/N$. All other bins together have mass
at most two. The heavy bins therefore carry more than $2.29$,
so their number exceeds $4\omega N/K$ by Cauchy and (3).
One can select at least $P^{.001-o(1)}$ entries in **each**
heavy bin and at least $P^{.03-o(1)}$ in total, with all row
moduli and input integers pairwise coprime across the entire
selection. In particular the rows are distinct. Here the entries
have composite inputs $n=pv$, with $p$ a prime label.

Indeed let $\beta=P^{-.03+o(1)}$ be a uniform upper bound on
the mass of all bad partners of one entry, including itself,
over all bins. This is the per-entry bound in the proof of the
[positive pair test](cross-rough-sieve.md#a-test-with-four-pairwise-coprime-integers).
In each heavy bin use $k_i=\lfloor x_i/(16\beta)\rfloor$ independent
draws with probabilities $t_e/x_i$, independent also across bins.
Each $k_i$ has the required lower bound and their sum is at least
$2.29/(16\beta)-N$. For a given draw, conditional on any value $e$
of that draw, the sum of its collision probabilities against all
the other draws is at most
$$
         \sum_i\frac{k_i}{x_i}
              \sum_{\substack{e'\text{ in bin }i\\(e,e')\text{ bad}}}t_{e'}
               \le 1/16 ,
$$
summing only over heavy bins. This also bounds the sum of the
unconditional collision probabilities at each draw.

For completeness, let $Z(S)$ be the probability of no collision
among a subset $S$ of draws, and let $p_{ij}$ be the probability
of a bad pair of draws $i,j$. Given $i\in S$, put $A=S\setminus\{i\}$.
By independence on disjoint sets of draws and the union bound,
$$
 Z(S)\ge Z(A)-\sum_{j\in A}p_{ij}Z(A\setminus\{j\}).
$$
Induction starting at $Z(\varnothing)=1$ gives
$Z(S)\ge Z(A)/2>0$, since $Z(A\setminus\{j\})\le 2Z(A)$ and
$\sum_{j\in A}p_{ij}\le1/16$. Thus some selection works.
This is the elementary local lemma argument for this setting.
Compare [Zhao, Corollary 6.1.10](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=87).
The abundance of these selections provides no upper bound near the
[prime threshold](cross-cm-width.md#3-an-explicit-conditional-implication).

[CrossClique.lean](../../../lean/GrossCrossings/Directional/CrossClique.lean)
proves the one-bin greedy selection and the strong induction
`local_positive` for the displayed recurrence. The independent
sampling model and the derivation of the recurrence are paper
arguments. [CrossWidth.lean](../../../lean/GrossCrossings/Directional/CrossWidth.lean)
checks the lower margin and how many bins are heavy.
