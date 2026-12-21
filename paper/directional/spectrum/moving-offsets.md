# The five offset laws with a moving prime parameter

Choose any row of the [offset theorem](atom-offsets.md) with $x>20$.
Keep its notation $q,x,s=t_x,c$ and let $\mathcal T_q$ be its set of
positive integers $T$. Thus $s=1/6+1/(6x)$ and
$K_q=\#\mathcal T_q$ is $(q-1)/2$ except at $x=7q/25$, where it is
$3(q-1)/2$. Write $\mu_s$ for the [mass of the atom](tail.md)
and $G_c$ for the distribution function of $H^2/c$ in the second
limit of the offset theorem.

**Theorem.** Fix $C>0$. Allow the row and $q$ to depend on $X$, subject
to either of the following bounds.

* Unconditionally, take $q\le C\log\log X$.
* Assuming GRH for all Dirichlet $L$-functions, including RH for
  $\zeta$, take $q\le C\log X$.

Let $\mathcal W_X(s)$ consist of the primes $p\in[X,2X]$ at which
$s$ wins in the [finite score test](proof.md), with cutoff
$R=\lfloor36x\rfloor$. Put $I_X=\int_X^{2X}dy/\log y$. Uniformly in
these choices and in every $t\in\mathcal T_q$,

$$
\begin{aligned}
\#\mathcal W_X(s)&=(1+O(\epsilon_X))\,\mu_s I_X,\\
\#\left\{p\in\mathcal W_X(s):
 \frac{B(p)-sp}{q}=\frac{t^2}{cq^2}\right\}
  &=(1+O(\epsilon_X))\,\frac{\mu_s I_X}{K_q}.
\end{aligned}
$$

In the first range one may take $\epsilon_X=(\log X)^{-A}$ for
any fixed $A>0$, with an ineffective implied constant depending on
$A,C$. In the second one may take $\epsilon_X=X^{-1/2+o_C(1)}$.
Even the smaller main term is $X^{1-o_C(1)}$.

For all sufficiently large $X$, membership in $\mathcal W_X(s)$ among
these primes is equivalent to the observable condition

$$
\left|\frac{B(p)}p-s\right|<\frac1{5D^2},
\qquad D=36\lceil x\rceil.
$$

Consequently the two successive limits of the offset theorem can be
taken together. For a uniform prime in $\mathcal W_X(s)$,

$$
\sup_{z\in\mathbb R}
\left|\Pr\left(\frac{B(p)-sp}{q}\le z\right)-G_c(z)\right|
\ll_C \frac1q.
$$

In particular this gives convergence whenever $q=q(X)\to\infty$ in
one row. The discrete law itself is approximated in total variation
with error $O(\epsilon_X)$, including when $q$ stays bounded.

## 1. Separating the scores uniformly

We prove the observable criterion and the exact offset formula for
$p\ge(D+1)^4$. This suffices throughout both ranges. Set $n=\lceil x\rceil$.
The [fixed-axis test](proof.md) applies at this prime for all $d\le D$.
As in the [uniform residue criterion](windows.md), a classification
of scores proved using arbitrarily large primes in a fixed residue
class is a statement about the profiles in that class. These profiles
already give the first excess at $p\ge\max(4096,d^3)$. For the
classification of tied directions one keeps the left block and the
two profiles fixed while taking those auxiliary primes.

For $R<d\le D$ every score is at most $1/6+6/d<s$ by the
large-axis classification. For any $d\le D$, a direction with excess
by $d$ has ratio at most $D/p$. Every other direction has score
$s'=4m/d$ and actual ratio in

$$
\left[s',s'+\frac{D^2}{32p}\right)
 \subseteq \left[s',s'+\frac1{32D^2}\right).
$$

Write $x=a q/b$ in lowest terms, so $b\le25$. Whenever $s'\ne s$,

$$
|s'-s|\ge\frac1{6a q d}\ge\frac6{25D^2}
$$

since $a q=bx\le25n$. Even after the correction the gap is greater
than $1/(5D^2)$ because $6/25-1/32>1/5$.

For $d>D$ the [uniform truncation](proof.md) gives an upper bound
$1/6+6/d+d/p$ with $27d^3\le256p^2$. Since $s\ge1/6+6/D$,
the gap below $s$ is at least

$$
\begin{cases}
6/(D(D+1))-2D/(D+1)^4,&D<d\le2D,\\
3/D-(256/27)^{1/3}(D+1)^{-4/3},&d>2D.
\end{cases}
$$

Both exceed $1/(5D^2)$ since $D\ge756$. Thus a score above $s$
puts the maximum above the window, and absence of any score at least
$s$ puts it below the window. When $s$ wins, the maximum is taken
over the directions tying there.

The [classification and realization of ties](atom-offsets.md) now
give $B(p)=sp+T^2/(cq)$ at the actual prime. Indeed the short-axis
arguments concern the profiles, and for each surviving block
$d=cq\ge164$ the basis and second completion estimates already hold
at $p\ge d^2$. In particular the centered second norm divided by $p$
is at most $(24+1/4)/d<1/6$, and the third is below $p$. This
justifies the formula without any additional threshold depending on
individual residue classes.

## 2. Counting the conditions for one slope and one offset

Write $e_\ell=(-6p/\ell)$ and $J=\{5,7,11,31,59,79\}$. For a choice
$\sigma=e_7\in\{-1,+1\}$ let $A_\sigma$ consist of the primes in the
four classes below, with **strict** upper cutoffs.

| Class modulo 24 | 13 | 17 | 19 | 23 |
|---|---:|---:|---:|---:|
| $\sigma=-1$ | $3x$ | $x$ | $5x$ | $25x$ |
| $\sigma=+1$ | $3x$ | $25x/7$ | $5x$ | $25x$ |

Keep a branch precisely when the cutoff in the class of $q$ equals
$q$. Thus $x=q$ keeps only the negative branch, $x=7q/25$ only the
positive one, and all other rows keep both. By the
[tail criterion and its endpoint rule](tail.md), winning is exactly
the disjoint union over the kept branches of the conditions

$$
p\equiv1\pmod{24},\qquad e_7=\sigma,\qquad
e_\ell=+1\ \ (\ell\in J\setminus\{7\}),\qquad
e_\ell=-1\ \ (\ell\in A_\sigma),\qquad e_q=+1.
$$

Indeed the strict cutoffs exclude every larger score. Passing to
inclusive cutoffs excludes the score $s$ itself, and the only new
prime in a kept branch is $q$. The five thresholds do not coincide.
In a discarded branch no cutoff changes at this point.

The sets $J,A_\sigma,\{q\}$ are pairwise disjoint in a kept branch.
By CRT its conditions define one coset of index $h_\sigma$ among
the units modulo $Q_\sigma$, where

$$
 Q_\sigma=24q\prod_{\ell\in J\cup A_\sigma}\ell,\qquad
 h_\sigma=2^{10+\# A_\sigma},\qquad
 \mu_s=\sum_{\sigma\ {\rm kept}}h_\sigma^{-1}.
$$

Fixing $T=t$ gives a single smaller coset of index $h_\sigma K_q$.
In fact the [centered-root bijections](atom-offsets.md) show that
$t$ fixes exactly one of the $(q-1)/2$ allowed residues of $p$
modulo $q$. When $c=7$ it also fixes exactly one of the three allowed
residues modulo 7. In this case every pair of residues gives a distinct
$t$. In all other cases the residue modulo $q$ alone determines $t$.
Thus the index gain is the same for every value in the row.

All variable primes are at most $25q$. The elementary Chebyshev bounds
therefore give, uniformly,

$$
 \log Q_\sigma\ll q,\qquad
 \log(h_\sigma K_q)\ll q/\log q.
$$

In both ranges $q/\log q=o_C(\log X)$ uniformly, so even a single
kept branch gives, for some absolute $B>0$,

$$
 \frac{\mu_s I_X}{K_q}
 \ge\frac{I_X}{h_\sigma K_q}
 \ge\frac{X}{\log(2X)}\exp(-Bq/\log q)
 =X^{1-o_C(1)}.
$$

## 3. Counting primes uniformly

Write $Q=Q_\sigma$ and take $h=h_\sigma$ or $h=h_\sigma K_q$.
We count a single coset of this index. Every prime in the interval
is coprime to $Q$ once $X$ is large, since all prime factors of
$Q$ are bounded by $25q$.

In the unconditional range $Q\le(\log X)^F$ for some fixed $F=F(C)$.
By [Siegel–Walfisz in prime-counting form, (11.37)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=25),
each reduced class contributes $I_X/\varphi(Q)$ with error
$O_{F,G}(X(\log X)^{-G})$ for any fixed $G$. Sum over $\varphi(Q)/h$
classes and take $G>A+F+1$. The result is $I_X/h$ with relative
error $O_{A,C}((\log X)^{-A})$.

In the GRH range $\log Q\ll_C\log X$, allowing $Q>X$.
For all Dirichlet characters modulo $Q$ and $X\le y\le2X$, use

$$
 \sum_{m\le y}\Lambda(m)\chi(m)
 =\mathbf1_{\chi\ {\rm principal}}y+
 O(\sqrt X\log^2(XQ)).
$$

The [contour proof of (P)](half-planes.md#uniform-character-estimate)
with $\theta=1/2$ applies also to complex characters. Full GRH puts
every nontrivial zero of each primitive inducer on the critical line. The local
zero count and logarithmic derivative estimates there hold for
primitive Dirichlet characters of either kind. One avoids the zero
ordinates at both heights $T$ and $-T$ separately, without assuming
symmetry about the real axis. The residue sum is bounded in absolute
value and induction omits at most $\omega(Q)\log(2X)$ in prime powers.
Specifying a residue modulo $q$ can introduce nonreal characters,
which explains the hypothesis used here.

By orthogonality the coset indicator is a sum of $h$ characters with
coefficients of absolute value $1/h$. Its absolute coefficient sum is
one. Removing higher prime powers and using partial summation gives

$$
 \frac{I_X}{h}+O(\sqrt X\log^2(XQ)).
$$

The relative error is $O_C(hX^{-1/2}\log^3 X)=X^{-1/2+o_C(1)}$.
In both arguments an endpoint prime costs at most one.

Summing the kept branches proves both counts. Dividing gives
$(1+O(\epsilon_X))/K_q$ for each conditional probability. Summing
the absolute discrepancies gives the total variation bound. The
[second limit of the offset theorem](atom-offsets.md) contributes
$O(1/q)$ to the distribution function error, and $\epsilon_X\ll_C1/q$
in both ranges by taking $A=1$ in the first. This proves the
simultaneous limit.
