# The diagonal after restricting the primes to a residue class

Use the [weighted local test](delay-smoothing.md#1-a-weighted-local-test)
and the [large denominators](delay-prime-sieve.md#1-setup-and-reduction).
Write $L=\log P$, $B=\sqrt P$, $H=hB$, $Y=hP$, $R=P^{1/1000}$,
$Z=R^{1/10}$. We allow $h=P^{-1/6+o(1)}$, including
$h=\kappa P^{-1/6}$ for any fixed $\kappa>0$. There is no lower
bound on $h^3B$. For $3\le z\le L/200$ and a set $\mathcal E$
of at most one prime, let

$$
 W_z=\prod_{\substack{2<\ell\le z\\\ell\notin\mathcal E}}\ell
 \le P^{1/20000},\qquad
 \chi_\ell=\left(\frac{-a}{\ell}\right),\qquad
 V=\prod_{\ell\mid W_z}(1+\chi_\ell/\ell).
$$

Here $\ell$ denotes a prime and $a$ is **any** unit class modulo
$W_z$. The size condition holds in particular for $z\le\sqrt L$
for large $P$. Write $V_m=m/\varphi(m)$, so
$1/\log z\ll V_{W_z}^{-1}\le V\le V_{W_z}\ll\log z$ by Mertens'
estimate. The modulus $W_z$ is distinct from
the label $W$ of the candidate moduli $d\in\mathcal D$. For each
$d$, put $\delta=(d,W_z)$ and $d_0=d/\delta$. Then
$(d_0,W_z)=1$ since $W_z\mid D$ for large $P$ and every prime
dividing $D$ occurs in $d$ at most once.
Write $S_d$ for the weighted congruence count and $T_d$ for its
Fourier terms of reduced denominators $f\ge d/R^8$.

Let $\mathbb E$ denote the uniform average over a common period.
We construct a nonnegative sieve weight $\mathcal W$ equal to one
on primes above $Z$ such that, with $N=|\mathcal D|$,

$$
 \sum_{d\in\mathcal D}
 \mathbb E\!\left[\mathbf1_{n\equiv a\bmod W_z}
             \mathcal W(n)|T_d(n)|^2\right]
 \ll \frac{hN V}{\varphi(W_z)L}. \tag{1}
$$

All implied constants are absolute for a fixed test function.
After summing over an interval of length $Y$, the diagonal divided
by $Y/(\varphi(W_z)L)$ is $O(hNV)$. The square of the local main
term is of order $(hNV)^2$ on classes with typical residual factors.

## 1. A sieve coprime to the progression modulus

Use real Selberg weights supported on squarefree $e\le Z$ coprime
to $W_z$, specified by

$$
 G_z=\sum_{\substack{m\le Z\\(m,W_z)=1}}
      \frac{\mu^2(m)}{\varphi(m)},\qquad
 y_m=\sum_{m\mid e}\frac{\lambda_e}{e}
     =\frac{\mu(m)}{\varphi(m)G_z}
      \mathbf1_{m\le Z,\ (m,W_z)=1},\qquad
 \mathcal W(n)=\left(\sum_{e\mid n}\lambda_e\right)^2 .
$$

Möbius inversion gives $\lambda_1=1$ and
$|\lambda_e|\le e/\varphi(e)$. Splitting each squarefree $m$
according to $(m,W_z)$ gives

$$
 L\ll\sum_{m\le Z}\frac{\mu^2(m)}{\varphi(m)}
 \le G_z\sum_{b\mid W_z}\frac1{\varphi(b)}
 =V_{W_z}G_z.
$$

See [`sieveMass_le_coprime`](../../../lean/GrossCrossings/Directional/DelaySieveMass.lean)
for the finite inequality for squarefree $W_z$.

For any residue $a'\bmod d_0$,

$$
 \mathbb E[\mathcal W(n)\mid n\equiv a\bmod W_z,\ n\equiv a'\bmod d_0]
 \le V_{d_0}^4\tau((a',d_0))^2/G_z. \tag{2}
$$

Indeed the condition modulo $W_z$ is independent of all the
remaining divisibility tests by CRT. Apply the
[period argument](delay-prime-sieve.md#2-a-sieve-bound-on-each-period)
with $d_0$ in place of $d$. In detail, for $e=bs$ with
$b\mid(a',d_0)$, $(s,d_0)=1$, the conditional square for fixed
$b$ is

$$
 \sum_{(k,d_0)=1}\varphi(k)
 \left|b\sum_{c\mid d_0}\mu(c)y_{bkc}\right|^2 .
$$

The absolute value is bounded by $V_{d_0}^2/(\varphi(k)G_z)$
and vanishes unless $k$ is squarefree, $k\le Z$ and $(k,W_z)=1$.
Dropping $(k,d_0)=1$ in the resulting upper bound gives the sum
$G_z$ with weight $1/\varphi(k)$. Cauchy–Schwarz over $b$ proves (2).
[`sieve_conditional_bound`](../../../lean/GrossCrossings/Directional/DelaySieveBound.lean)
formalizes the estimate assuming the period identity displayed above.
The inversion defining the sieve weights and that period identity
are used on paper.

## 2. Counting collisions in the restricted period

Write $\mathbb E_z$ for the average conditional on
$n\equiv a\bmod W_z$. Each residue modulo $d_0$ has probability
$1/d_0$. Define

$$
 \nu(\delta)=\prod_{\ell\mid\delta}(1+\chi_\ell)
     =\#\{v\bmod\delta:v^2\equiv-4a\bmod\delta\}.
$$

This is the Chinese remainder theorem for odd squarefree
$\delta$. We claim

$$
 \mathbb E_z\left[\tau((n,d_0))^2 |T_d(n)|^2\right]
 \ll h\left(\nu(\delta)V_{d_0}^{31}+P^{-1/200}\right). \tag{3}
$$

For $S_d-T_d$
the unconditional mean square is
$\ll P^{o(1)}(h^2+h/R^8)$ by (6) in the
[smoothed proof](delay-smoothing.md#3-the-remaining-frequencies).
Restricting to the progression costs at most $\delta$ on a
$d$-periodic nonnegative function. This part therefore costs
$\ll\delta P^{o(1)}(h^2+h/R^8)\ll hP^{-1/200}$ even with the
divisor weight. This error is retained also when $\nu(\delta)=0$.

For $S_d$, a contributing pair $v,v'$ satisfies

$$
 v^2\equiv {v'}^2\equiv-4a\bmod\delta,\qquad
 d_0\mid(v-v')(v+v').
$$

Such a pair determines one residue $n\bmod d_0$, with
$\tau((n,d_0))^2\le\tau((v,d_0))^4$ since $d_0$ is odd.
Keep just the first restriction $v^2\equiv-4a\bmod\delta$ on the
$\delta$ side. There are $\nu(\delta)$ allowed residues for $v$.
Expand $\tau(t)^4=\sum_{c\mid t}\rho(c)$ with
$\rho$ nonnegative multiplicative. Assign $g\mid d_0$ with
$g\le\sqrt{d_0}$ to one of $v-v',v+v'$ and $d_0/g$ to the other,
each divisor dividing its coordinate. Such an assignment follows
by taking the gcd of the first coordinate with $d_0$ and swapping
the coordinates if necessary.

Choose the second coordinate first, in $O(1+Hg/d_0)$ ways. For
each $c\mid d_0$ and allowed residue for $v$, the first coordinate
must then lie in at most one class modulo $\delta[g,c]$. Indeed
the two coordinates sum to $2v$, $c\mid v$, and $(\delta,gc)=1$.
Both coordinates range over intervals of length $O(H)$.
Consequently the contribution before division by $d_0$ is at most

$$
 \ll \nu(\delta)
 \sum_{\substack{c,g\mid d_0\\g\le\sqrt{d_0}}}
 \rho(c)(1+Hg/d_0)\left(1+\frac H{\delta[g,c]}\right)
 \ll \nu(\delta)\frac H\delta V_{d_0}^{31}.
$$

For the last bound the term $H/(\delta[g,c])$ uses
$\sum_{c,g\mid d_0}\rho(c)/[g,c]\ll V_{d_0}^{31}$, since the
local factor is bounded by
$1+\sum_{j\ge1}((j+1)^5-j^5)/\ell^j=1+31/\ell+O(\ell^{-2})$.
The three other terms inside the sum cost at most

$$
 P^{o(1)}(1+H/\sqrt{d_0}+H^2/(\delta d_0))=o(H/\delta)
$$

by $d_0\asymp B/\delta$ and $\delta\le P^{1/20000}$.
As $H/(\delta d_0)\asymp h$, this proves (3).

## 3. Averaging over the candidate moduli

Equations (2) and (3) bound each summand of (1) by

$$
 \ll\frac{h}{\varphi(W_z)L}
 \left(\nu(\delta)V_{d_0}^{35}+P^{-1/200}V_{d_0}^4\right).
$$

Here $P^{-1/200}V_{d_0}^4=o(V)$ uniformly. To average the first
term, for $(c,W_z)=1$ define

$$
 M_c^\nu=\sum_{\substack{d\in\mathcal D\\c\mid d}}\nu((d,W_z)).
$$

We have

$$
 M_c^\nu\ll N\left(\frac Vc+\frac{\tau(W_z)}J\right),
 \qquad J\asymp hP^{1/4}=P^{1/12+o(1)}. \tag{4}
$$

Indeed write $d=4km-W^2$ with $k=r^2$ as in the local test.
We may assume $(c,4k)=1$ since all candidates are coprime to
$4k$, and $(W_z,4k)=1$ since $r\asymp P^{1/8}$. Fix $W$ and
drop the square exclusions **before** expanding the nonnegative
weight $\nu((d,W_z))$. The interval of $m$ has length $J_W\asymp J$.
For $b\mid W_z$ let $\chi(b)=\prod_{\ell\mid b}\chi_\ell$.
The weighted sum on this enlarged interval subject to $c\mid d$
is

$$
 \sum_{b\mid W_z}\chi(b)
       \left(\frac{J_W}{bc}+O(1)\right)
   =\frac{J_W V}{c}+O(\tau(W_z)).
$$

This uses $\nu((d,W_z))=\sum_{b\mid(d,W_z)}\chi(b)$ and the
unique residue of $m\bmod bc$ for $bc\mid d$. Summing over $W$
proves (4), because the number of labels is $\asymp N/J$.

For some absolute $C_1$ use
$V_{d_0}^{35}\le\prod_{\ell\mid d_0}(1+C_1/\ell)$.
With $\omega$ counting distinct prime factors,

$$
 \begin{aligned}
 \sum_{d\in\mathcal D}\nu(\delta)V_{d_0}^{35}
 &\le \sum_{\substack{c\ll B\\(c,W_z)=1}}
      \frac{\mu^2(c)C_1^{\omega(c)}}c M_c^\nu \\
 &\ll N\left(V+P^{o(1)}/J\right)\ll NV.
 \end{aligned}
$$

Here the series in $c^{-2}$ converges and the sum with $c^{-1}$
times $\tau(W_z)$ is $P^{o(1)}$. This proves (1).

## 4. Scope of the frequency calculation

The weight $\mathbf1_{n\equiv a\bmod W_z}\mathcal W(n)$ has
additive frequencies of denominators at most $W_zZ^2\le R^{1/4}$
and total absolute coefficient mass at most $Z^{2+o(1)}$.
For each pair of divisors in the expanded square the two
congruences form a single class by CRT, of Fourier mass one.
In the [comparison of close frequencies](delay-prime-sieve.md#3-comparison-of-close-frequencies)
the zero-frequency argument is unchanged since $R^{8+1/4}h=o(1)$.
The bounds on the approximating denominator remain
$UR^{-33}\ll q\ll UR^2$ for $U=1/h$. In particular the nonzero
frequencies cost at most

$$
 N^2B R^{-3+1/4+1/5+o(1)}
 =o\!\left(\frac{YhNV}{\varphi(W_z)L}\right),
$$

using $N^2B\asymp YhN$, $W_z\le R^{1/20}$ and $V\gg1/\log z$.
Thus the bound on the sum of $|\sum_d T_d(p)|^2$ over primes
$p\in I$ with $p\equiv a\bmod W_z$ is (1) multiplied by $O(Y)$.
This estimate concerns only the large denominators. A lower
count for primes in the chosen class requires a separate input.
