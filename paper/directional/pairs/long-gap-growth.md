# Simultaneous growth on the long-gap scale

Keep $A_p,V_p$ from [the quadrant theorem](elementary-clusters.md) and
write $\log_j$ for the $j$-fold iterated natural logarithm. Put

$$
 \Phi(y)=\frac{\log_2 y\,\log_4 y}{(\log_3 y)^2},\qquad
 \Lambda(y)=\frac{\log_2 y\,\log_4 y}{\log_3 y},\qquad
 \Psi(y)=\frac{(\log_2 y)^2\log_4 y}{(\log_3 y)^2}.
$$

**Corollary.** Fix $0\le a<b<\infty$. Take $F=\Phi$ with the
[elementary covering](long-gap-centres.md#2-an-elementary-covering)
or $F=\Lambda$ with the
published covering bound in [the center count](long-gap-centres.md#3-a-larger-scale-from-the-published-covering-bound).
One may take $F=\Psi$ using the additional simultaneous residue theorem
specified in Section 1 below. For each $\epsilon>0$ there is a constant
$d=d(a,b,\epsilon)>0$ such that for every sufficiently large real $P$,

$$
 \#\{P<p\le 2P:\ p\text{ prime},\ a<A_p<b,\ d F(p)<V_p<2d F(p)\}
 \ \ge P^{1-\epsilon}.                                          \tag{1}
$$

Consequently, for every function $T(y)=o(F(y))$,

$$
 \#\{P<p\le2P:\ p\text{ prime},\ a<A_p<b,\ V_p>T(p)\}
       =P^{1-o(1)}.                                             \tag{2}
$$

The constant in (1) may shrink with $\epsilon$. Neither assertion
gives a positive proportion or an upper bound on the fastest possible
growth. The [finite cluster theorem](elementary-clusters.md) needs
only the first covering argument. The two larger scales are optional.

## 1. Centers at the larger scale

With $J,K_J$ as in [the center count](long-gap-centres.md), for each
fixed $0<\kappa<1$ an absolute $c_1>0$ gives

$$
 K_J(R,c_1\kappa\log R\,\Psi(R))\ge R^{1-\kappa-o(1)}.             \tag{3}
$$

We specify carefully the extra input. The maximal-gap statement in
[OpenAI, *Improved long gaps between primes*, Theorem 1.1](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf#page=1)
alone does not locate enough centers. Proposition 1.2 there restricts
the initial representative to $0\le b_0<Q$. Instead take the following
auxiliary result directly from the accompanying public Lean source,
[**eventually_simultaneous_roots**](https://github.com/openai/LongGapsBetweenPrimes/blob/master/LongGapsBetweenPrimes.lean#L3245-L3251).
We use it as an external theorem. This note does not report an
independent Lean build of that source or a formalization of (1).

For some absolute $\delta>0$ and all sufficiently large $z$, there is
a set of auxiliary primes $\ell$ with

$$
 z(\log z)^2<\ell<Q=\prod_{p\le z}p.
$$

Given a nonempty finite set $S$ with $|S|\le\delta z$, choose for
each such $\ell$ an arbitrary injection
$\rho_\ell:S\to\mathbb Z/\ell\mathbb Z$. There is an integer
$0\le n<\lfloor e^z\rfloor$ such that for each $s\in S$ some auxiliary
$\ell$ satisfies $n\equiv\rho_\ell(s)\bmod\ell$.
Here the source indexes $S$ by $k+1$ elements. The auxiliary primes
are the prime factors of the [sieve product](https://github.com/openai/LongGapsBetweenPrimes/blob/master/LongGapsBetweenPrimes.lean#L1558-L1567).
The [size bounds and application to linear forms](https://github.com/openai/LongGapsBetweenPrimes/blob/master/LongGapsBetweenPrimes.lean#L3375-L3432)
use $\lfloor z^6\rfloor$ as the lower cutoff and
[the search length](https://github.com/openai/LongGapsBetweenPrimes/blob/master/LongGapsBetweenPrimes.lean#L3082)
is $\lfloor e^z\rfloor$.

Set

$$
 H=\left\lfloor c z\frac{(\log z)^2\log_3 z}{(\log_2 z)^2}\right\rfloor
$$

for a sufficiently small absolute $c>0$. In particular
$z<H\le z(\log z)^2$ eventually. Apply the
[elementary sieve](long-gap-centres.md#2-an-elementary-covering)
through the greedy step, omitting the final individual assignments.
The cofactor bound $2H/z<(\log z)^2$ still holds. The smooth count
is $\ll H(\log z)^{-5+o(1)}=o(z)$, and the prime count after the greedy
step is

$$
 \ll \frac{H}{\log z}\frac{(\log_2 z)^2}{\log z\,\log_3 z}
 \ll c z.
$$

Choose $c$ small enough to leave at most $\delta z$ uncovered positions
$S\subseteq[1,H]\cap\mathbb Z$. Fill any unused prime residues
arbitrarily before defining $S$.

For each starting prime $q$ as in [the multiplicity argument](long-gap-centres.md#1-counting-distinct-left-endpoints)
use the Chinese remainder theorem to choose $b_0\in[q,q+Q)$ satisfying
the negative of each covering residue. If $S$ is nonempty choose

$$
 \rho_\ell(s)=-(b_0+Q+s)Q^{-1}\pmod\ell.
$$

These maps are injective since $\ell>H$ and $\ell$ is coprime to $Q$.
With the resulting $n$, put $m=b_0+Q(n+1)$. When $S$ is empty take
$n=0$ in the same formula. Every $m+s$ for $s\in S$ has an auxiliary
prime divisor, and every other position has a divisor at most $z$.
All these divisors are smaller than $m+s$. The bound
$b_0<Q$ is unnecessary for this construction.

We have $q\le m\le q+Q(1+e^z)$, so with $z=(\kappa/2)\log R$ the
displacement is at most $R^{\kappa+o(1)}$. Also
$H\sim(c\kappa/2)\log R\,\Psi(R)$. Applying the multiplicity bound
(2) of the center count with $c_1<c/2$ proves (3).

## 2. Transfer to the lattice statistics

Fix $u=5/4,\ v=7/4$ and use the interval $J$ and the estimates of
[the right-hand windows](elementary-clusters.md#3-windows-to-the-right-of-the-centers).
There is a fixed $\eta>0$ such that their estimate (4) applies for
$K\ge R P^{-\eta}$, $R=P^{1/8}$. Choose $0<\kappa<1$ with
$\kappa/8<\min(\eta,\epsilon)$. For $F=\Phi$ use the
[second choice of covering parameter](long-gap-centres.md#2-an-elementary-covering),
for $F=\Lambda$ use
[the published covering consequence](long-gap-centres.md#3-a-larger-scale-from-the-published-covering-bound),
and for $F=\Psi$ use (3). In all three cases there is an absolute constant
$c_F>0$ and a set of

$$
 K\ge R^{1-\kappa-o(1)}=R P^{-\kappa/8-o(1)}
$$

prime centers in $RJ$ with gaps exceeding $c_F\kappa F(R)\log R$.
Choose $d>0$ with $(v+1)d<c_F\kappa$ and use $w=dF(R)$ in the
window argument. This tends to infinity and is $P^{o(1)}$.
The prime count there is at least $P^{1-\kappa/8-o(1)}$ with
$a<A_p<b$ and $u dF(R)<V_p<v dF(R)$.
Since $F(p)/F(R)\to1$ uniformly in the block, this implies (1).
For (2) apply (1) first with any fixed $\epsilon>0$.
Eventually $T(p)<dF(p)$, and $\epsilon$ was arbitrary.
