# A discrete distribution for the last first excess

**Research notes, 16 December 2026.** What happens when the characteristic
varies? In half of the prime residue patterns the largest first excess is
asymptotic to $8p/23$. The other half gives infinitely many smaller slopes.
We determine all of them and their weights.

For the five infinite families with $x>20$, the [conditional offset
law](atom-offsets.md) also gives the distribution of the bounded term
after subtracting the winning slope times $p$. The [simultaneous
limit](moving-offsets.md) lets the slope approach $1/6$ as the prime
range moves. [Integer checks and formal scope](CHECKS.md).

For the Gross lattices of distinct maximal-order types in
$B_{p,\infty}$ let $r_X^*(n)$ count primitive vectors of squared norm $n$,
including both signs. Define

$$
 B(p)=\max_{X\ne Y}\min\{n\ge1:r_X^*(n)>r_Y^*(n)\},\qquad Z_p=B(p)/p.
$$

The pairs are ordered. If there is only one type put $B(p)=0$.
The [directional draft](../directional.pdf) proves the sharp upper
coefficient $8/23$. The [limit notes](../limits/) prove the lower
limit $1/6$ and construct infinitely many cluster values. The present
results concern the entire sequence over the primes.

## The complete list

**Theorem.** The empirical measures of $Z_p$ over primes $p\le X$
converge weakly as $X\to\infty$ to a discrete probability measure $\mu$.
Its atoms, together with $1/6$, are exactly the cluster values. The
only accumulation point of this set is $1/6$, which has zero mass.

Write $t_x=(x+1)/(6x)$. The following two lists are disjoint and exhaustive.

* **At or above $7/40$** there are exactly [39 values](atoms.csv).
  They carry total mass $1-3/2^{28}$. The table gives $x$, $t_x$ and
  the exact mass in decreasing order of $t_x$.
* **Between $1/6$ and $7/40$** take $t_x$ for the five families below,
  keeping only $x>20$. Each row is infinite. The values never repeat.

| Prime $q$ modulo 24 | $x$ | $t_x$ |
|---:|---:|---:|
| 13 | $q/3$ | $(q+3)/(6q)$ |
| 17 | $q$ | $(q+1)/(6q)$ |
| 17 | $7q/25$ | $(7q+25)/(42q)$ |
| 19 | $q/5$ | $(q+5)/(6q)$ |
| 23 | $q/25$ | $(q+25)/(6q)$ |

For example $q=311$ in the last family would give $x=311/25<20$.
Its slope $56/311$ is in the finite table at mass $27/2^{25}$.
The [explicit progression](../limits/README.md) realizes that slope
on a smaller set of primes. The mass includes **all** ways of attaining it.

[Proof of discreteness and finite reduction](proof.md) ·
[Construction of a partner lattice](long-axis.md) ·
[Proof of the five families and all their masses](tail.md) ·
[Verification and Lean scope](CHECKS.md)

## The eight largest values

With $\chi_q=(p/q)$ the Legendre symbol, take the **first** matching row.
The mass includes all exclusions by earlier rows. It is the limiting
proportion of the primes in the indicated winning classes.

| Slope | Minimum $d$ | Test | Mass |
|---:|---:|---|---:|
| $8/23$ | 23 | $\chi_{23}=-1$ | $1/2$ |
| $4/13$ | 39 | $\chi_3=-1,\ \chi_{13}=1$ | $1/8$ |
| $16/55$ | 55 | $\chi_5=1,\ \chi_{11}=-1$ | $3/32$ |
| $3/11$ | 44 | $\chi_{11}=-1$ | $3/32$ |
| $4/15$ | 15 | $\chi_3=-1,\ \chi_5=1$ | $1/32$ |
| $8/31$ | 31 | $\chi_{31}=-1$ | $5/64$ |
| $12/47$ | 47 | $\chi_{47}=-1$ | $5/128$ |
| $16/63$ | 63 | $\chi_3=-1,\ \chi_7=-1$ | $1/256$ |

These are exactly the atoms above $1/4$. There is no atom at $1/4$.
Consequently $B(p)>p/4$ has relative prime density $247/256$.
The [upper-row check](check_upper_atoms.py) allows a shared first
lift. For instance at $p=1\,000\,171$, a pair of minimum 55 ties at
290959 and first separates in the chosen direction at 290960.

## What a mass measures

A winning residue class gives $Z_p=s+O(1/p)$ with **positive** correction
to its slope $s$. Thus for fixed $t>1/6$ the frequency of $Z_p\le t$
is $\mu([1/6,t))$. At $t=7/40$ the closed interval has mass $9/2^{28}$
and the observed inequality has frequency $3/2^{28}$. The difference
is exactly the atom at the boundary.

For $x>20$ write $\pi_r(y)$ for the number of primes **strictly below**
$y$ congruent to $r\bmod24$. Then

$$
\begin{aligned}
 N_x&=\pi_{13}(3x)+\pi_{17}(x)+\pi_{19}(5x)+\pi_{23}(25x),\\
 M_x&=\pi_{17}(25x/7)-\pi_{17}(x),\\
 \mu([1/6,t_x])&=2^{-9-N_x}(1+2^{-M_x}).
\end{aligned}
$$

The [tail calculation](tail.md) gives the jumps, a sign criterion for
sequences tending to $1/6$, and the asymptotics
$-\log\mu([1/6,t_x])\sim(17\log 2/4)\,x/\log x$
and $\#\{s\ge t_x:\mu(\{s\})>0\}\sim(263/56)\,x/\log x$.

The prime average of $Z_p$ tends to **0.31247199457985159…**.
Indeed $Z_p$ is uniformly bounded by the directional theorem.
The 221 atoms with $x\le300$ leave mass $65537/2^{203}$
in an interval of width $1/1800$. Bounding their remaining contribution
by the endpoints determines the first 55 decimal places by
[exact rational arithmetic](check_law.py).

## How close can the ratio get to one sixth?

For **each fixed $C>0$**, let $A_C(X)$ count primes $p\le X$ with
$(Z_p-1/6)\log p<C$. These primes are infinite in number and the
sum of their reciprocals converges. In fact, unconditionally,

$$
 \liminf_{p\to\infty}(Z_p-1/6)\log p=0,\qquad
 \liminf_{X\to\infty}
 \frac{\log(X/A_C(X))\log\log X}{\log X}
 =\frac{17\log2}{24C}.
$$

A fixed-threshold limit cannot give these conclusions on its own.
The [uniform cutoff](rate.md) transfers the local tests to a moving
threshold. The [character and zero estimates](smooth.md) count the
resulting sets of residue classes even when the modulus exceeds $X$.
The [counting theorem](windows.md) explains why only a subsequence of
moduli is needed. In fact [every interval $(X,2X]$ contains
$X^{1-o(1)}$ such primes](all-primes.md) as $X$ tends to infinity.
[Zero repulsion](repulsion.md) isolates the effect of an exceptional
real zero. The [fixed half-plane argument](half-planes.md) gives
a relative asymptotic for all large $X$ under a uniform bound
$\Re\rho\le\theta<1$. At the smaller scale $1/(\log p\log\log p)$ we give
a separate result assuming GRH for real characters. Its
[interval counts](dyadic.md) illustrate why the jumps matter.

## Patterns along the primes

Take limits on prime arithmetic progressions of fixed length $k$.
At positions four places apart, the [largest separation](ap-step-four.md)
is $25/(6q_k)$, where $q_k$ is the next prime above $k$ congruent to
23 modulo 24, except on two short ranges. Even [two prescribed
positions](fixed-positions.md) have a sharp formula. This is a statement
about the limiting vector, with the primes tending to infinity first.

For [consecutive primes](consecutive.md), bounded-width strings of any
fixed length can approach $1/6$ together. We can prescribe one common
scaled deviation above a length-dependent threshold, or select an
ordered subsequence from a longer list. This does not prescribe every
entry of an arbitrary list.

## An exact test for individual primes

For each prime $p\ge3\cdot10^9$, the [threshold test](effective.md)
decides $40B(p)>7p$ from axes through 720. When it holds, the test
returns the **exact** $B(p)$ and a pair of witnesses. For example
$B(3000000109)=872727308$. Two 48-digit primes on opposite sides of
the threshold have independent primality proofs in Python and Lean.

For a random pair at a single prime, see the [typical-pair
notes](../pairs/). These study a different distribution, including
the influence of rare pairs on high moments.

## A separate counting result

How many unordered pairs agree at every primitive norm below $p/6$?
For every prime $p>953$, the [exact correction](correction.md) to
$h(-96p)/16$ takes one of eleven half-integer values. Its prime average
is 1. At 953 the formula fails, so the starting point is sharp.

These research notes combine paper proofs, finite integer computations
and selected Lean proofs. The [guide](CHECKS.md) distinguishes their
roles. The work was developed and checked with assistance from OpenAI
Codex. It has not been externally refereed. The earlier PDFs are unchanged.
