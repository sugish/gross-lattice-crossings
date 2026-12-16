# The exact lower tail down to its first change at 20

The inputs are the [spectrum proof](proof.md) and the [local table generator](check_spectrum.py). The [integer verifier](check_tail20.py) checks the finite parts of this argument. The variable $Y$ has the **limiting** law of $B(p)/p$ over primes.

For a real $x>0$ put $t_x=1/6+1/(6x)$. Write $\pi_r(y)$ for the number of primes $q\equiv r\bmod24$ with **$q<y$**. Define

$$
\begin{aligned}
N(x)&=\pi_{13}(3x)+\pi_{17}(x)+\pi_{19}(5x)+\pi_{23}(25x),\\
M(x)&=\pi_{17}(25x/7)-\pi_{17}(x),\\
F(x)&=2^{-9-N(x)}(1+2^{-M(x)}).
\end{aligned}
$$

**Theorem.** For every real $x>20$,

$$
\Pr(Y\le t_x)=F(x).
$$

At $x=20$ the probability is $9/2^{28}$, three times $F(20)$. More generally, for $31/2<x\le20$ the answer is

$$
\Pr(Y\le t_x)=F(x)\left(1+2^{\pi_{19}(5x)-\pi_{19}(3x)}\right).
$$

In particular 20 is the sharp lower endpoint of the open interval on which the first formula always holds.

## 1. Strict tests and local signs

Fix $x>31/2$. The finite cutoff in the spectrum proof is $\lfloor36x\rfloor$. We work with its uniform unit classes. Write $\alpha=p\bmod24$ and $e_q=(-6p/q)$ for primes $q\ge5$, where the fraction denotes the Legendre symbol. By CRT these signs are independent uniform signs and are independent of $\alpha$, uniform on the eight units. Only finitely many signs enter this calculation.

A score $4m/d$ from a short axis $d<300$ obstructs the event $Y\le t_x$ precisely when $24m>d$ and

$$
 x>\tau=\frac{d}{24m-d}.
$$

In particular a row with equality does not obstruct the event. One cannot use just the flag for being above $1/6$ in the extended range of this theorem.

At $d\ge300$, the spectrum proof gives an obstruction precisely for a primitive block

$$
 d=24b-w^2<w^2x,\qquad 1\le w\le6,\quad b\ge6,\quad\gcd(6,w,b)=1,
$$

for which $-p\equiv 6u^2-wuv+bv^2\bmod d$ has a solution. Write $d=cD$ with $\gcd(D,6)=1$ and $c$ supported on 2 and 3. For each prime power $q^j\mid D$ the test is exactly $e_q=+1$. Indeed

$$
 24(6u^2-wuv+bv^2)=(12u-wv)^2+dv^2.
$$

Necessity follows modulo $q$ and sufficiency follows by lifting the nonzero square root at odd $q$, with $v=0$ locally. CRT combines these solutions with the test at $c$.

## 2. What the short axes force

For each row of the short table the verifier checks every $\alpha$ compatible by CRT. For every $d,\alpha$ and every possible tuple of signs at primes $q\ge5$ dividing $d$, it checks that the obstruction threshold, including its absence, is independent of the remaining residue information. There are 27,316 unit rows and 247 sign conditions with finite thresholds, indexed by $(d,\alpha,\text{signs})$.

The following implications all apply for $x>31/2$.

| Axes | Obstructing conditions used | Thresholds |
|---|---|---|
| 31, 44 | $e_{31}=-1$, $e_{11}=-1$, respectively | $31/17,\ 11/7$ |
| 143 | $e_{11}=e_{13}=+1$ | $143/25$ |
| 39 | $e_{13}=-1$ and $\alpha\equiv2\bmod3$ | $13/11$ |
| 248 | $e_{31}=+1$ and $\alpha\equiv3,5\bmod8$ | $31/2$ |

Consequently $e_{11}=e_{31}=+1$, $e_{13}=-1$ and $\alpha=1$ or $7$. To remove $7$ take $w=6$, $b=17$, $d=372=12\cdot31$. Modulo 12 use $u=0,v=1$, since $-17\equiv7\bmod12$. The prime 31 already has positive sign, and $372/36=31/3<31/2$. This rules out the last alternative to $1$ modulo 24.

Thus $\alpha=1$. Axes 59 and 79 require $e_{59}=e_{79}=+1$ at thresholds $59/13$ and $79/17$. Axis 160 requires $e_5=+1$ exactly when $x>20$. The positive signs at $5,11,31,59,79$ are equivalent to $(p/q)=+1$ there, since $(-6/q)=1$ for these primes.

Fix signs at 5 and 7 for now, retaining both choices even when a branch will be excluded. Substitute them and the four forced positive signs at $11,31,59,79$ into the short rows. **Do not remove $e_{13}$ from this calculation** since it will be counted in $N(x)$. After dropping impossible rows and taking the smallest threshold for each remaining condition, the entire list is as follows.

| Remaining positive sign $e_q=+1$ | Threshold | Source axes in the order of $q$ |
|---|---|---|
| $q=13,37,61$ | $q/3$ | 39, 111, 183 |
| $q=17,41$ when $e_7=-1$ | $q$ | 68, 164 |
| $q=17,41$ when $e_7=+1$ | $7q/25$ | 119, 287 |
| $q=19$ | $19/5$ | 76 |
| $q=43$ only when $e_5=+1$ | $43/5$ | 215 |
| $q=23,47,71,167,191,239,263$ | $q/25$ | 23, 47, 71, 167, 191, 239, 263 |

The sole additional obstruction is the unconditional one at $x>20$ in the branch $e_5=-1$. The verifier checks the **whole** compressed table, including that no row leaves a conjunction of two remaining signs.

## 3. Bounding every composite competitor

With $\alpha=1$, the complete list of local possibilities at 2 and 3 is

| $w$ | $c$ | $D\bmod24$ | $w^2/c$ |
|---:|---:|---|---:|
| 1 | 1 | 23 | 1 |
| 2 | 4 | 17 | 1 |
| 3 | 3 | 13 | 3 |
| 4 | 8 | 13 or 19 | 2 |
| 5 | 1 | 23 | 25 |
| 6 | 12 | 19 | 3 |

The local rules are explicit. For $w=1,5$ there is no constraint
at 2 or 3. For $w=2,3,6$ the congruence is $b\equiv-p\bmod c$.
For $w=4$ it is $b\equiv-p$ or $-p-2\bmod8$. Indeed $v$ must be a
unit at every prime dividing $c$. Modulo 4 the term $6u^2-wuv$
vanishes when $w=2,6$ and $v$ is odd. Modulo 3 it vanishes for $w=3,6$.
At $w=4$ it is 0 for even $u$ and 2 for odd $u$ modulo 8. Conversely
take $v=1$ and the indicated parity of $u$. See the
[Lean implication](../../../lean/GrossCrossings/Directional/TailLocal.lean).

The verifier checks both directions for $b\bmod24$. Increasing $b$ by 24 preserves all these residues and the local equation, since $c\mid24$. Given $D$ in a listed residue class, $b=(cD+w^2)/24$ is integral, and $cD\ge300$ guarantees $b\ge6$.

The maximum multiplier $w^2/c$ at a given $D\bmod24$ is bounded by $C(13),C(17),C(19),C(23)=3,1,3,25$, respectively. An obstructing $D$ therefore satisfies $D<C(D\bmod24)x$. Let $K=\{1,5,7,11\}$, an index-two subgroup of the units modulo 24. Since $D$ lies outside $K$, some prime factor $q$ of $D$ lies outside $K$. Then $n=D/q$ belongs to $K$ modulo 24, including when $q$ occurs repeatedly. We have

$$
 q < \frac{C(qn\bmod24)}{n}\,x.
$$

For $n\ge25$ the multiplier is at most 1. For smaller $n$ the complete list of possibilities is $1,5,7,11$. In particular multiple outside primes and repeated prime factors cannot introduce extra cases.

| $q\bmod24$ | $n=1$ | $n=5$ | $n=7$ | $n=11$ |
|---:|---:|---:|---:|---:|
| 13 | 3 | $1/5$ | $3/7$ | $25/11$ |
| 17 | 1 | $3/5$ | $25/7$ | $3/11$ |
| 19 | 3 | 5 | $3/7$ | $1/11$ |
| 23 | 25 | $3/5$ | $1/7$ | $3/11$ |

Discard the column for $n=5$ or $n=7$ when the corresponding sign is negative. Each remaining row maximum has a witness giving the converse.

| $q\bmod24$ | Upper cutoff for an obstructing $q$ | Witness $(w,D)$ |
|---:|---|---|
| 13 | $3x$ | $(3,q)$ |
| 17 | $x$ if $e_7=-1$, otherwise $25x/7$ | $(2,q)$ or $(5,7q)$ |
| 19 | $3x$ if $e_5=-1$, otherwise $5x$ | $(6,q)$ or $(5,5q)$ |
| 23 | $25x$ | $(5,q)$ |

Indeed if $e_q=+1$ and $q$ is strictly below the indicated cutoff, these witnesses meet the local tests. Whenever $d=cD<300$, the preceding short table supplies the obstruction. The only different numerical threshold to watch is $q=19$ with $e_5=-1$, where the short threshold $19/5$ and the predicted threshold $19/3$ both lie below $31/2$. Conversely each short row in that table forces a positive sign below the same cutoff. This proves an equivalence at every real $x>31/2$.

## 4. Probabilities and the endpoint

For each choice of signs at 5 and 7 the factors already fixed are one residue modulo 24 and six signs at $5,7,11,31,59,79$. Their probability is $2^{-9}$. The four outside prime classes do not include any of these six primes. In the branch $e_5=+1,e_7=-1$ exactly $N(x)$ further signs must be negative. For $e_7=+1$ there are $M(x)$ additional signs, at primes $x\le q<25x/7$ congruent to 17. Summing gives $F(x)$.

When $x\le20$ the branch $e_5=-1$ also survives. Its cutoff at 19 is $3x$, removing $\pi_{19}(5x)-\pi_{19}(3x)$ sign restrictions. This proves the second formula. At $x=20$ we have $N=18$, $M=1$ and the sole removed prime is 67. Hence $F(20)=3/2^{28}$ and the actual probability is $9/2^{28}$.

### Which side of an atom?

For $\Pr(Y<t_x)$ change every strict prime cutoff to an inclusive one, and allow the second branch only at $x<20$. This also gives the limiting fraction of primes for which the *observed* ratio $B(p)/p$ is at most $t_x$. In fact if a limiting score equals $t_x$, the exact fixed-axis expression has strictly positive correction $T_0^2/(dp)$. Otherwise $T_0=0$ would imply $d\mid4pm$, impossible since $0<4m<d$ and $p$ is a unit modulo $d$. The finite cutoff in the spectrum proof separates all remaining lower scores uniformly for fixed $x$. Thus the empirical distribution function at an atom need not converge to the closed distribution function of the limiting random variable.

## 5. Atoms and asymptotics

Write $S=2^{-9-N(x)}$ and $F=S(1+2^{-M(x)})$, evaluated at the
threshold itself. For $x>20$, the following table lists all atoms
$1/6+1/(6x)$ and their exact masses. Here $q$ is prime.

| $q\bmod24$ | $x$ | mass |
|---|---|---|
| 13 | $q/3$ | $F/2$ |
| 17 | $q$ | $S/2$ |
| 17 | $7q/25$ | $S\,2^{-M(x)-1}$ |
| 19 | $q/5$ | $F/2$ |
| 23 | $q/25$ | $F/2$ |

Indeed the mass equals $F(x)-F(x+)$ with $F(x+)$ the right limit.
At $x=q$ in the second row, $N$ increases by one and $M$ decreases
by one. In the third row only $M$ increases. In all other rows only
$N$ increases. No two thresholds coincide, since the primes involved
exceed 7 and the five multipliers have only 3, 5 and 7 as prime factors
in their numerators or denominators. The probability is constant between
consecutive thresholds.

Consequently the total number of atoms at or above $1/6+1/(6x)$
is asymptotic to

$$
\frac{3+1+25/7+5+25}{8}\frac{x}{\log x}
=\frac{263}{56}\frac{x}{\log x}.
$$

There are only finitely many atoms above the range of this table by
the spectrum argument.

For any fixed $x$, the probability calculation uses only the
[prime number theorem for a fixed modulus](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2).
The asymptotics in $x$ then use this theorem at modulus 24 alone.
Since $N(x)\sim34x/(8\log x)$ and $1\le1+2^{-M(x)}\le2$,

$$
 -\log\Pr(Y\le t_x)\sim\frac{17\log 2}{4}\frac{x}{\log x}.
$$

The [Lean argument](../../../lean/GrossCrossings/Directional/TailJumps.lean)
verifies the location, uniqueness and size of the jumps of the displayed
prime-counting formula above 20. It also shows each family is infinite.

## 6. Which primes approach the lower endpoint?

Let $p_i$ be any sequence of primes tending to infinity. Then
$B(p_i)/p_i\to1/6$ if and only if both conditions hold.

* Eventually $p_i\equiv1\bmod24$.
* For each fixed prime $q\ge5$ with $q\bmod24\in\{13,17,19,23\}$
  or $q\in\{5,11,31,59,79\}$, eventually $(p_i/q)=1$.

The starting index may depend on $q$. Indeed for any fixed $x>20$
the finite test determines whether a limiting score exceeds $t_x$.
For convergence to $1/6$ no such score can recur infinitely often.
The necessary signs follow by increasing $x$, since $(-6/q)$ is
negative in those four residue classes and positive in the other four.
In the reverse direction every fixed test eventually passes, with
either sign at 7. Section 4 of [the proof](proof.md) gives
$\limsup_i B(p_i)/p_i\le t_x$ and the universal lower limit finishes the
argument. One can prescribe arbitrary signs at every other fixed prime
$q\ge5$ in the sense of eventual values. Use CRT and Dirichlet successively
for longer finite lists and choose each prime larger than its predecessor.

## 7. Reproduction

Generate the local table and run the [replay commands](CHECKS.md). The first part proves finite identities for the whole range. As an additional regression test the second part scans every primitive large block within the cutoff at eight rational values of $x$, including composite $D$ and repeated prime factors. It removes redundant sign conditions and compares the resulting dyadic probabilities in both endpoint conventions.

| $x$ | $\Pr(Y\le t_x)$ | $\Pr(Y=t_x)$ |
|---:|---:|---:|
| 16 | $15/2^{26}$ | 0 |
| 20 | $9/2^{28}$ | $3/2^{27}$ |
| 21 | $3/2^{30}$ | 0 |
| 41 | $17/2^{45}$ | $1/2^{42}$ |
| 300 | $65537/2^{203}$ | 0 |
| $7559/25$ | $65537/2^{203}$ | $65537/2^{204}$ |
| 353 | $524289/2^{231}$ | $1/2^{213}$ |
| $7679/25$ | $65537/2^{207}$ | $1/2^{208}$ |
