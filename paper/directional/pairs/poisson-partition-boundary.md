# The finer boundary is governed by restricted partitions

Use the [zero-shift experiment](poisson-fixed-fraction.md#1-statement) in
fixed dimension $d\ge2$. Put $k=d-1$, let $p_i$ be the odd primes in
increasing order and write
$$
 M=2^{m-1},\qquad \kappa_d u^d=x/M,\qquad
 B_k=\prod_{i\le m}\frac{p_i^k-1}{p_i^d-1},\qquad A_m=u^{dk}B_k .
$$
Here $x>0$ is fixed. We count sign labels modulo reversal, so $Y/M$
is also the fraction hitting the closed ball among all signs.
All logarithms are natural unless a base is specified.

## 1. The transition inside the zero-rate case

Let $0<a=a_m<1$, $s=\lceil\log_2(1/a)\rceil$ and assume
$$
 s\sim(\log 2)m/\log m,\qquad
 B^{(m)}=\frac{m}{s^2}(s\log p_m-\log M)\ \longrightarrow\ B\in\mathbb R .
$$
The [coarser logarithmic rate](poisson-moving-threshold.md#6-the-logarithmic-rate)
vanishes throughout this range. Define $H(B)=0$ for $B\le1/2$ and
$$
 H(B)=\inf_{t>0}\left\{t(B-1/2)+
             \int_0^1-\log(1-e^{-t y})\,dy\right\}
                \quad(B>1/2).
$$

**Theorem.** The finer rate is
$$
 \lim_{m\to\infty}\frac1s\log
        \frac{\Pr(Y>aM)}{A_m a^{-d}}
       =\big(H(B)-k\log2\big)_+ .                              \tag{1}
$$
If $H(B)<k\log 2$, then
$$
 \Pr(Y>aM)\sim
 \frac{\kappa_d\kappa_k^d}{2\zeta(d)} A_m a^{-d}.                \tag{2}
$$
The conditional shape and scale law in
[the decreasing-fraction calculation](poisson-fixed-fraction.md#6-a-decreasing-fraction)
also persists there. If $H(B)>k\log2$, (2) underestimates the
probability by a factor exponential in $s$. At equality (1) alone
does not determine the equivalent.

There is one critical $B_d>1/2$ solving $H(B_d)=k\log2$.
The [numerical replay](check_partition_threshold.py) gives the following
approximations by solving the two equations in §3.

| Dimension | Minimizing parameter | Critical value |
|---|---:|---:|
| 2 | 4.65452329 | 0.57343213 |
| 3 | 1.94114337 | 0.81717055 |
| 4 | 0.93476309 | 1.34553185 |

These are floating-point checks. The proof uses the unique implicit
root and does not depend on rounding.

The correction to $s$ from $\log M/\log p_m$ is of order
$m/(\log m)^3$. In fact every finite $B$ can be tested along the
full sequence. Put $s_0=\log M/\log p_m$ and round
$s_0+B s_0^2/(m\log p_m)$ to an integer $s$, taking $a=2^{-s}$.
The rounding changes $B^{(m)}$ by $o(1)$.

## 2. How many signs can lie outside the hyperplane?

Fix $0<\epsilon<(\log2)/d$ and use the first test in
[the moving-threshold proof](poisson-moving-threshold.md#2-two-successive-tests-for-membership).
With $h=\lfloor\epsilon m/\log p_m\rfloor$, let $V$ be spanned by
the lattice vectors of length at most $R=2u p_m^h$. Write $T$ for
the indices outside the corresponding subtorus and $n=|T|$.
On our event $n=O(s)$, the ranks below $k$ contribute $o(A_m)$
and ranks above $k$ are impossible for large $m$. At rank $k$ the
hyperplane lattice $\Gamma$ has covolume $q\le R^k$. Put $v=q/u^k$.
The contribution with $T=\varnothing$ is already asymptotic to
the right side of (2). Indeed the proof of the
[shape integral](poisson-fixed-fraction.md#6-a-decreasing-fraction)
on this event uses only $D u<R<1$, $D=4c_k/a$, and $\log(1/a)=o(m)$.
Both hold here. We now bound the contribution with $n>0$.

**Uniform internal test.** Conditional on the lattice and the specific
set $T$, points indexed by its complement are independent uniform
nonzero residues in the hyperplane. Condition also on all outside inputs.
For a fixed choice of outside signs at most one normal layer can meet
the ball, as $2uq<1$. All internal hits then lie in a translate of
the projected radius-$u$ ball of the hyperplane torus.

The [uniform approximation (9)](poisson-fixed-fraction.md#uniform-approximation)
applies to the internal points with failure probability at most
$e^{-Jm}$ for any fixed $J>0$. Removing $O(s)=o(m)$ factors still
leaves $m-o(m)$ nonexceptional primes in its even-moment proof. Its
test class includes all translates at once. These failures, summed
over patterns and lattices, contribute $o(A_m)$ for $J$ sufficiently
large. Indeed each pattern with $n\le C s$ has probability at most
$B_k p_m^{Cs}$, and there are at most $2^m$ patterns.

Consequently a successful fraction greater than $a$ forces
$\lambda_k(\Gamma)\le D u$ by the translated last-coordinate test.
Then the internal fraction for **each** outside choice is at most
$\kappa_k(1+a)^k/v+a^2$, by the translated outer ramp in (10) of that
proof. In particular $v\ll 1/a$.

**Three words suffice.** The vertical inputs on $T$ have exact
orders $p_i$. Let $S$ be the outside sign words whose vertical sum is
in $[-u q,u q]$ modulo one. We have $|S|>a2^n\ge2^{n-s}$.
Two distinct such words differing in $D'$ places have difference of
exact order the product of those $D'$ primes, by oddness and the
Chinese remainder theorem. Thus
$$
       p_m^{-D'}\le 2u q\ll 1/(aM),\qquad D'\ge(1-o(1))s .
$$
If $n\ge s+1$, fixing all but $s+1$ signs in a suitable way leaves
at least three words in $S$, by averaging. Their three pairwise
distances sum to at most $2(s+1)$ since each coordinate contributes
at most two. This contradicts the distance bound. Hence $n\le s$.
The same three-word argument now gives $|S|\le2$. Symmetry and
$n>0$ show that precisely one reversal pair survives.

Put $j=s-n$ and $P_T=\prod_{i\in T}p_i$. At least one surviving
word needs internal fraction greater than $a2^{n-1}\ge2^{-j-1}$.
By the internal bound, $v\ll 2^j$ (the $a^2$ term is negligible).
Each surviving sum has exact denominator $P_T>1$, so $1/P_T\le u q$.
Combining the two inequalities gives
$$
 j(\log p_m-\log2)+\sum_{i\in T}\log(p_m/p_i)
 \le s\log p_m-\log M+O(1).                                    \tag{3}
$$
For bounded $B^{(m)}$ this forces $j=O(s/\log^2m)$ and
$P_T/M\le\exp(o(s))$.

## 3. Counting admissible sets

We use the classical expansion $p_i=i(\log i+\log\log i-1+o(1))$
from [Cipolla's formula as recorded by Axler, (1.2)](https://arxiv.org/pdf/1706.03651#page=1).
The index shift by one for odd primes preserves this expansion.
For $i\ge m/4$ it gives
$\log(p_m/p_i)\ge\log(m/i)-o(1/\log m)$ uniformly, by monotonicity
of $\log i+\log\log i-1$. For $i<m/4$ the ratio has logarithm
at least $\log4+o(1)>1$. Thus uniformly in all $i$,
$$
 \log(p_m/p_i)\ge (m-i)/m-o(s/m).
$$
For $m-i\le C s$, fixed $C$, equality holds up to $o(s/m)$ by
expanding $\log(m/i)$ and bounding the change of the second factor.
By (3) the distinct nonnegative integers $m-i$ for $i\in T$ must sum
to at most $(B+o(1))s^2$.

Here is the restricted partition calculation. It is on the classical
[Szekeres scale](https://kam.mff.cuni.cz/~ksemweb/clanky/Romik-partitions.pdf).
We include the logarithmic argument to control the extra restriction
that the chosen indices in the lower bound stay within $O(s)$ of $m$.

For $n=s-o(s)$ the generating function for sums of $n$ distinct
nonnegative integers is
$$
 z^{n(n-1)/2}\prod_{\ell=1}^n(1-z^\ell)^{-1}.
$$
Indeed subtract $0,\ldots,n-1$ in increasing order and record
successive gaps, the gap repeated $\ell$ times contributing $\ell$
times its size. At $z=e^{-t/s}$ the generating function gives an
upper bound $\exp(s(H(B)+o(1)))$ for the count with the stated
budget when $B\ge1/2$. For fixed $t>0$ take the upper limit first,
using the Riemann sum for the decreasing integrable logarithm, then
take the infimum. At $B=1/2$ let $t\to\infty$. For $B<1/2$ there
are no such sets eventually. Summing over possible $n$ costs
only $\exp(o(s))$.

For $B>1/2$ put $D(t)=\int_0^1 y/(e^{ty}-1)\,dy$. This strictly
decreases continuously from infinity to zero. The derivative of
the objective is $B-1/2-D(t)$ by differentiation under the integral
on compact subintervals of $t>0$. Hence the unique minimizer $t_*$ has
$D(t_*)=B-1/2$. This proves continuity and strict increase of $H$
above $1/2$, with derivative $t_*>0$. It tends to zero at the
left endpoint by using arbitrarily large fixed $t$, and is unbounded
since $t_*\to0$ as $B\to\infty$ and the integral then diverges.

For the matching count from below take $n=s$, $t>t_*$ and a fixed
$0<\xi<1$. Set gaps with $\ell<\xi s$ equal to zero. For the remaining
gaps independently use the law
$$
           \Pr(G_\ell=h)=(1-e^{-t\ell/s})e^{-t\ell h/s},
           \qquad h=0,1,\ldots .
$$
The sum of the gaps is $O_{\xi,t}(s)$ with probability tending to one.
The weighted sum divided by $s^2$ tends in probability to
$D_\xi(t)=\int_\xi^1 y/(e^{ty}-1)\,dy$.
These follow by the mean formulas and variance bounds $O_{\xi,t}(s)$
and $O_{\xi,t}(s^3)$ for the two unscaled sums. On events of
probability tending to one we can take the error in the normalized
weighted sum to be $o(1)$. Each configuration there has probability
$$
 \exp\left[-s\left(\int_\xi^1-\log(1-e^{-ty})\,dy+
                         tD_\xi(t)+o(1)\right)\right].
$$
Thus for every $\varepsilon>0$ there are at least
$\exp(s(H(B)-\varepsilon))$ sets of size $s$ satisfying
$m-i\le C s$ and $\sum_{i\in T}(m-i)\le(B-\rho)s^2$ for some
fixed $C,\rho>0$. First choose $t$ close enough to $t_*$ from above
and then $\xi$ small. The strict budget margin follows from
$1/2+D_\xi(t)<B$. The local prime estimate gives
$P_T/M\ge\exp(\rho s^2/(2m))$ for these sets.

## 4. Probability per set

At rank $k$ the probability of the specified membership pattern is
$$
        B_k\prod_{i\in T}\frac{p_i-1}{1-p_i^{-k}}\le B_k P_T.
$$
For fixed $T\ne\varnothing$ the vertical sum of a specified word
is uniform on units divided by $P_T$. Its success probability is at
most $2u q P_T/\varphi(P_T)$ since zero is excluded. The last ratio
is $\exp(o(s))$ uniformly, by $\sum_{i\le m}1/p_i=O(\log m)$.
Use at most $2^n$ words and $q\ll u^k2^j$ from §2. The
[unoriented hyperplane integral](poisson-fixed-fraction.md#3-counting-short-hyperplanes)
bounds the necessary lattice mass by $O(u^{dk}2^{dj})$. The total
contribution per nonempty set on the good event is at most
$$
        A_m\,2^{s+dj}(P_T/M)\exp(o(s))
             \le A_m\exp(s\log 2+o(s)).                         \tag{4}
$$
Since $\log a=-s\log2+O(1)$, the upper bound follows from §3.

For the lower bound take $B>1/2$ and the size-$s$ sets constructed
there. Restrict to hyperplanes as in the
[lower construction](poisson-moving-threshold.md#4-a-competing-family-above-the-boundary)
with $q\asymp u^k$ and covering radius at most $u/2$. This has mass
$\gg u^{dk}$, and the pattern probability is $\gg B_kP_T$ since
$\sum_{i\in T}1/p_i=o(1)$ for the last $Cs$ indices. For each of
$2^{s-1}$ words modulo reversal require normal distance at most $u/2$.
The positive integers up to $P_T u q/2$ include a proportion $1-o(1)$
of units, by summing the proportions divisible by the individual primes.
The endpoint tends to infinity uniformly. Each word therefore succeeds
with probability $\gg M^{-1}$. The events for different reversal classes
are disjoint. Otherwise the words and their opposites would include
three words contradicting §2's distance argument, which here uses
only $q\asymp u^k$. All internal choices hit by the covering radius,
giving fraction at least $2^{1-s}>a$ even at dyadic endpoints.

Different $T$ specify disjoint patterns for the unique short hyperplane.
Hence these sets give at least $A_m\exp(s(H(B)+\log2-o(1)))$ on the
logarithmic scale, by letting $\varepsilon\downarrow0$. Combining with
the all-internal contribution proves (1). If $H(B)<k\log2$,
(4) summed over all nonempty sets is exponentially smaller than
the all-internal term, which proves (2) and transfers its conditional law.

The [three-word estimate](../../../lean/GrossCrossings/Directional/SignFiberThreeWords.lean)
is checked in Lean. The remaining result is a paper argument. Its arithmetic inputs concern ordinary
prime sizes. It gives no effective equidistribution result for arithmetic
Gross planes.
