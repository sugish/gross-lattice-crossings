# Going below the transition by prescribing local signs

Use $B(p)$ for the largest first strict primitive excess over ordered
nonconjugate maximal-order pairs in the rational quaternion algebra
ramified at $p$ and infinity, and $U(p)$ for the corresponding
maximum with unequal minima. Write

$$
 C=\sqrt{64/(13\sqrt3)},\qquad Z_p=B(p)/p,\qquad
 \Delta(p)=Cp^{3/4}-U(p),\qquad L=\log P.
$$

We count primes in $(P,2P]$. The [frequency theorem](delay-prime-sieve.md)
has a transition at $P^{7/12}$. Below it the usual main term fails.
We can still prove existence and quantitative lower bounds.

## Results

1. **Every fixed multiplier.** For every fixed $k>0$,

   $$
   \#\{P<p\le2P:\Delta(p)\le kP^{7/12}\}
       \asymp_k P^{23/24}/L^2.
   $$

   The constants need not be uniform as $k\downarrow0$.
2. **Every sufficiently large block.** For an absolute $K$ there are
   $P^{23/24-o(1)}$ primes with

   $$
   \Delta(p)\le K P^{7/12}/(\log L)^{1/3}.
   $$

   In particular $\liminf_p\Delta(p)/p^{7/12}=0$. The same order of
   upper bound for the deficit is possible in any fixed reduced
   progression, with $K$ allowed to depend on its modulus.
3. **Simultaneous approximation.** For arbitrarily large $X$, in **every**
   block with $X\le P\le X^6$ there are $P^{23/24-o(1)}$ primes satisfying both

   $$
   0< Z_p-1/6\ll 1/L,\qquad
      \Delta(p)\ll P^{7/12}/(\log L)^{1/6}.
   $$

   In **every** sufficiently large block we can instead require, for
   any fixed $A>0$, both

   $$
   0<Z_p-1/6<1/(A\log L),\qquad
     \Delta(p)\ll P^{7/12}
        \frac{(\log\log L)^{1/6}}{(\log L)^{1/3}}.
   $$

   Here the starting point may depend ineffectively on $A$.

In parts 2 and 3 the lower bounds mean counts at least $P^{23/24-o(1)}$.
The [upper bound (3)](unequal-sharp.md) supplies the matching power
in all cases and the stated upper bound for fixed $k$. These statements
concern actual primes and maximal orders. They leave open
[attainment at the square-root scale](unequal-secondary-sieve.md).
No prime-values hypothesis is used. The [relative count on the sparse set](delay-sparse-critical.md)
also quantifies the cost of imposing both restrictions.

These analytic results are paper proofs. Lean checks the
[finite local product](../../../lean/GrossCrossings/Directional/DelayLocalProduct.lean),
the [sieve mass comparison](../../../lean/GrossCrossings/Directional/DelaySieveMass.lean),
the [reciprocal calculation](../../../lean/GrossCrossings/Directional/DelayInverse.lean)
and the [abstract propagation of the exceptional-zero condition](../../../lean/GrossCrossings/Directional/DelayZeroChain.lean).
The latter takes nesting and uniqueness in the wider region as hypotheses.
The analytic zero-free region and the prime number theorem are external.

## 1. Local gain and the squared error

Take $3\le z\le L/200$. Let $W_z$ be the product of the odd primes
through $z$, possibly omitting one, with $W_z\le P^{1/20000}$.
For a reduced class $a\bmod W_z$ set

$$
 \chi_\ell=\left(\frac{-a}{\ell}\right),\qquad
 V=\prod_{\ell\mid W_z}(1+\chi_\ell/\ell).
$$

The letter $V$ here denotes a local factor, distinct from the
deficit cutoff in the frequency theorem. Assume the same signs for
every class in use. Take $h=P^{-1/6+o(1)}$, $Y=hP$. Use a prime index
$r$ with $Q=(r/\lambda)^8\in[1.1P,1.9P]$, where
$\lambda=\sqrt{C/(4/\sqrt3)}$. Center an interval $I$ of length $Y$
at $Q$. The [local test](delay-smoothing.md#1-a-weighted-local-test)
uses $N\asymp h^2\sqrt P$ candidate moduli and a sum $S(p)\ge0$.
The [geometric implication](delay-window.md#2-a-local-construction)
gives

$$
 S(p)>0\quad\Longrightarrow\quad \Delta(p)\le C_* hP^{3/4} . \tag{1}
$$

Indeed, $r^2/Q^{1/4}=C/(4/\sqrt3)$, the peak of the profile,
and changing $Q$ to $p$ costs $O(h)$ by local Lipschitz continuity.
The geometric argument from a solution of the congruence needs only
the displayed ranges of the label, modulus and root there. The earlier
lower bound on $h$ was used to count failures. Here $hr^2$ and the
length of the modulus parameter are both $P^{1/12+o(1)}$.

Two estimates apply on the progression $a\bmod W_z$.

* [Small and intermediate denominators](delay-amplified-main.md)
  contribute at least $c hNV$ except on
  $(O(1/(z\log z))+o(1))Y/(\varphi(W_z)L)$ primes.
* The [sum of squares on primes](delay-amplified-diag.md)
  of the remaining contribution is $\ll YhNV/(\varphi(W_z)L)$.

Thus by Chebyshev the number of primes in that progression in $I$
failing $S(p)>0$ is at most

$$
 \left(\frac{C_1}{z\log z}+\frac{C_2}{h^3\sqrt P\,V}+o(1)\right)
 \frac{Y}{\varphi(W_z)L}. \tag{2}
$$

The constants are absolute. The key is the single factor $V$ in
the squared error against $V^2$ in the squared main term.

## 2. A prime supply and its cost

We use [Thorner and Zaman, Theorem 1.1 and Remark 1.3](https://arxiv.org/pdf/2108.10878#page=2).
For $q\ge3$ suppose every possible exceptional real zero at modulus
$q$ satisfies

$$
 1-\beta\ge 1/(100\log q). \tag{3}
$$

At the right endpoint $x$ of $I$, $Y/\varphi(q)\ge x^{7/12+1/8}$
whenever $q\le P^{1/10000}$ and $P$ is large. By the cited remark
we may use parameter $\theta=7/12$ and main-term factor one.
The relative error for the log-weighted prime sum is bounded by

$$
 C_3\exp\!\left(-\frac{c_3 L}
 {\log q+L^{2/3}(\log L)^{1/3}}\right).
$$

In particular there is an absolute $\eta>0$ such that for
$\log q\le\eta L$ the number of primes in **each** reduced class
modulo $q$ in $I$ is at least $Y/(3\varphi(q)L)$. This uses a
fixed sufficiently small $\eta$ to make the error below $1/2$,
without claiming a vanishing relative error at polynomial modulus.
For a fixed modulus the ordinary asymptotic follows from Remark 1.2.

Use $q$ a multiple of $W_z$ with $\varphi(q)/\varphi(W_z)\le b$
for some fixed $b$. Suppose each prescribed class modulo $W_z$ lifts
to at least one allowed reduced class modulo $q$. Take $z$ large
enough in terms of $b$ and choose

$$
 h=H_0(\sqrt P\,V)^{-1/3}
$$

with fixed $H_0$ sufficiently large in terms of $b$. In (2) the
second term is $C_2/H_0^3$. Thus a count $\gg_b Y/(\varphi(W_z)L)$
survives in each lifted class. There are
$\asymp P^{1/8}/L$ eligible prime indices by the prime number theorem,
with center spacing $\gg P^{7/8}$, so their intervals are disjoint.
A complete specification of the signs selects
$\varphi(W_z)/2^{\omega(W_z)}$ reduced classes by the Chinese
remainder theorem. Keeping even a fixed positive proportion gives

$$
 \gg_b \frac{P^{23/24} V^{-1/3}}{L^2\,2^{\omega(W_z)}}
 \quad\text{primes with}\quad
 \Delta(p)\ll_b P^{7/12}V^{-1/3}. \tag{4}
$$

Since $z\le L/200$, the divisor $2^{\omega(W_z)}$ is $P^{o(1)}$.

### Unrestricted signs

Set every $\chi_\ell=1$, giving $V\asymp\log z$ by Mertens' theorem.
For any fixed $k>0$ take $q=W_z$ with no omission and fix $H_0$
first. A sufficiently large **fixed** $z$ makes the right side of
(1) at most $kP^{7/12}$. The price in (4) is then constant, proving
the first result.

To let $z=\sqrt L$, start with $q^*$ the product of the odd primes
through $z$, optionally taking its least common multiple with a fixed
modulus $b$. The [zero-free region recalled before Theorem 1.1](https://arxiv.org/pdf/2108.10878#page=1)
admits at most one exceptional zero among all characters modulo
$q^*$ with $1-\beta<1/(13\log(3q^*))$. If present, remove from
$q^*$ and the product one prime in its primitive conductor, chosen
outside $b$. This gives $q$ and $W_z$. Without such a zero omit nothing.

In fact the removed prime can be taken above $D_1\log L$ for **any
fixed** $D_1>0$ for all sufficiently large $P$. A primitive conductor
supported below this bound would be at most $b\exp((D_1+o(1))\log L)$
by the prime number theorem. [Siegel's bound (1.2)](https://arxiv.org/pdf/2108.10878#page=2)
with exponent $1/(4D_1+8)$ would give $1-\beta\gg_b L^{-1/4}$
(with dependence also on $D_1$), contradicting the exceptional
condition since $\log q^*\sim\sqrt L$.

A character modulo $q$ induces one modulo $q^*$, preserving real
zeros near one since the extra Euler factors do not vanish there.
The excluded primitive character cannot occur after removal, and
$\log q\sim\log q^*$. This gives (3). For a prescribed reduced
progression modulo $b$ take the compatible signs at odd primes
dividing $b$ and positive signs elsewhere. Keeping compatible classes
modulo $W_z$ costs at most a constant depending on $b$, and
$V\asymp_b\log z$. This proves the second result.

## 3. Requiring the other maximum to be small

Take $n>20$ integral with $25n\le z$ and no omission through $25n$.
Use the [finite-size criterion](../spectrum/rate.md#a-finite-size-implication)
with $p\equiv1\bmod24$. At odd primes other than 3,
$\chi_\ell=(6/\ell)e_\ell$, where $e_\ell=(-6p/\ell)$.
Set $e_7=-1$ and $e_5=e_{11}=e_{31}=e_{59}=e_{79}=1$.
On the following four classes set $e_\ell=-1$ through the indicated
inclusive cutoff.

| $\ell\bmod24$ | 13 | 17 | 19 | 23 |
|---|---:|---:|---:|---:|
| cutoff | $3n$ | $n$ | $5n$ | $25n$ |
| resulting $\chi_\ell$ | $+1$ | $+1$ | $-1$ | $-1$ |

Set $\chi_3=-1$ and all unassigned signs positive. The condition
at 3 forces $p\equiv1\bmod3$. Enforce $p\equiv1\bmod8$ by lifting
to $q=8W_z$, so $b=4$ suffices in the prime count. For $p$ in the
block the finite-size criterion and [lower bound](../limits/ramified.md)
then give $0<Z_p-1/6<1/(6n)$. The size conditions hold since
$n=O(L)$. Outside finitely many primes, the only negative signs
occur in the last two columns through their cutoffs. Hence

$$
 V\asymp \log z\prod_{\substack{\chi_\ell=-1\\\ell\mid W_z}}
             \frac{1-1/\ell}{1+1/\ell}
 \asymp \frac{\log z}{\sqrt{\log n}}. \tag{5}
$$

Indeed each of the two classes contributes $(1/8)\log\log n+O(1)$
to the reciprocal sum, by partial summation of the [fixed-modulus
prime number theorem](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) with its classical error term. The logarithm
of the correction product is minus twice this combined sum up to
a bounded error.

For the every-block statement use $z=\sqrt L$, $n=\lceil A\log L\rceil$
and the removal argument of Section 2 with $b=8$ and $D_1>25A+1$.
Equations (4) and (5) give the claimed bound.

For the long runs of blocks put
$q_n=8\prod_{2<\ell\le25n}\ell$. Infinitely many $q_n$ satisfy (3).
Otherwise at each sufficiently large $n$ there is a zero with
$1-\beta_n<1/(100\log q_n)$. Since $q_n\mid q_{n+1}$ and
$\log q_{n+1}/\log q_n\to1$, both this zero and $\beta_{n+1}$ are
in the region of uniqueness at modulus $q_{n+1}$. Thus they agree.
This would give a single real zero strictly below one with distance
to one tending to zero, a contradiction.

The [Lean lemma `clear_sevenfold`](../../../lean/GrossCrossings/Directional/DelayZeroChain.lean)
uses the nested zero sets and the uniqueness statement as inputs, with
$c_n=\log q_n$ and $c_n/n\to25$ supplied by the prime number theorem.
In fact there are arbitrarily large $N$ for which (3) holds at
every $N<n\le7N$. If only finitely many indices fail there is
nothing to prove. Otherwise take a transition from a failing $N$
to a good $N+1$. A failing $m$ in this range would have the same
zero as $N$, since $13\log(3q_{7N})<100\log q_N$ eventually.
That zero would already violate (3) at $N+1$, by monotonicity.

Choose an absolute $\epsilon>0$ sufficiently small and let
$X=\exp(25(N+1)/\epsilon)$. For $X\le P\le X^6$ set
$n=\lfloor\epsilon L/25\rfloor$ and $z=25n$. Then $N<n\le7N$,
$\log q_n\sim z\sim\epsilon L$, and both size restrictions on
$W_z$ and $q_n$ hold. No prime is removed. By (5),
$V\asymp\sqrt{\log L}$, proving the remaining assertion by (4).
This simultaneous estimate controls the distance to $1/6$ by a
constant times $1/L$. The [relative-frequency result](joint-windows.md)
handles an arbitrarily small constant there in a different range
of deficits.


## 4. Every slope survives

For any fixed reduced progression the fixed-$k$ proof works too.
Use the same compatible signs as in Section 2, fixing $z$ sufficiently
large after the progression and $k$. Thus every such progression
has $\asymp_{b,k}P^{23/24}/L^2$ primes with $\Delta(p)\le kP^{7/12}$.

In particular, for each [allowed slope and residue](slope-fibres.md)
$(s,\alpha)$ there are increasing primes $p\equiv\alpha\bmod24$
with $Z_p\to s$ and $\Delta(p)/p^{7/12}\to0$ **simultaneously**.
For $s>1/6$, a fixed winning assignment of finitely many signs gives
a reduced progression on which $Z_p\to s$ by the finite cutoff in
that classification. Apply the second result there. For $s=1/6$ the
only allowed residue is 1 and Section 3 applies directly.
This statement does not assert attainment of either sharp constant
for $\Delta(p)/\sqrt p$.
