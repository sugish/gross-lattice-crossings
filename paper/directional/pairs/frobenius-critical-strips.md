# A strip-count proof of the logarithmic lower bound

Use the notation of [the critical moment note](frobenius-critical.md).
For every $n\ge2$ and every $q\ge2$ we prove
$\mathbf E_q Z^n\gg_n\log q$. We use only the positive-representation
bound $3fD\ge q$ from [the tail note](frobenius-tail.md), a divisor
estimate, and finite counts. A sample is allowed to contribute more
than once.

## Counting a strip

Write $[u]_q$ for the least nonnegative residue. For $0\le t<q$ and
an integer $1\le L<q$, put

$$
 S(t,L)=\{a\in[1,q]\cap\mathbf Z:1\le[ta]_q\le L\},\qquad k=(t,q).
$$

If $d\mid q$ and $g=(td,q)$, then
$d\,\#(S(t,L)\cap d\mathbf Z)=g\lfloor L/g\rfloor$.
Indeed, substitute $a=du$. Over $1\le u\le q/d$ each multiple of $g$
modulo $q$ occurs $g/d$ times, since the period is $q/g$.
In particular $s=\#S(t,L)=k\lfloor L/k\rfloor$. As $k\mid g$, the
largest multiple of $g$ at most $L$ is at most $s$, so the number
of multiples of $d$ in the strip is at most $s/d$.

For $k\le L$, we have $s\ge L/2$. The proportion in $S(t,L)^n$ lost
by imposing $\gcd(a_1,\ldots,a_n,q)=1$ is at most
$\sum_{d=2}^\infty d^{-n}\le1/4+\int_2^\infty x^{-2}\,dx=3/4$.
For $L\ge q^{1/4}$, the proportion of $t$ with $k>L$ is at most
$\sum_{d\mid q,\ d>L}1/d\le\tau(q)/L$. This is at most $1/2$ for
large $q$. For example $\tau(q)\le C q^{1/8}$ follows from
$e+1\le 2^e\le p^{e/8}$ for $p\ge256$, absorbing the finite product
of $\sup_{e\ge0}(e+1)p^{-e/8}$ over smaller primes into $C$.

For each primitive sample $a$ let $N_L(a)$ count the $t$ for which
all coordinates of $a$ belong to $S(t,L)$. Thus, for large $q$,

$$
 \sum_a N_L(a)\ge 2^{-n-3}qL^n,\qquad q^{1/4}\le L\le q^{1/3}. \tag{1}
$$

## Controlling multiplicity

Put $a_i^*=\max(a_i,q-a_i)$. This preserves primitivity, and the
map $a\mapsto a^*$ has fibers of size at most $2^n$. Put
$B(a)=6f(a^*,q)/q^2$. We claim $N_L(a)\le B(a)L$ for $L\le q^{1/3}$.

For each counted $t$, the vector $w(t)=([ta_i]_q)_i$ lies in
$[1,L]^n$. Distinct $t$ give distinct vectors since $a$ is primitive
modulo $q$. All two-row minors formed from two such vectors are
multiples of $q$ and have absolute value at most $L^2<q$, so vanish.
If the set is nonempty, choose a coordinate $i$ maximal on one vector.
It is maximal on every vector and on every absolute difference, since
the vectors lie on one positive ray. Adjoin the zero vector.

For any two distinct vectors in this augmented set, change the signs
of their difference in the coordinates where $a_i^*=q-a_i$. The
resulting nonzero vector is a multiple of $a^*$ modulo $q$.
If the difference in the maximal coordinate has absolute value $h$,
then $D(a^*,q)\le 2h/q$ and $3f(a^*,q)D(a^*,q)\ge q$. Thus
$B(a)h\ge1$. Ordering the projected points from $0$ to at most $L$
gives the claim.

Let $\mathcal L$ consist of powers of $8$ in $[q^{1/4},q^{1/3}]$.
For fixed $a$, if any layer contributes, write $L_0$ for the first.
Then $B(a)L_0\ge1$ and

$$
 \sum_{L\in\mathcal L}\frac{N_L(a)}{L^n}
 \le \frac{B(a)L_0^{1-n}}{1-8^{1-n}}
 \le 2B(a)^n
 \le \frac{2\cdot 6^n}{q^{n-1}} Z(a^*,q)^n. \tag{2}
$$

The final inequality uses $\prod_i a_i^*\le q^n$.
Summing (1) with weights $L^{-n}$, interchanging the sums, and applying
(2) with the fiber bound yields

$$
 2^{-n-3}q\#\mathcal L
 \le 2^{n+1}6^n q^{1-n}\sum_a Z(a,q)^n
 \le 2^{n+1}6^n q\,\mathbf E_q Z^n.
$$

If $m=\lfloor\log_{8^{12}}q\rfloor$, all exponents from $3m+3$
through $4m$ give admissible layers. There are at least $m-2$,
which proves the logarithmic lower bound for large $q$.
The remaining moduli are covered by $Z\ge1$.

## Formal proof

For the estimate on the proportion of bad multipliers, the Lean proof
uses [FrobeniusMany.many](../../../lean/GrossCrossings/Directional/FrobeniusMany.lean)
in place of the divisor estimate. The prime-band comparison at exponent
two, the bound $P(2,q)\le 2\omega(q)$ and $2^{\omega(q)}\le q$ give
$\sup_{u\ge1}u^2\Pr(\log k\ge u)\ll\log q$. At $u=(\log q)/4$ this
bounds the discarded fraction by $O(1/\log q)$. The final theorem is
[FrobeniusMomentLower.lower](../../../lean/GrossCrossings/Directional/FrobeniusMomentLower.lean).
