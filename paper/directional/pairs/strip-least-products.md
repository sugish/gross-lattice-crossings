# Semiprimes in every prescribed factor band

This extends the [local supply for the prime switch](strip-least-switch.md#1-local-supply)
up to the square root. We combine a theorem on all short intervals
with one on almost all short intervals. The latter suffices for
**every** product interval because its two factor intervals can
move together.

**Proposition.** Fix $0.376<\beta<\gamma\le1/2$ and

$$
 0<\eta<\max\left\{\frac5{12}(1-\beta),\frac23\gamma\right\}
                  -0.250125.                                      \tag{1}
$$

Put $y=P^{0.749875-\eta}$ and $L=\log P$. For every interval
$J\subset(P,2P]$ with $|J|\asymp y$ we have
$$
 \#\{\ell v\in J:\ \ell,v\ {\rm prime},\
      P^\beta<\ell\le P^\gamma,\ \ell v\equiv3\bmod4\}
       \asymp y/L.                                                \tag{2}
$$
All implied constants may depend on the fixed parameters and
length comparability constants. The upper endpoint $\gamma=1/2$
causes no duplication since $v>P^{1/2}$. One may take $\eta=0.006$
for every fixed band. Indeed the two linear functions of one
variable in (1) intersect at $5/13$ with common value $10/39$,
and $10/39-0.250125>0.006$.

## 1. The bounds needed on single primes

For the upper bound of (2), fix $\ell$. In $J/\ell$ the interval
length $H=|J|/\ell$ is at least a fixed positive power of $P$.
The number of primes there is $O(H/L)$. For instance, use
[the elementary upper sieve](strip-least-small.md#1-the-sieve-estimate-used-here)
on odd integers, at level $H^{1/2}$, with cutoff the first prime
above $H^{1/100}$. The parameter exceeds $20$, each remainder
is $O(1)$, and the primes in question exceed the cutoff.
Summing $1/\ell$ over the prescribed band gives $O(1)$ by
Mertens' theorem.

If $0.250125+\eta<(5/12)(1-\beta)$, select
$\beta<\beta_1<\gamma_1<\gamma$ with
$0.250125+\eta<(5/12)(1-\gamma_1)$. The [all-interval argument
of the switch](strip-least-switch.md#1-local-supply), applied
only on this smaller band, gives the lower bound. It remains to
give a second argument when $0.250125+\eta<(2/3)\gamma$.

For fixed $\epsilon>0$ and $X^{1/3+\epsilon}\le H\le X/2$,
each odd class modulo four contains $\gg H/\log X$ primes in
$(u,u+H]$ for all $u\in[X,2X]$ outside a set of measure
$O_\epsilon(X/\log^2 X)$. To see this apply
[Matomäki, Radziwiłł, Shao, Tao and Teräväinen, *Higher uniformity
of arithmetic functions in short intervals II*, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26)
with $T=0$, $C=1$, $A=2$. By [their convention (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3)
one can restrict to the progression in question. This estimates
the sum of $\Lambda-\Lambda^\sharp$. The approximant in
[(1.1)](https://arxiv.org/pdf/2411.05770v2#page=2) contributes
$H/2+o(H)$ on either class. We give the calculation as in
[Part I, (3.11)](https://arxiv.org/pdf/2204.03754#page=40), keeping
the cutoff $R=\exp((\log X)^{1/10})$ fixed at the dyadic scale $X$.
Apply the same elementary sieve to that class with level $H^{1/2}$
and primes $3\le\ell<R$. For each odd squarefree product $e$ the
count of multiples in the class is $H/(4e)+O(1)$, and the sieve
parameter tends to infinity. The odd-prime product
cancels the odd part of the normalization, leaving $2(H/4)$,
and the accumulated rounding errors after normalization are
$O(H^{1/2}(\log X)^{1/10})=o(H)$. Prime powers of exponent at least
two contribute $O((1+H/\sqrt X)\log^2 X)=o(H)$, by counting each
power separately. This proves the claimed lower bound for primes.

## 2. Moving two short intervals together

Choose $\beta<\beta_1<\gamma_1<\gamma$ with
$0.250125+\eta<(2/3)\beta_1$. Use all disjoint dyadic ranges
$(M,2M]$ contained in $(P^{\beta_1},P^{\gamma_1}]$.
There are $\asymp L$ such ranges. In one range set $N=P/M$,
let $C_J$ be the midpoint of $J$, and put

$$
 H_1=\frac{|J|}{100N},\qquad H_2=\frac{|J|}{100M}.
$$

For $6M/5\le u\le9M/5$ put $w=C_J/u\asymp N$. Every pair

$$
       \ell\in(u,u+H_1],\qquad v\in(w,w+H_2]
$$

has $\ell\in(M,2M]$ and $\ell v\in J$. In fact
$0<\ell v-C_J\le wH_1+uH_2+H_1H_2<|J|/2$.
The strict inequality for $\beta_1$ gives a fixed
$\epsilon>0$ with
$H_1\ge M^{1/3+\epsilon}$ and $H_2\ge N^{1/3+\epsilon}$
uniformly, since $H_1/M=H_2/N\asymp P^{-0.250125-\eta}$
and $N\ge M\ge P^{\beta_1}$. We may reduce $\epsilon$ to
absorb any fixed change in dyadic scale.

Apply Section 1 to the first interval in class $1\bmod4$
and the second in class $3\bmod4$. The exceptional $u$ for
the first have measure $o(M)$. The exceptional $w$ for the
second have measure $o(N)$ by a bounded dyadic covering.
Their preimage in the $u$ variable has measure $o(M)$ since
$|du/dw|\asymp M/N$. Thus for a set of $u$ of measure $\gg M$
both lower bounds hold simultaneously.

Integrating the number of prime pairs over $u$ gives
$\gg M H_1 H_2/L^2$. Each pair contributes to this integral on
a set of measure at most $H_1$, by the condition on $\ell$
alone. Hence there are $\gg M H_2/L^2\gg y/L^2$ pairs in this
range. Summing the disjoint ranges proves (2).

In [Sections 1–3 of the switch construction](strip-least-switch.md), (1) here
therefore suffices in place of its original length constraint.
The single-prime count in each cell still follows from the
all-interval theorem since $0.749875-\eta>7/12$. The comparison
weights and redistribution are unchanged. The rounding error
remains admissible since $1-\eta>0.8756875$.
