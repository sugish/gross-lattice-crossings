# A residue-moment test and its endpoint for unrestricted rough indicators

Use the [quadratic rows](strip-balanced-model.md#1-rows-and-weights)
and the [fixed boxes](strip-least-boxes.md#1-the-rectangles).
All assertions are for sufficiently large $P$. Write
$L=\log P$, $K=|\mathcal R|$, $H=P^{1999/8000}$,
$J=P^{1998/8000}$ and $q=q(r)\asymp P^{1/2}$. Thus
$\mathcal M\asymp KJH$ and $B_P\sim 2P/L$.
Collect **all** the box signs into one coefficient
$$
 D_P(n)=\sum_i\sigma_i
    \#\{(u,v)\in U_i\times V_i:uv=n\},\qquad
 \mathcal F(g)=\sum_{P<n\le 2P}g(n)W_n^{\rm high}.
$$
Here $W_n^{\rm high}$ is the
[original projection](strip-balanced-characters.md#5-a-test-using-only-congruences),
so $\mathcal F(D_P)=F_{\rm high}$ exactly. Each contributing integer
has least prime factor $>P^\epsilon$ and boundedly many divisors in
terms of the fixed $\epsilon$. In particular $D_P$ is bounded, but
the signs and factorizations matter.

We give a sufficient **open** moment estimate just for $D_P$.
We also prove that its exponent is sharp if one retains only
boundedness and rough support, even with support inside the products
of accepted negative boxes. The counterexamples are single indicators
with a minus sign, selected by a further test on the whole integer.
They do not change or refute any estimate for $D_P$ itself.

## 1. The test

On $A_r=(\mathbb Z/q\mathbb Z)^\times$ put
$$
 X_r(t,a)=
 \sum_{\substack{Z_r<n\le Z_r+tY_r\\ n\equiv3\bmod4,\ n\equiv a\bmod q}}
 g(n),\qquad
 (\Pi_r X)(a)=\sum_{b\in A_r} G_q(ba^{-1})X(b)
$$
for $0\le t\le5$, with $Z_r=3q^2$, $Y_r=4qH$.
The moment below averages over **all units** and over the window
endpoint. Write
$$
 \mathcal L_k(g)^k=
 \frac1K\sum_r\int_0^5\frac1{\varphi(q)}
       \sum_{a\in A_r}|(\Pi_r X_r(t,\cdot))(a)|^k\,dt,\qquad
 k_*=\frac{4004}{1999}=2.0030015\ldots .
$$

**Proposition.** For fixed $k\ge1$,
$$
 \frac{|\mathcal F(g)|}{P}
 \ll_k \frac{\mathcal L_k(g)}{H}\,P^{2002/(8000k)} .                \tag{1}
$$
Consequently $\mathcal L_k(D_P)\le H^{1/2}P^{o(1)}$ for **any**
fixed $k>k_*$ would give $F_{\rm high}=o(B_P)$ on the same
sequence of blocks. At $k=k_*$ the bound
$\mathcal L_{k_*}(D_P)=o(H^{1/2}/L)$ suffices.
One can use $X_r(t,a)$ minus its unit-class average in place
of $\Pi_r X_r(t,\cdot)$ in either sufficient hypothesis.

**Proof.** Let $\mathcal J_r$ be the $4H<j<5H$ satisfying the
rounding condition and $(j,q)=1$. There are $O(J)$ per row,
and $a_j=-4j^2\bmod q$ are distinct since $4j^2<q$.
The functions $V_{r,j}$ of the
[projection identity](strip-balanced-characters.md#1-a-projection-identity)
are supported inside $(0,5)$ with uniformly bounded first derivatives.
Integration by parts gives exactly
$$
 \mathcal F(g)=-\frac{P}{\mathcal M}
 \sum_r\sum_{j\in\mathcal J_r}
 \int_0^5 V'_{r,j}(t)\,(\Pi_r X_r(t,\cdot))(a_j)\,dt .
$$
Hölder on these triples $(r,j,t)$, extending the $k$th powers
to all units, proves (1). The resulting exponent at square-root
size is $2002/(8000k)-1999/16000$. It equals $0.0001875$
at $k=2$ and is negative already at $k=641/320$.

For the centred variant, the kernel $C_d/\varphi(q)$ of the
[congruence formula](strip-balanced-characters.md#5-a-test-using-only-congruences)
averages on the subgroup of units that equal $1$ modulo $d$ and
are squares at primes dividing $q$ but not $d$. This follows
directly by CRT. The total number of terms in the Möbius formula
for $\Pi_r$ is $O_\kappa(1)$ since $P^-(q)>P^{\kappa/8}$.
Each subgroup average contracts every $L^k$ norm by Jensen,
and $\Pi_r$ kills constants. This proves the variant.

## 2. The cost of selecting only the sampled residues

Write $\mathcal A_r=\{a_j:j\in\mathcal J_r\}$. Say $g$ is
**selected** if it vanishes off the disjoint windows
$(Z_r,Z_r+5Y_r]$ and within each window is supported on
$n\equiv3\bmod4$ with $n\bmod q\in\mathcal A_r$.
Assume $|g|\le1$ and $P^-(n)>P^\epsilon$ on its support.
Then unconditionally
$$
 \mathcal L_k(g)\ll_{\epsilon,k} \frac H L
           (J/P^{1/2})^{1/k},\qquad
 \mathcal F(g)=\sum_n a_n g(n)+O_\kappa(P^{1-0.1255}).               \tag{2}
$$
In particular every such coefficient passes
$\mathcal L_k(g)\ll_{\epsilon,k} H^{1/2}/L$ for $1\le k\le k_*$,
even with the centred variant of the norm.

For the first assertion, in any unit class the integers in the
window satisfying the two congruences lie in a progression of
step $4q$ and length $5H+O(1)$. Sieve its index by primes
$3\le\ell\le P^\rho$ with $0<\rho<\min(\epsilon,\kappa/8,0.001)$
fixed. One class is forbidden for each such prime.
The [elementary fundamental lemma](strip-least-small.md#1-the-sieve-estimate-used-here)
with $D=P^{0.1}$ gives $O_\rho(H/L+D)=O_\rho(H/L)$ survivors,
since each squarefree progression error is $O(1)$.
Apply the contractions above to $X_r$, supported on $O(J)$
classes. The same argument covers centring.

For the second assertion, $1-\Pi_r$ (with $1$ the identity operator)
is the sum of the terms with $g'\mid q$, $g'\le P^{0.3745}$ in
the same Möbius formula. A coset averaged at $d\mid g'$ has size
$\gg_\kappa q/d$. Each of its elements lies in one fixed unit
class modulo $d$. At most $O_\kappa(1+H/d)$ sampled residues
lie in that coset, by counting square roots at odd prime powers.
Its sampled proportion is thus $O_\kappa((H+d)/q)=O_\kappa(P^{-0.1255})$.
As $|X_r|\ll H$, dropping $1-\Pi_r$ in the integration by parts
costs the stated error. With the identity in place of $\Pi_r$
the congruence fixes $l$ exactly and gives $\sum a_n g(n)$.
A nonunit $j$ cannot contribute to a selected class.

## 3. A local lower bound and a stronger support restriction

**Proposition.** Given any fixed $M>0$, the parameters
$\epsilon,h$ in the box construction can be taken sufficiently
small that there is a selected coefficient $g=-\mathbf1_E$,
supported on $P^\epsilon$-rough composites, with
$$
                         \mathcal F(g)<-M B_P .                    \tag{3}
$$
We can require every $n\in E$ to be a product from an accepted
box of sign $-1$. Thus no bound (1) based on the square-root
moment hypothesis alone at $k\le k_*$ gives the desired
constant in this relaxed class.

**Local calculation without the box restriction.** For every
$j\in\mathcal J_r$ the sum over $l$ with weight $W_2(l/H)$,
restricted to $P^-(N(r,j,l))>P^\epsilon$, is
$\gg H/(\epsilon L)$ for sufficiently small fixed
$\epsilon<\kappa/8$. In fact $N$ is odd, and for each odd prime
$\ell\le P^\epsilon$ exactly one class of $l$ is forbidden
because its slope $-4q$ is invertible. Smooth summation gives
$H/d+O(1)$ for each squarefree intersection of modulus $d$.
Apply the same fundamental lemma with $D=P^{0.1}$ and use
Mertens' product theorem. Its relative sieve error is
$O(\exp(-c_0\,0.1/\epsilon))$, and $O(D)$ is negligible.
To discard primes use the upper bound with a larger fixed
$\epsilon_0<\min(\kappa/8,0.001)$, costing $O_{\epsilon_0}(H/L)$.
Each prime value is bigger than $P^{\epsilon_0}$.
The weighted sum over the allowed $j$ is $\asymp J$ per row:
the multiples of any prime $\ell\mid q$ cost
$O(J/\ell+r)=o(J)$ by the
[period count](strip-balanced-model.md#1-rows-and-weights)
since $(r,q)=1$. Take $E$ to be all selected rough composites.
Now (2) gives (3) by decreasing $\epsilon$.

**Restriction to the products of negative boxes.** Here the lower
bound will be global over the rows. Set $\theta=0.3759$,
$\delta=0.376-\theta$, $t_w=\log w/L$.
Take a sufficiently small fixed $c_0'>0$ below $\delta/1000$,
and a fixed number $N_0$ of scales $c=c_0'2^{-i}$,
$0\le i<N_0$. Choose $\epsilon,h$ smaller than one hundredth
of the smallest $c$, also meeting all requirements in the
[fixed-box construction](strip-least-boxes.md#1-the-rectangles).
Let $\mathcal U_c$ consist of products $u=p y z$ of primes with
$$
 c<t_p\le1.9c,\qquad 2c<t_y\le2.4c,\qquad
 \theta-2.9c<t_z\le\theta-2.5c .
$$
Require $n=uv$ and $P^-(v)>P^{2.6c}$. Then
$$
 \theta+0.1c<t_u\le\theta+1.8c,\qquad
 t_{u/p}\le\theta-0.1c,\qquad t_v\ge 1-\theta-1.8c .
$$
The least factor of $u$ is $p$, strictly below $P^-(v)$ in
logarithmic coordinates by at least $0.7c$. The inequalities
persist on the entire closed grid box, since each coordinate
changes by at most $h$. Hence the pair enters with $\mu(u)=-1$.

For each scale one has, with a positive lower constant
independent of $c$,
$$
 \sum_{u\in\mathcal U_c}\ \sum_{v:\,P^-(v)>P^{2.6c}}a_{uv}
      \gg \frac{P}{cL}\sum_{u\in\mathcal U_c}\frac1u
      \gg \frac{P}{L}.                                             \tag{4}
$$
Indeed sieve $v$ with the fundamental lemma at $D=P^{\delta/2}$.
The main progression mass at odd $d$ for fixed $u$ is $P/(ud)$
by [smooth summation](strip-least-small.md#2-intervals-and-accumulated-errors).
All moduli satisfy $ud\le P^{\theta+1.8c+\delta/2}<P^{0.376}$.
Each $m=ud$ occurs at most $\tau(m)$ times. Thus the
[maximal Type I estimate](strip-least-small.md)
in (1) at the start of that note and the comparison errors
$O(P^{0.250125})$ per occurrence together cost $o(P/L)$.
The relative sieve error is $O(\exp(-c_0\delta/(5.2c)))$,
less than $1/2$ by choosing $c_0'$ small enough.
The three prime bands are disjoint. By Mertens' theorem
the reciprocal sum tends for each fixed $c$ to
$$
 \log(1.9)\log(1.2)\log\!\left(\frac{\theta-2.5c}{\theta-2.9c}\right)
 \gg c .
$$
All limiting arguments here involve just a fixed finite list of
scales chosen before $P$ tends to infinity.

For every representation in (4), $p,y$ are the two smallest
prime factors of $n$. The scale is unique because the $t_p$ bands
are disjoint, and there are at most two choices for $z$ since
$t_z>0.35$. Thus each $n$ is counted at most twice across all
scales. Restricting to selected residues costs $o(P/L)$
by the nonunit estimate above, which saves a fixed power.
Taking $E$ to be the resulting **union of integers**, (2) and
(4) give $-\mathcal F(g)\gg N_0 P/L$, proving (3) on taking
$N_0$ large enough.

This last selection keeps some products and discards others
in the very same boxes. The coefficient $D_P$ instead counts
every factorization specified by the boxes, including positive
terms on the same integers. The counterexample makes no claim
about the moment size or sign for that coefficient.
