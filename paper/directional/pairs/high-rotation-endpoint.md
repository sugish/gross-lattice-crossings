# The length threshold for arbitrary inputs

Use the [rotation notation](high-limit-rotation.md#1-statements) and
[the pooled fourth moment](high-limit-pooled.md). Put
$$
 A_0=P^{0.25025},\qquad J=P^{0.24975},\qquad H=P^{0.249875},
 \qquad L=\log P,\qquad A_0J=P^{1/2}\asymp q .
$$
Write $F_g$ for $F$ with $g$ replacing the prescribed signed
factorization count, and $Q_*$ for $Q$ restricted to a subset of
the primes. In each assertion the inputs can depend on $P,A$ but
are then common to **every** multiplier and row. We count positive
integers $\lambda\le A$. The windows stay fixed.

**Proposition.** Let $1\le A\le P$. There is a negative indicator $g$
such that for $\gg \min(A,A_0)$ positive integers $\lambda\le A$
one has $F_g(\lambda)\le -cP$, for a fixed $c>0$. Restricting $g$
to integers with no prime factor $\le P^\rho$, for sufficiently
small fixed $\rho>0$, gives $F_g(\lambda)\le -c_\rho P/L$ for
$\gg\min(A,A_0)$ multipliers. Thus for the unrestricted example
$$
 \left(\frac1A\sum_{\lambda\le A}|F_g(\lambda)|^2\right)^{1/2}
           \gg P\min(1,\sqrt{A_0/A}),                                \tag{1}
$$
and for the rough example the same holds with an extra $1/L$.
In particular for $A=P^{0.25025+\varepsilon}$,
$0<\varepsilon\le0.0035$, the exponent $\delta=\varepsilon/2$ in
[the pooled estimate](high-limit-pooled.md) is best possible
for arbitrary bounded inputs, even with rough support. Indeed
[the upper-bound proof](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers)
uses only boundedness and independence of the multiplier for the
input to the high projection.

If $1\le A=o(A_0)$, the same construction using the full range
gives $F_g(\lambda)=-(1+o(1))P$ outside $o(A)$ exceptions, or
$F_g(\lambda)\le -c_\rho P/L$ on rough support outside $o(A)$
exceptions. We can also have $Q_*(\lambda)=0$ for **every**
$\lambda\le A$ while retaining the principal term $(1+o(1))B_P$
uniformly there.

These are statements about the strength of bounds uniform in the
inputs. They give no counterexample for all primes or the fixed
signed rectangles. In particular the multiplier one remains open
for the original inputs.

## 1. The occurrence counts

Take an auxiliary integer $1\le B\le\min(A,A_0)$.
In a row write $a_j=-4j^2\bmod q$ for $j\in\mathcal J_r$ with
the rounding and unit restrictions, and $G=(\mathbb Z/q\mathbb Z)^\times$.
For $b\in G$ put
$$
 N_{r,B}(b)=\#\{(\lambda,j):1\le\lambda\le B,\ j\in\mathcal J_r,
                                     \ \lambda a_j=b\bmod q\}.
$$
In the enlarged window $Z_r<n\le Z_r+5Y_r$, take only $n\equiv3\bmod4$
with $(n,q)=1$. For such $n$ write $s_n=(n-Z_r)/Y_r$ and
$$
 h_\lambda(n)=\sum_{j\in\mathcal J_r}
      V_{r,j}(s_n)\mathbf1_{n\equiv\lambda a_j\bmod q}.
$$
All other entries are zero. The windows are disjoint. Write
$h_\lambda^+$ for the result of replacing the congruence by
$G_q(n(\lambda a_j)^{-1})$ from [the projection formula](strip-balanced-characters.md#5-a-test-using-only-congruences),
with zero on nonunit multipliers in that row. Put
$h_\lambda^-=h_\lambda-h_\lambda^+$. Then
$F_g(\lambda)=(P/\mathcal M)\sum_n g(n)h_\lambda^+(n)$.
Let $E$ consist of all the above window entries with $N_{r,B}(n\bmod q)>0$.
Each residue occurs $O(H)$ times, so $|E|\ll KBJH$ where $K$ counts rows.

Uniformly for $1\le\lambda\le P$ the total raw mass satisfies
$$
 \sum_n h_\lambda(n)=(1+o(1))\mathcal M,\qquad
 \sum_{n\ {\rm rough}}h_\lambda(n)\gg\mathcal M/L.
                                                                    \tag{2}
$$
Indeed all but $o(K)$ rows are units for each such $\lambda$ by
[the root count](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers).
In a unit row the $j$ give distinct residues, and each $j$
samples $W_2$ on a grid of step $4q/Y_r=1/H$. Thus the sum of
its raw weights is $W_1(j/H)(H+O(1))$. Use the period and unit
counts in [the principal term](high-limit-rotation.md#3-two-other-moments-and-the-principal-term).
For the lower bounds use fixed subintervals on which $W_1,W_2$
are each bounded below by a positive constant. There are $\gg J$
allowed $j$ in the first. In the second each progression has
$\gg H/L$ rough integers. To see this apply
[the two-sided elementary sieve](strip-least-small.md#1-the-sieve-estimate-used-here)
at level $P^{0.1}$ to the progression of step $4q$ with cutoff
the first prime above $P^\rho$. Choose $\rho<\kappa/8$ sufficiently
small that the relative sieve error is below $1/2$. Each odd
squarefree sieve divisor sees density its reciprocal with $O(1)$
error, since it is coprime to $4q$. Thus the accumulated progression
error $O(P^{0.1})$ is negligible, and the main term has order $H/L$.
The upper bound $O(H/L)$ holds equally over the entire window
in each unit class with the specified residue modulo four.

## 2. Bounding the low projection on the selected entries

For $d\mid q$ write $\Pi_d$ for the
operator on $G$ with kernel $C_d/\varphi(q)$ in the projection
formula. Its entries are nonnegative. It retains precisely the
characters with $\operatorname{cond}(\chi^2)\mid d$. The low
projection is a signed sum of $O_\kappa(1)$ such operators with
$d\le P^{0.3745}$, by Möbius inversion. Write $(E_*,H_*)$ for
either $(E,H)$ or the rough part of $E$ paired with $H/L$. Then
in each row
$$
 \sum_{\lambda\le B}\ \sum_{n\in E_*\ {\rm in\ the\ row}}|h_\lambda^-(n)|
 \ll H_*\sum_d \sum_{b\in G}N_{r,B}(b)(\Pi_dN_{r,B})(b).
$$
Indeed the counting function dominates the indicator of its
support, the weight is bounded, and the positive kernels allow
the sum over $\lambda$ inside each operator. Each residue occurs
$O(H_*)$ times by the progression bounds above.

For each $d$ the inner sum is bounded by $O_\kappa(d/q)$ times
the number of pairs of occurrences with
$\lambda j^2\equiv\lambda'j'^2\bmod d$, by the formula for $C_d$.
For a unit $a\bmod d$ denote by $l_a$ the shortest nonzero sup
length in the lattice $u\equiv av\bmod d$. By
[the elementary lattice count](high-upper-crt.md#3-short-directions-and-unit-conditions),
$$
 \#\{a:l_a\le Z\}\ll Z^2P^{o(1)},\qquad
 \#\{1\le u,v\le B:u\equiv av\bmod d\}
             \ll B^2/d+B/l_a .
$$
In the second bound the count is zero if $l_a>B$, so no extra
constant is needed. Both bounds also hold at $d=1$.
For $a=(j'/j)^2\bmod d$ the multiplicity of any one $a$ among
the $O(J^2)$ pairs of indices is $O(P^{o(1)}J(1+H/d))$ by fixing
$j$ and counting unit square roots. Hence
$$
 \sum_{j,j'\in\mathcal J_r}\frac1{l_{(j'/j)^2}}
                  \ll P^{o(1)} J^{3/2}\sqrt{1+H/d}.
$$
Indeed the pairs with $l_a\le Z$ number at most
$P^{o(1)}\min(J^2,Z^2J(1+H/d))$. Sum dyadically after dividing
by $Z$. It follows that
$$
 \frac1{BJ}\sum_b N_{r,B}(b)(\Pi_dN_{r,B})(b)
 \ll \frac{BJ}q +P^{o(1)}\frac{\sqrt{J(d^2+dH)}}q
 \ll \frac{B}{A_0}+P^{-0.000625+o(1)}.                               \tag{3}
$$
The first term has no subpower loss. It uses the absolute constant
in the lattice term $B^2/d$, the bound $O(J^2)$ for the full number
of pairs and the bounded number of prime factors of $q$. For the
second, $0.3745+0.24975/2-0.5=-0.000625$.

## 3. Choosing the number of multipliers

Put $g=-\mathbf1_{E_*}$. For $\lambda\le B$ the entire raw
contribution on the chosen support, before the minus sign, is
$$
 \frac P{\mathcal M}\sum_{n\in E_*}h_\lambda(n)\gg P H_*/H
$$
by (2). For $E_*=E$ it is $(1+o(1))P$. Since
$\mathcal M\asymp KJH$, (3) bounds the corresponding average
absolute low projection by
$$
 \frac P{B\mathcal M}\sum_{\lambda\le B}\sum_{n\in E_*}|h_\lambda^-(n)|
 \ll \frac{P H_*}H\big(B/A_0+P^{-0.000625+o(1)}\big).
$$
Take $B=\max(1,\lfloor\tau\min(A,A_0)\rfloor)$ with $\tau>0$
fixed sufficiently small. The last bound is less than a quarter
of the lower bound on the raw contribution for large $P$.
By Markov's inequality at least half the multipliers up to $B$
have low contribution at most half that lower bound.
This gives (1) and the two stated counts.

If $A=o(A_0)$ use $B=\lfloor A\rfloor$ instead. Now the low
contribution is $o(P H_*/H)$ outside $o(A)$ exceptions, which
gives the stronger claims for $F_g$. Remove all primes in $E$
to define $Q_*$. Its raw congruence counts none at any
$\lambda\le A$. In each window the number of primes removed
is $O(BJH/L)=o(Y_r/L)$ by the rough progression upper bound.
Thus the principal main term persists by the argument of
[the one-multiplier example](high-multiplier-limit.md).
For instance, taking $A=A_0/L$ gives at least $\lfloor A_0/L\rfloor$
exceptional multipliers in any longer initial range up to $P$,
with the same uniform principal asymptotic there.

## 4. Fixed powers of the multiplier

All the constructions and lower bounds also hold with $\lambda=k^i$
for any one fixed positive integer $i$, counting $1\le k\le A$ and
constructing $E$ using $1\le k\le B$. Being a unit depends only on
$k$, so (2) and the principal-term estimate still hold. In (3) the
possible ratios $a=k/k'\bmod d$ now satisfy
$a^i=(j'/j)^2\bmod d$. There are $O_{i,\kappa}(1)$ roots, since all
prime factors of $d$ eventually exceed $i$, so that each unit root
lifts uniquely. For fixed $a$ the same square-root count applies to
$j'/j$, and hence the same bound for the sum of $1/l_a$ holds.
This gives in particular the matching lower exponent for the high
projection in [the square-multiplier estimate](high-lower-square.md).
