# Logarithmic maximum jumps for every fixed odd order

**Research draft, 31 December 2026.** Use scalar actions and reduced
topological complexity. For an odd integer $N>1$, let
$$
T_N(m)=\mathrm{TC}(S^{2m+1}/C_N),\qquad
\Delta_N(m)=T_N(m)-T_N(m-1)\quad(m\ge1).
$$

**Theorem.** For every such fixed $N$,
$$
\max_{1\le m\le Y}\Delta_N(m)=\Theta_N(\log Y).
$$
In particular there are arbitrarily large positive jumps arbitrarily
late. No monotonicity in the order $N$ is assumed.

The proof has two parts. A block on each prime-power cover gives a
short proof of unboundedness. For the rate we use unequal blocks. At the
largest prime factor we avoid carries to force a maximal TC value. At
every other prime we need many carries to lower TC one index earlier.
The smaller prime factors are fixed throughout.

This extends the [prime case](lens-jumps-v31.md) and uses the Euler
calculation of the [prime-power note](lens-prime-power-v31.md).
The argument is on paper with [formal components](lens-checks-v31.md).
The proof of the rate does not require the iterative refinements for
prime order.

A [later argument with joins](lens-sylow-v37.md) uses the same Sylow
principle for a different target. It compares the exact values at all
orders, including even ones. It is currently a paper proof.

## 1. A common obstruction and separate covers

Fix $2\le C<q$ and put $K=2q-C$, $w=2C-2$,
$X=S^{2q-1}/C_N$. On $X^2$ let $\xi=\lambda_1^\vee\otimes\lambda_2$
for the two character lines. We seek a section of $S(K\xi)$.
For each $\ell^e\parallel N$ take the product cover
$$
\pi_\ell:(S^{2q-1}/C_{\ell^e})^2\longrightarrow X^2 .
$$
The standard character restricts to the standard character. Write
$x$ for the stable cohomotopy Euler class of $K\xi$.

Suppose $\pi_\ell^*x=0$ on each cover. By the projection formula
$T_\ell x=0$, where $T_\ell=(\pi_\ell)_!(1)$ has rank
$(N/\ell^e)^2$. These ranks have gcd one since every prime divisor
of $N$ is omitted from one of them. Thus an integral combination
of the $T_\ell$ has rank one. Its difference from the unit is nilpotent
by the multiplicative skeletal filtration on the connected finite
complex $X^2$. The combination is a unit, so $x=0$.
Only the ranks enter Bézout's identity. A transfer need not be a scalar.

Since $4q-2<2(2K-1)$, stable vanishing gives the section. Both steps
also follow from [Crabb, Propositions 4.1 and 4.2](https://arxiv.org/pdf/2208.09637#page=12).
In that formulation apply Proposition 4.1 to each cover first, then
Proposition 4.2 on the base. The same argument needs no agreement
between the orientations chosen on different covers.
For an alternative, obtain a map on each cover first and use
[Baris, Theorem B](https://arxiv.org/pdf/2612.29248#page=3).
Here $C_N^2$ acts freely on the finite source $(S^{2q-1})^2$, the target
is the difference representation sphere $S^{2K-1}$, its connectivity
is $2K-2$, and $4q-2\le 2(2K-2)+1$. The Sylow subgroups are precisely
the products used above. The sphere case of that theorem was already
known to Crabb.

The [planner argument](lens-jumps-v31.md#1-from-a-map-to-planners)
uses $K>q$ and oddness of $N$. It gives $T_N(q-1)\le 2K-1=4q-2C-1$.
If $p\mid N$ and doubling $q$ in base $p$ has no carry, then
$p\nmid\binom{2q}{q}$ and
[Farber–Grant, Theorem 12](https://arxiv.org/pdf/0706.2497#page=8)
gives $T_N(q)=4q+1$ after reduction. In this case
$$\Delta_N(q)\ge 2C+2. \tag{1}$$

## 2. Blocks dividing the dimension parameter

Suppose $\ell^{3eC}\mid q$. Put $b=e-1+C$, $P=\ell^b$, $Q=q/P$.
Then $\ell^{2eC}\mid Q$ since $3eC-b-2eC=(e-1)(C-1)\ge0$.
We have $P\ge C$ and $K=P(2Q-1)+(P-C)$.

For clarity, the local calculation works with **any** $b\ge e-1+C$,
$Q>0$ with $q\le P Q$ and $P(2Q-1)\le K$. On the cover use
$R=\tau_{\le w}\mathbb S$ and the orientation on the classifying space
from [the prime-power calculation](lens-prime-power-v31.md#1-the-common-euler-calculation).
Indeed $b\ge e+\lfloor(C-2)/(\ell-1)\rfloor$ suffices for the skeleton.
Here and below work in even degrees. With $Z=X_1+X_2+E$ denoting the
Euler class of $P\xi$ in that notation, the inputs are
$$
F^{w+1}=0,\qquad E^e\in F^1,\qquad
\ell^s X_1\in F^{\lfloor s/e\rfloor},\qquad X_1^Q=X_2^Q=0.
$$
The first three hold before restriction. For the last statement
$2P Q>2q-1$ on each factor and $R$ is connective.

In the divisible case apply [the calculation without transfer](lens-prime-power-v31.md#2-the-estimate-without-transfer)
with $d=2eC=e(w+2)$. That argument only uses $\ell^d\mid Q$.
In fact a surviving term $X_1^k X_2^l E^j$ has $k,l<Q$,
$k+l+j=2Q-1$, and $1\le j<e(w+1)<Q$. At every cut
$\lfloor\log_\ell j\rfloor<i\le d$ the two residues sum to
$2\ell^i-j-1\ge\ell^i$. Thus its coefficient has valuation at least
$s=d-\lfloor\log_\ell j\rfloor$ and
$\lfloor s/e\rfloor+\lfloor j/e\rfloor\ge w+1$. This gives $Z^{2Q-1}=0$.

Multiply by the twisted Euler class of the remaining
$(K-P(2Q-1))\xi$ **before** invoking detection. The top cell of the
negative Thom spectrum for the full bundle is in degree
$4q-2-2K=w$. Thus $\pi_\ell^*x=0$ by
[stable detection](lens-jumps-v31.md#3-a-stable-euler-obstruction-with-a-finite-cutoff).

**First consequence.** For any $C\ge2$ take $R_0=N^{3C}$ and choose an
odd prime $p\mid N$. Two of the $R_0+1$ sums
$\sum_{i=0}^{j-1}p^i$ for $0\le j\le R_0$ agree modulo $R_0$.
Their positive difference $q$ has only zeros and ones in base $p$.
It is a multiple of $R_0$, hence $q\ge R_0>C$. All local calculations
apply, and (1) proves unboundedness without a distribution theorem.

## 3. Blocks with a remainder

Call a digit in base $\ell$ high if it is at least $(\ell+1)/2$.
Positions start at zero. Put $T=e(w+1)$. Suppose there are integers
$b,H$ with $e+C\le b\le H$, $\ell^{b-1}\ge C$, $\ell^H>T$,
a high digit of $q$ at $b-1$, and at least $T$ high digits at
positions $i\ge2H$.

Write $P=\ell^b$, $q=Pu+v$ with $0\le v<P$, and $Q=u+1$.
The early digit gives $2v\ge P+\ell^{b-1}$. In particular
$$
q<PQ,\qquad K-P(2Q-1)=2v-P-C\ge0.
$$
Use the local inputs of section 2. Consider $k,l<Q$ with
$k+l+j=2Q-1$. We can assume $1\le j<T$ since $E^T=0$.
Write $k=u-\alpha$, $l=u-\beta$, so $\alpha+\beta=j-1$.
For each late position, $r=i-b\ge H$, the digit of $u$ at $r$ is high.
In particular $u\ge\ell^r>T$ and $k>0$. With $M=\ell^{r+1}$,
$$
(k\bmod M)+(l\bmod M)\ \ge\ 2(u\bmod M)-(\alpha+\beta)
  \ \ge\ M+\ell^r-(j-1)\ \ge\ M .
$$
These are distinct carries. Kummer gives
$\ell^T\mid\binom{k+l}{k}$, and $\ell^T X_1=0$ since $T/e=w+1$.
Every term vanishes. Finish with the residual bundle as in section 2.

**Example.** For $N=15,C=2$ take
$q=171875=(21000000)_5=(22201202202)_3$.
The factor $5^6$ divides $q$, and doubling it in base five has no carry.
In base three take $b=3,H=4$. Position 2 and positions 8, 9, 10
are high. Here $T=3$, $P=27$, $u=6365$, $v=20$, and the residual
rank is $11$. Thus $T_{15}(171874)\le687495$ and
$T_{15}(171875)=687501$. The first value is an upper bound.
In `LensWindow35.Window` the field `b` records the early position $b-1$,
so the example has `b = 2`, `H = 4` and `S = {8, 9, 10}`.
[Run the example](LensExample15.lean) from `lean/` after the
[main build](lens-checks-v31.md#replay) with
`lake env lean -DwarningAsError=true ../paper/LensExample15.lean`.
`next171875` proves the exact value without a geometric hypothesis.
`prev171875` and `jump171875` require `Geometry 15 2 171875`.

## 4. Simultaneous digits at logarithmic cost

Let $p$ be the largest prime dividing $N$, and write $e_\ell=v_\ell(N)$.
When $N$ is a prime power the [prime-power bound](lens-prime-power-v31.md)
at successive powers already gives the lower estimate. Otherwise put
$$
B_r=(r+1)/2,\qquad \delta_r=\log_r B_r,\qquad
\eta=\min_{\ell\mid N,\ \ell<p\ \mathrm{prime}}(\delta_p-\delta_\ell).
$$
Then $0<\eta<1$. Indeed for real $x>1$ the derivative of $\delta_x$
has the sign of $x\log x/(x+1)-\log((x+1)/2)$, which starts at zero
and has derivative $\log x/(x+1)^2>0$.

Let $n$ tend to infinity through integers. Put
$$
H=\lfloor\eta n/4\rfloor,\quad A=\lfloor\eta H/2\rfloor,\quad
C=\lfloor cn\rfloor,\quad D=3e_p C,
$$
where $c>0$ is a sufficiently small constant depending only on $N$.
Choose $q=p^D z$, where $z$ has $n$ digits in base $p$, its leading
digit is one, and all other digits are independent and uniform in
$\{0,\ldots,B_p-1\}$. This ensures the conditions at $p$.

Fix a smaller prime divisor $\ell$. For $t=H,n$, any one residue
of $q$ modulo $\ell^t$ has probability at most
$B_p\ell^{-t\delta_p}$. Indeed vary only the bottom
$m=\lfloor t\log_p\ell\rfloor$ digits of $z$. We have $m\le n-1$,
$p^m\le\ell^t$, and $p^D$ is a unit modulo $\ell^t$. Conditional on
all higher digits these $B_p^m$ choices have distinct residues.

* For the early position, at most $\ell^A B_\ell^{H-A}$ residues
  modulo $\ell^H$ have no high digit in $[A,H)$.
* For the late positions, at most
  $\ell^{2H}B_\ell^{n-2H}\sum_{j\le 2e_\ell C}\binom n j$
  residues modulo $\ell^n$ have fewer than $2e_\ell C$ high digits
  in $[2H,n)$. Choose the exceptional positions first. At any
  prescribed position the number of high choices is at most $B_\ell$.

Set $\gamma_\ell=\delta_p-\delta_\ell-\eta(1-\delta_\ell)/2>0$.
The first bad probability is at most $B_p\ell^{-\gamma_\ell H}$.
The second is at most
$$B_p\exp\big(n[h(2e_\ell c)-\gamma_\ell\log\ell]\big),$$
where $h(t)=-t\log t-(1-t)\log(1-t)$.
Here $0<2e_\ell c<1/2$ and we used the binomial theorem with
weight $2e_\ell c/(1-2e_\ell c)$. Choose $c<\eta^2/8$ small enough
that all these exponents are negative. This also makes
$A\ge e_\ell+C$ for all large $n$. No independence between bases is needed.

A union bound gives a good word for every sufficiently large $n$.
Take $b-1$ to be a good early position in each smaller base.
Then $\ell^{b-1}\ge C$, $\ell^H>e_\ell(2C-1)$ and section 3 applies.
Section 2 applies at $p$. Thus (1) holds with $C=\lfloor cn\rfloor$ and
$$p^{n-1}\le q<p^{(1+3e_p c)n}.$$
Taking $n=\lfloor\log_p Y/(1+3e_p c)\rfloor$ proves the lower bound for
every sufficiently large $Y$.

## 5. The upper bound

Choose any prime $p\mid N$. For $i\ge1$, with the dimension index
understood, we have
$$
T_p(i)-1\ \le\ \mathrm{TC}^{\mathcal D}(L_p)
 \ \le\ \mathrm{TC}^{\mathcal D}(L_N)\ \le\ T_N(i).
$$
The two outer comparisons are [Minowa, Proposition 6.3 and Lemma 6.7](https://arxiv.org/pdf/2612.15373#page=17).
For the middle one pull back the open sets along the square of the
covering $L_p\to L_N$. On every component the diagonal condition pulls
back to the diagonal, since the fundamental groups are abelian and the
map on them is injective. This uses Definition 6.2, without assuming
the covering induces an isomorphism.

Put $D=(p^2+p+1)\lfloor\log_p m\rfloor+4p+2$ and $s=m-D$.
For all large $m$ we have $s\ge p^3$.
[Minowa, Corollary 5.4](https://arxiv.org/pdf/2612.15373#page=15)
gives $T_p(j)>4s+1$ at an index $j\le m-1$.
By [monotonicity in dimension, Example 5](https://arxiv.org/pdf/1106.4943#page=7)
both $i=m-1,m$ satisfy $T_N(i)\ge 4s+1$.
Both values are at most $4m+1$ by
[Farber–Grant, Corollary 10](https://arxiv.org/pdf/0706.2497#page=6).
Hence $|\Delta_N(m)|\le 4D$ for large $m$. The finitely many earlier
values do not affect the order of growth.

## 6. Scope of the formalization

[The multiple construction](../lean/GrossCrossings/Directional/LensMultiple34.lean)
and [descent algebra](../lean/GrossCrossings/Directional/LensCovers34.lean)
are formal. [The unboundedness implication](../lean/GrossCrossings/Directional/LensMixed34.lean)
takes local cohomology and geometric comparison data as inputs.
[The window criterion](../lean/GrossCrossings/Directional/LensWindow35.lean)
uses the early remainder and late carries with those data.
The geometric construction, the simultaneous digit count and the
asymptotic comparison are arguments on paper. No priority claim is made.
