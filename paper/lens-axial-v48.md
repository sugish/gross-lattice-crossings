# A relative Euler obstruction for axial maps of odd lens spaces

**Research note v48.** This answers the first question in [v47](minowa-next-v47.md).
The result and its proof are given here on paper. The proof uses ordinary integral
cohomology of a pair and two mod-$p$ reduced powers. It does not assume the
Brown–Peterson calculation in [Minowa, Lemma 5.1](https://arxiv.org/pdf/2612.15373#page=12).

Write $L_p^{2a+1}=S^{2a+1}/\mu_p$ for the scalar lens space, where $p$ is an
odd prime and $\mu_p$ denotes the group of complex $p$th roots of unity.
An axial map here induces addition on the fundamental groups, identified with
$\mathbb Z/p$ by the scalar covers. Write $T_p(m)=\mathrm{TC}(L_p^{2m+1})$
in the reduced convention and $\Delta_p(m)=T_p(m)-T_p(m-1)$.

There is **no** axial map
$$
L_5^{249}\times L_5^{249}\longrightarrow L_5^{441}.
$$
Consequently the least target index is at least $221$, $T_5(124)\ge442$,
and $\Delta_5(125)\le59$. The target of dimension $443$ passes all the
equations used in this note. Its existence remains open here.

## 1. A one-carry obstruction

**Theorem.** Let $u,v,c$ be positive integers satisfying
$$
\max(u,v)<c\le u+v-1,\qquad
\nu_p\binom{c-1}{u-1}=1.
$$
Set
$$
a=up^2-1,\qquad b=vp^2-1,\qquad K=cp^2-p+1.
$$
On $L_p^{2a+1}\times L_p^{2b+1}$ let $\lambda_1,\lambda_2$ be the two
tautological lines pulled back from the corresponding projective spaces.
Then $(\lambda_1\otimes\lambda_2)^{\oplus K}$ has no nowhere-zero section.
In particular, there is no axial map into $L_p^{2K-1}$.
For $a=b$ we have $T_p(a)\ge 2K$.

We first derive necessary equations for a section. We then obtain a
contradiction from two of their coefficients. Section 4 gives the topological
consequences and Section 5 determines exactly where these equations stop
detecting nonexistence in the power family.

## 2. Integral lifting and separate power equations

This step works for any $a,b\ge1$ and $K>\max(a,b)$.
Over $M=\mathbb CP^a\times\mathbb CP^b$ denote the two tautological lines by
the same symbols as their pullbacks. Put
$$
x=c_1(\lambda_1),\quad y=c_1(\lambda_2),\quad z=x+y,\quad
R=\mathbb Z[x,y]/(x^{a+1},y^{b+1}).
$$
Use polynomial degree one for $x,y$, so that $R_j=H^{2j}(M;\mathbb Z)$.
For $i=1,2$ let $D_i,S_i$ be the disk and circle bundles of
$\lambda_i^{\otimes p}$. Form the fiber products over $M$
$$
E=D_1\times_M D_2,\quad F_1=S_1\times_M D_2,\quad
F_2=D_1\times_M S_2,\quad B=F_1\cap F_2.
$$
The map on each unit sphere given by $v\mapsto v^{\otimes p}$ identifies
$B$ with the product of lens spaces. The space $E$ retracts onto $M$.

Suppose $V=(\lambda_1\otimes\lambda_2)^{\oplus K}$ has a nowhere-zero
section over $B$. Extend it over $E$, allowing zeros. For instance, embed
$V$ as a summand of a trivial bundle, extend the coordinates from the closed
subset $B$ and project back. Pulling the integral Thom class of $V$ back by
this extension gives
$$
\eta\in H^{2K}(E,B;\mathbb Z)
$$
with absolute image $z^K$. The extension is homotopic as an absolute section
to the zero section.

The relative Mayer–Vietoris sequence for the two faces has the segment
$$
H^j(E,F_1\cup F_2)\longrightarrow
H^j(E,F_1)\oplus H^j(E,F_2)\longrightarrow
H^j(E,B)\longrightarrow H^{j+1}(E,F_1\cup F_2).
$$
The faces have collars, so the sequence applies (one can also use a
triangulation compatible with the faces). Choose signs so that the middle
map is addition. The first two terms identify by Thom isomorphisms with
$H^{j-4}(M)$ and two copies of $H^{j-2}(M)$, respectively. Indeed the
fiberwise bidisk with its boundary is the disk pair of the direct sum,
using the maximum norm. Write $\tau_i$ for the two degree-two Thom classes.
The product Thom class restricts to $\tau_1\,p y$ on the first pair and to
$p x\,\tau_2$ on the second, by setting the other disk coordinate equal to
zero. Thus the first arrow in these coordinates is $h\mapsto(pyh,-pxh)$.

For $j=2K$ the last group is zero by parity. Hence
$\eta=\tau_1 F+\tau_2 G$ in the relative group for some $F,G\in R_{K-1}$.
Passing to absolute cohomology gives
$$
p(xF+yG)=z^K. \tag{1}
$$
Over $\mathbb F_p$ the first arrow is zero in every degree. In particular
the two Thom summands inject jointly, even in the target degrees of the
Steenrod operations.

Write $w=p-1$ and $\mathcal P=\sum_{j\ge0}\mathcal P^j$ for the total
reduced power. From here on, operations and coefficient comparisons of
powers are over $\mathbb F_p$. For a complex line with Thom class $\tau$
and first Chern class $t$, instability gives
$\mathcal P^1\tau=\tau^p=\tau t^{p-1}$ and all higher powers vanish.
Here $\tau^2=\tau t$ follows by forgetting the relative condition in one
factor of the cup product. The Cartan formula for the product Thom class
and naturality along the extension give
$$
\mathcal P(\eta)=(1+z^w)^K\eta,\qquad
\mathcal P(\tau_i)=\tau_i.
$$
The latter identity uses $c_1(\lambda_i^{\otimes p})=0$ modulo $p$.
By the joint injection, each $H=F,G$ must therefore satisfy
$$
\mathcal P^j H=\binom Kj z^{wj}H\quad (j\ge1)
\qquad\text{in } R/pR. \tag{2}
$$
These equations involve the reductions of the **same integral lifts** as
in (1). Working only with the absolute Euler class on the lens product
would discard the division by $p$ in (1).

## 3. The two reduced powers

Return to the theorem's parameters and let
$$
L=a+b-K+1=(u+v-c)p^2+p-2.
$$
We have $pw\le L\le\min(a,b)$ since $u+v-c\ge1$ and $K>\max(a,b)$.
Write
$$
H=\sum_{i=0}^{L}(-1)^i h_i x^{a-i}y^{b-L+i}
\quad(H=F,G)
$$
with coefficients $f_i,g_i$ respectively. Comparing the coefficient of
$x^{a-i}y^{b-L+i+1}$ in (1) yields the integer identities
$$
g_i-f_{i+1}=(-1)^i\binom K{a-i}/p
\qquad (0\le i<L). \tag{3}
$$
In particular the indicated divisions are exact if a section exists.

**First power.** Work modulo $p$. Put $D_i=h_i-h_{i+w}$ for $0\le i\le L-w$.
In (2) for $j=1$ compare the coefficient of $x^{a-i}y^{b-L+i+w}$,
removing the sign $(-1)^i$. On the left it is
$(i+1)h_i-i h_{i+w}$, since $b-L\equiv1$ and $a-w\equiv0$ modulo $p$.
On the right $K\equiv1$ and $\binom wj\equiv(-1)^j$, so we obtain
$$
iD_i=\sum_{j=1}^{w}h_{i+j},\qquad
(i+2)D_{i+1}=iD_i. \tag{4}
$$
The second identity follows by subtraction whenever both indices are in
range. Starting at each multiple of $p$ and iterating through the invertible
coefficients gives
$$
D_i=0\qquad (i\bmod p\in\{1,\ldots,p-2\}).
$$
Also $\sum_{\ell=1}^w h_\ell=0$ by setting $i=0$ in (4).

**Power of index $p$.** In (2) for $j=p$, compare the coefficient of
$x^a y^{b-L+pw}$. In the Cartan expansion the term taking power $j$ on
the $x$ factor contains $\binom{a-wj}j h_{wj}$ for $0\le j\le p$.
The sign is positive since $w$ is even. For $1\le j<p$ the top entry
has units digit $j-1$ in base $p$. For $j=p$ the top entry is congruent
to $p-1$ modulo $p^2$. By Lucas' theorem all those terms vanish. The
remaining term is $\binom{b-L}p h_0$.
Since $b-L=K-a-1\equiv K\bmod p^2$, its binomial coefficient equals
$\binom Kp\equiv-1\bmod p$. On the right
$z^{pw}=(x^p+y^p)^w$ and the signs $(-1)^{p\ell}$ cancel those of
$\binom w\ell$. Cancelling the nonzero factor and the term at zero gives
$$
\sum_{\ell=1}^w h_{p\ell}=0.
$$
The steps from $\ell$ to $p\ell$ in increments of $w$ start at residues
$\ell,\ell-1,\ldots,1$ modulo $p$. Every corresponding $D_i$ vanishes by
(4), with the sole possible exception $D_w$ when $\ell=w$.
Subtracting the two vanishing sums thus gives $D_w=0$ as well.

**Integral contradiction.** Compare (3) at $i=p-2$ and $i+w=2p-3$.
The two left sides are equal modulo $p$, by $D_{p-2}=0$ for $G$ and
$D_w=0$ for $F$. Put
$$
r_0=a-(p-2)=(u-1)p^2+(p-1)p+1,\qquad
r_1=a-(2p-3)=(u-1)p^2+(p-2)p+2.
$$
Then $K-r_0=(c-u)p^2$ and $K-r_1=(c-u)p^2+p-1$. Adding $r_0$ to its
complement gives no carries below the $p^2$ place. For $r_1$ there is one
carry out of the units place and none into the $p^2$ place. In both cases
the remaining addition is $(u-1)+(c-u)=c-1$, with exactly one carry by
hypothesis. Kummer's theorem gives
$$
\nu_p\binom K{r_0}=1,\qquad \nu_p\binom K{r_1}=2.
$$
After division by $p$ in (3) one right side is a unit and the other is
zero modulo $p$. This proves the section obstruction.

## 4. Axial maps, motion planners and powers

The product of the two scalar covers gives, by multiplication of their
structure groups, a principal $\mu_p$ cover classified by addition.
Its associated tautological line is $\lambda_1\otimes\lambda_2$.
For an axial map the pullback of the target sphere cover has the same
classifying homomorphism and hence is isomorphic to this cover. The target
tautological line has a nowhere-zero section of its $K$-fold sum given on
a unit representative $v$ by $(\overline v_j v)_{j=1}^K$. This descends
under scalar multiplication. Pullback contradicts Section 3.

Here is a direct proof of the reduced TC consequence when $a=b$. If
$T_p(a)\le 2K-1$, cover the product by $2K$ open sets admitting continuous
motion planners. Each planner lifts paths from a chosen unit representative
of the starting point to a unit representative of the endpoint. The resulting
map of the two lines sending one representative to the other is independent
of the choice, since replacing the first by a $p$th root multiple multiplies
the second by the same root. By continuous path lifting this defines a
continuous local unit section of $\lambda_1^\vee\otimes\lambda_2$.
On overlaps the ratio of any two such sections belongs to $\mu_p$.

Weight these sections by a subordinate partition of unity, extending the
weighted sections by zero. Add them in pairs to make $K$ components.
If either weight in a pair is positive the sum cannot vanish, as the two
unit vectors would have to be opposite and $-1\notin\mu_p$. At each point
some weight is positive. Thus the resulting $K$-tuple is nowhere zero.
Conjugating the first input pulls the dual line back to the tautological
line, contradicting Section 3. This proves the theorem and explains the
factor $2$ without assuming a stronger comparison with the axial index.
See also [González, Velasco and Wilson, equation (2)](https://arxiv.org/pdf/1111.4669#page=2).

**Corollary.** For $Q=p^A$, $A\ge3$, and $P=p^{A-1}$,
$$
T_p(Q-1)\ge 4Q-2P-2p+2,\qquad \Delta_p(Q)\le 2P+2p-1.
$$
Take $u=v=p^{A-2}$ and $c=2u-p^{A-3}$. The addition
$(u-1)+(p-1)p^{A-3}$ has exactly one carry, and $K=2Q-P-p+1$.
For the second inequality use $T_p(Q)=4Q+1$ from
[Farber and Grant, Theorem 13](https://arxiv.org/pdf/0706.2497#page=8)
after conversion to reduced TC.

| $p$ | $A$ | $Q-1$ | excluded target dimension | lower bound for $T_p(Q-1)$ | upper bound for $\Delta_p(Q)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 26 | 85 | 86 | 23 |
| 5 | 3 | 124 | 441 | 442 | 59 |
| 7 | 3 | 342 | 1261 | 1262 | 111 |

For $p=5$, $K=221$ and $L=28$. Equations (4) give $g_3=g_7$,
while the power of index $5$ gives $f_4=f_8$. The two binomial coefficients
in (3) have lower indices $121$ and $117$. Their valuations are $1$ and
$2$, respectively. These few entries suffice to decide the question.
At $A=3$ and $p\ge5$ this excludes the very next target index after the
one excluded in the [v45 family](minowa-ideas-v45.md). For large $A$ the
bound here is weaker than the logarithmic estimates there.

## 5. Sharp stopping point of equations (1) and (2)

For the power family, the test fails to obstruct **every larger target**.
This statement concerns solvability of the equations. It gives no section.

Keep $Q,P$ as in Section 4 and now let $K=2Q-P-d$ for any integer
$d\le p-2$. In $R=\mathbb Z[x,y]/(x^Q,y^Q)$ put $M_0=x^{Q-P}y^{Q-P}$.
Then
$$
z^{2Q-2P}\equiv\binom{2p-2}{p-1}M_0\pmod{p^2 R}.
$$
Indeed write $z^P=x^P+y^P+pE_0$ and raise to the power $2p-2$.
The constant term in $E_0$ has only the indicated surviving monomial.
In the linear term the only potentially surviving coefficients from
$(x^P+y^P)^{2p-3}$ are $\binom{2p-3}{p-2}$ and $\binom{2p-3}{p-1}$,
both divisible by $p$. All higher terms already have a factor $p^2$.

Let $C=\binom{2p-2}{p-1}/p$ and take
$$
F_0=G_0=C M_0 z^{P-d-1}\in R_{K-1}.
$$
The congruence multiplied by $z^{P-d}$ gives (1) modulo $p^2$.
Every monomial of positive degree in $R$ is divisible by $x$ or $y$,
so write $z^K-p(xF_0+yG_0)=p^2(xU+yW)$ and set
$F=F_0+pU$, $G=G_0+pW$ to solve (1) exactly.

Over $\mathbb F_p$, $\mathcal P(M_0)=M_0$ since $Q-P=(p-1)P$ and
any positive contribution increases an exponent by at least $wP$.
Also $M_0 z^P=M_0(x^P+y^P)=0$. As $P-d-1+w\ge P$, every positive
power term in $\mathcal P(F_0)=F_0(1+z^w)^{P-d-1}$ vanishes. So does
each right hand side of (2). The same holds for $G_0$, and these reductions
are unchanged by the integral correction.

Conversely, at $d=p-1$ Section 3 rules out such a pair. Any solution
at a smaller $K$ would give a solution at the next $K$ by multiplying
both entries by $z$ and using $\mathcal P(z)=z(1+z^w)$. Thus for
$K>Q-1$ the system (1)–(2) is solvable exactly when $K>2Q-P-p+1$.
A stronger bound by this route requires additional information about
the relative Euler class beyond these equations.
