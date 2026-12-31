# Unbounded jumps for every fixed odd prime power

**Research draft.** Let $N=p^e$ with $p$ an odd prime and $e\ge1$.
Write $T_N(m)$ for the reduced topological complexity of the scalar
lens space $S^{2m+1}/C_N$ and $\Delta_N(m)=T_N(m)-T_N(m-1)$.
Put $h=2(p-1)$ and $u=\lceil\log_p e\rceil$.

**Theorem.** For integers $a\ge1$ and $B\ge0$,
$$
 a\ge(e+1)B+2e-2+u
 \quad\Longrightarrow\quad
 \Delta_N(p^a)\ge hB+4. \tag{1}
$$
In particular, taking $B=\lfloor(a-2e+2-u)/(e+1)\rfloor$ for large $a$
gives $\Delta_N(p^a)\ge ha/(e+1)-O_{p,e}(1)$. For $e=1$ this recovers
the bound with $B=\lfloor a/2\rfloor$ in the
[note on jumps](lens-jumps-v31.md). A proof without transfer gives
the same conclusion $\Delta_N(p^a)\ge hB+4$ under the stronger hypothesis
$$a\ge(1+eh)B+3e-1. \tag{2}$$

## 1. The common Euler calculation

Set
$$
\begin{gathered}
 q=p^a,\quad C=1+(p-1)B,\quad w=2C-2=hB,\quad K=2q-C,\\
 b=e-1+B,\quad d=a-b,\quad P=p^b,\quad Q=p^d,\quad PQ=q.
\end{gathered}
$$
In either range $d\ge1$, so $C\le p^B\le P<q$. Let $G=BC_N$,
$X=S^{2q-1}/C_N$, $R=\tau_{\le w}\mathbb S$ and
$\xi=\lambda_1^\vee\otimes\lambda_2$ on $G^2$, where the two lines
come from the standard character. Use the same symbols on $X^2$.

The $(w+1)$-skeleton of $G$ is $S^{2C-1}/C_N$. For $B\ge1$, the
[rectangular criterion, §§2–3](lens-rectangle-v31.md), with $m=C$ and
$n=P$, makes $P\lambda$ trivial there because
$$e+\left\lfloor\frac{C-2}{p-1}\right\rfloor=e+B-1=v_p(P).$$
For $B=0$ the skeleton is a circle and the line is trivial there.
The rank-adjusted $R$-line is therefore trivial on the skeleton, and
its nullhomotopy extends since $BGL_1(R)$ is a $(w+1)$-type.
As in [§3 of the note on jumps](lens-jumps-v31.md#3-a-stable-euler-obstruction-with-a-finite-cutoff),
choose the ordinary complex orientation after reduction to $H\mathbb Z$.
Use the multiplicative filtration
$F^iR^n(Y)=\operatorname{im}((\tau_{\ge i}R)^n(Y)\to R^n(Y))$.
Its $i$th quotient is a subquotient of $H^{n+i}(Y;\pi_i R)$,
and $F^{w+1}=0$.

Pull the orientation back along the three characters. On $G^2$ put
$$X_1=e_R(P\lambda_1^\vee),\quad X_2=e_R(P\lambda_2),\quad
Z=e_R(P\xi),\quad E=Z-X_1-X_2.$$
On $X^2$ each $X_i^Q$ vanishes by the dimension $2q-1$ of its factor.
In integral cohomology, writing $x,y$ for the first Chern classes of
$\lambda_1^\vee,\lambda_2$, the image of $E$ is
$$(x+y)^P-x^P-y^P=pH.$$
Every interior coefficient is divisible by $p$, and $H$ is a sum of
positive-degree monomials in $x,y$ with integral coefficients.
Thus $NH=0$, including $H=0$ when $P=1$. It follows that
$(pH)^e=0$ and $E^e\in F^1$. In fact $E^e\in F^2$ since
$H^{2Pe+1}(G^2;\pi_1R)=0$ for a group of odd order and coefficients
zero or of order two.

In the expansion of $Z^{2Q-1}$ on $X^2$, consider a term
$X_1^k X_2^\ell E^j$ with $k,\ell<Q$. Then $j\ge1$.
Whenever $j<Q$, both $k,\ell$ are positive. Write
$\alpha=Q-k$, $\beta=Q-\ell$, so $\alpha+\beta=j+1$ and
$1\le\alpha,\beta\le j$. Put $r=\lfloor\log_p j\rfloor$.
At every cut $r<i\le d$, the two residues sum to
$2p^i-(j+1)\ge p^i$. By Kummer the multinomial coefficient satisfies
$$
v_p\binom{2Q-1}{k,\ell,j}\ \ge\
v_p\binom{k+\ell}{k}\ \ge\ d-r. \tag{3}
$$

## 2. The estimate without transfer

Condition (2) says $d\ge e(w+2)$. Since $E^e\in F^1$, only
$j<e(w+1)\le d<Q$ need be considered. On $G$, multiplication by
$N$ raises filtration by at least one in positive cohomological degree.
Indeed the cyclic resolution shows that $N$ kills every positive-degree
ordinary cohomology group of $C_N$ with trivial coefficients.
Apply this observation on the first factor to $X_1$ before pullback.
With $s=d-r$, the coefficient in (3) puts the term in filtration at least
$$
 \left\lfloor\frac{s}{e}\right\rfloor+
 \left\lfloor\frac j e\right\rfloor
 \ \ge\ \left\lfloor\frac{s+j}{e}\right\rfloor-1
 \ \ge\ w+1,
$$
because $j\ge1+r$ and $s+j\ge d+1$. Hence $Z^{2Q-1}=0$.

## 3. The uniform bound using transfer

Let $T$ be the transfer of $1$ for $EC_N\to G$ and $t=N-T$.
Then $t$ is invariant under automorphisms, lies in $F^1$, and
$Nz=tz$ for positive-degree classes on $G$ by Frobenius reciprocity
and contractibility of the cover. See
[Bakuradze–Priddy, §2](https://arxiv.org/pdf/math/0307182#page=3).
As in [§5 of the note on jumps](lens-jumps-v31.md#5-transfer-and-the-stated-lower-bound),
$$t^s\in F^{hs-1}\quad(s\ge1).$$
Indeed the cyclic resolution for order $N$ gives the action of
$g\mapsto g^v$ in degree $i>0$ by $v^{\lceil i/2\rceil}$.
Choose $v$ primitive modulo $p$. Unless $i\equiv0,-1\pmod h$ the
difference of this scalar from $1$ is a unit modulo $p^e$, so there
are no invariants even in a subquotient. This raises $t$ to $F^{h-1}$.
In the induction the product lies in $F^{hs-2}$, and its leading
class vanishes by the same invariance.

Now (1) gives $d\ge eB+e-1+u$. Since $E^e\in F^2$, only
$j<eC$ can contribute. We have $Q\ge p^{u+B}\ge e p^B\ge eC$,
so (3) applies. Set
$$s=\left\lfloor\frac{d-r}{e}\right\rfloor,\qquad l=\lfloor j/e\rfloor.$$
The coefficient contains $N^s$. We check $s\ge1$ and
$hs-1+2l\ge w+1$ with all rounding included.

* If $r<u$, then $d-r\ge e(B+1)$, so $s\ge B+1$.
* If $r\ge u$, put $v=r-u$. Since $p^u\ge e$,
  $$C>l\ge p^v\ge1+(p-1)v,$$
  so $v<B$. The offset $e-1$ in $d$ gives
  $$s\ge B+\left\lfloor\frac{e-1-v}{e}\right\rfloor
       = B-\left\lfloor\frac ve\right\rfloor\ge B-v\ge1.$$
  Thus $hs-1+2l\ge h(B-v)-1+2+hv=w+1$.

Replacing $N^s X_1$ by $t^s X_1$ on the first factor gives the
required filtration, proving $Z^{2Q-1}=0$ under (1) as well.

## 4. From vanishing to the jump

Since $K=P(2Q-1)+(P-C)$, multiply by the twisted Euler class of
$(P-C)\xi$ to get $e_R(K\xi)=0$ on $X^2$. As in
[the detection argument](lens-jumps-v31.md#3-a-stable-euler-obstruction-with-a-finite-cutoff),
identify infinity with the base point and zero with the other pole.
Fiberwise duality identifies the stable section class with a stable
cohomotopy class of the negative Thom spectrum. The top cell of
$(X^2)^{-K\xi}$ has degree $w$, so this detects the stable Euler class.
The sphere bundle has $(2K-1)$-connected projection and
$4q-2\le4K-3$. Thus [Klein–Williams, Corollary 3.4](https://arxiv.org/pdf/math/0512479#page=10)
gives a unit section. It yields a difference map into $S^{2K-1}$.
The [planner construction in §1](lens-jumps-v31.md#1-from-a-map-to-planners)
works for any odd order since the tie test uses only oddness, and $K>q$.
Consequently $T_N(q-1)\le2K-1=4q-2C-1$.

Since $q=p^a$ doubles without a base-$p$ carry,
$p\nmid\binom{2q}{q}$. [Farber–Grant, Theorem 12](https://arxiv.org/pdf/0706.2497#page=8)
applies to order $p^e$ and gives $T_N(q)=4q+1$ after subtracting one
from the number of domains. This proves $\Delta_N(q)\ge2C+2=hB+4$.

**Formal status.** [The value at the power](../lean/GrossCrossings/Directional/LensOrder33.lean)
is proved in Lean without an additional geometric assumption. The
[linear](../lean/GrossCrossings/Directional/LensRamified33.lean) and
[transfer](../lean/GrossCrossings/Directional/LensVanishPower33.lean)
Euler calculations are formal under their displayed hypotheses.
[Unboundedness](../lean/GrossCrossings/Directional/LensFixed33.lean)
takes `Layers` as an input. The construction of those data remains on
paper. See [the scope guide](lens-checks-v31.md) and the
[extension to all odd orders](lens-odd-v31.md).
