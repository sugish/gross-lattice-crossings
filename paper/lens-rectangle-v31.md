# Rectangular difference maps into the larger sphere

Write $S(r)$ for the unit sphere in $\mathbb C^r$ and let $C_N$ be the group
of $N$th roots of unity acting by scalars. Put $X=S(m)/C_N$. We use the
line $\lambda$ over $X$ given by the quotient of $S(m)\times\mathbb C$
under $(x,z)\mapsto(ax,az)$ for $a\in C_N$. Thus $n\lambda$ denotes a
direct sum of $n$ copies. Our $m$ counts complex coordinates, so for
prime $N=p$ the space $X$ is $L_{m-1}$ in the [note on jumps](lens-jumps-v31.md).

**Theorem.** Suppose $N>1$ is odd and $2\le m\le n$. The following are equivalent.

1. There is a continuous map $F:S(m)\times S(n)\to S(n)$ satisfying
   $F(ax,by)=a^{-1}bF(x,y)$ for all $a,b\in C_N$.
2. The complex bundle $n\lambda$ is trivial.
3. For each prime power $p^e\parallel N$,
   $$v_p(n)\ \ge\ e+\left\lfloor\frac{m-2}{p-1}\right\rfloor.$$

Consequently, whenever a continuous solution exists, one can choose a
solution that is unitary linear in the second variable. This is an
existence statement. It leaves the equivariant homotopy classes of
individual solutions open.

## 1. The obstruction from the second scalar action

Fix $q=p^e\parallel N$ and restrict both scalar actions to $C_q$. Let
$G=C_q\times C_q$, with coordinate characters $\alpha,\beta$. The base
$B=S(m)$ is the unit sphere of $m\alpha$. All $K$-groups in this section
are complex and localized at $p$.

By the disk and sphere exact sequence for $m\alpha$ and equivariant
Thom isomorphism,

$$
A=K_G^0(B)_{(p)}
 =R[\beta]/(\beta^q-1),\qquad
R=\mathbb Z_{(p)}[\alpha]/(\alpha^q-1,(\alpha-1)^m).
$$

Indeed, the relative degree-zero map into the representation ring is
multiplication by the Euler class $(1-\alpha)^m$, and the relative
odd group vanishes. We take the Koszul convention in which a character
$\chi$ has Euler class $1-\chi$. See [Segal, §3, Propositions 3.2 and
3.4](https://www.numdam.org/item/PMIHES_1968__34__129_0.pdf#page=13).

**The Thom multiplier is a unit.** For a solution in (1), extend in the
second variable by $(x,ry)\mapsto(x,rF(x,y))$ for $r\ge0$ and unit $y$.
At $r=0$ the value is $(x,0)$. This gives a $G$-map $f$ of disk and
sphere pairs over $B$, from the bundle $V=n\beta$ to $W=n\alpha^{-1}\beta$.
It preserves norms and the zero section. For the Thom generators write
$f^*U_W=uU_V$ with $u\in A$. Restriction along the zero section gives

$$
(1-\alpha^{-1}\beta)^n=u(1-\beta)^n.
$$

Set $\alpha=1$. The polynomial representing $u(1,\beta)-1$ in degrees
less than $q$ vanishes at every nonidentity $q$th root of unity, since
the Euler factor there is nonzero. Hence it is a multiple of
$1+\beta+\cdots+\beta^{q-1}$ over $\mathbb Q$, and the coefficient is
in $\mathbb Z_{(p)}$ by monicity. In particular $u(1,1)\equiv1\bmod q$.
The ring $A$ is finite over $\mathbb Z_{(p)}$, and modulo $p$ both
$\alpha-1$ and $\beta-1$ are nilpotent. Its unique maximal ideal is
$(p,\alpha-1,\beta-1)$, so $u$ is a unit. This argument allows arbitrary
continuous solutions, with no assumption of degree one on a fiber.

**Compare the Adams operation on the two Thom classes.** Set $k=1+q$.
The degree-zero Adams operation $\psi^k$ fixes $A$, since it raises
characters to their $k$th powers. On Thom classes it satisfies

$$
\psi^k(U_E)=\theta_k(E)U_E,\qquad
\theta_k(\chi)=1+\chi+\cdots+\chi^{k-1},\qquad
\theta_k(E\oplus E')=\theta_k(E)\theta_k(E').
$$

These formulas for representations are [Hirata–Kono, §1 and Lemma
2.1](https://ems.press/content/serial-article-files/42121#page=1).
The bundles here are pulled back from representations. We use only
naturality and multiplicativity on relative $K^0$. In particular, applying
$\psi^k$ to $f^*U_W=uU_V$ gives
$\theta_k(W)u=\psi^k(u)\theta_k(V)$ by freeness on $U_V$.
Cancel $u$ to get $\theta_k(W)=\theta_k(V)$.

For $\chi^q=1$ let $S(\chi)=\sum_{i=0}^{q-1}\chi^i$. Then
$S(\chi)^2=qS(\chi)$ and $\theta_k(\chi)=1+S(\chi)$, whence

$$
\theta_k(n\chi)=1+cS(\chi),\qquad c=\frac{(1+q)^n-1}{q}.
$$

Comparing the coefficient of $\beta$ in the free $R$-basis
$1,\beta,\ldots,\beta^{q-1}$ now gives $c(\alpha^{-1}-1)=0$ in $R$.
For odd $p$, raising a unit $1+z$ with $v_p(z)\ge1$ to the $p$th power
increases $v_p((1+z)-1)$ by one, and raising it to a positive exponent
prime to $p$ preserves this valuation. Both statements follow by binomial
expansion. Thus $v_p(c)=v_p(n)$ and

$$
n(\alpha-1)=0\quad\text{in }R. \tag{1}
$$

Keeping the second character until this coefficient comparison is the
key step. Forgetting the second action earlier would lose the coefficient.

## 2. Exact order by a denominator calculation

Put $T=\alpha-1$. We compute the additive order of $T$ in
$R=\mathbb Z_{(p)}[T]/(T^m,(1+T)^q-1)$. Define

$$
D(T)=\frac{(1+T)^q-1}{qT}
    =1+\sum_{i=1}^{q-1}\frac{\binom{q-1}{i}}{i+1}T^i.
$$

The equation $nT=0$ in $R$ is equivalent to
$n\equiv qD(T)H(T)\pmod{T^{m-1}}$ for some polynomial $H$ over
$\mathbb Z_{(p)}$, by cancelling $T$ in the polynomial ring before
truncating. Over $\mathbb Q$ the unique solution of degree at most
$m-2$ is the truncation of $(n/q)D(T)^{-1}$. We therefore need its
coefficients through degree $m-2$ to be $p$-integral.

Write $h=p-1$. For $1\le i<q$, $\binom{q-1}{i}$ is a $p$-unit,
as follows by dividing $(1+T)^q=1+T^q$ by $1+T$ modulo $p$.
Consequently $v_p([T^i]D)=-v_p(i+1)\ge-i/h$. Equality holds precisely
at $i=h$. Indeed, if $a=v_p(i+1)\ge1$, then $i\ge p^a-1\ge ah$,
with both equalities only for $a=1$ and $i=h$.

Expand $D^{-1}=\sum_{j\ge0}(-1)^j(D-1)^j$. In degree $d$ every product
has valuation at least $-d/h$. In degree $d=bh$ the unique product
attaining $-b$ comes from $j=b$ with every degree $h$. This includes
the constant term when $b=0$. Hence the worst valuation through degree
$m-2$ is exactly $-\lfloor(m-2)/h\rfloor$. The order of $T$ is

$$
p^{\,e+\lfloor(m-2)/(p-1)\rfloor}. \tag{2}
$$

Combining equations (1) and (2) proves the implication from condition 1
to condition 3.

## 3. From the local orders to a unitary family

The free action identification [Segal, Proposition 2.1](https://www.numdam.org/item/PMIHES_1968__34__129_0.pdf#page=6)
and the same disk and sphere sequence, now for one copy of the group
$C_N$, give

$$
K^0(X)=\mathbb Z[T]/(T^m,(1+T)^N-1),\qquad T=[\lambda]-1.
$$

At $p^e\parallel N$, factoring $(1+T)^N-1$ by $(1+T)^{p^e}-1$ leaves
a geometric sum with constant term $N/p^e$, a unit after localization
because $T$ is nilpotent. At any prime outside $N$, the factor after
dividing by $T$ is already a unit. Thus equation (2) gives the exact order of
$T$ prime by prime. Condition 3 is equivalent to $nT=0$, since an
element of a finitely generated abelian group is zero if it vanishes
at all primes.

It follows that $n\lambda$ is stably trivial. To cancel a trivial line
from a unitary trivialization of $E\oplus\mathbb C$ with $E$ of rank
$r\ge n$, its last column gives a map $X\to S(r+1)$. It is nullhomotopic
because $2m-1<2r+1$. Pulling back the orthogonal complement of that
column shows that $E$ is trivial. Repetition proves condition 2.

Finally a unitary frame of $n\lambda$ pulls back to $M:S(m)\to U(n)$
with $M(ax)=aM(x)$. The solution $F(x,y)=M(x)^{-1}y$ has the required
transformation law. This completes the cycle of implications.

## 4. Two tests of the criterion

**Equal dimensions.** If $m=n$, choose any $p\mid N$ and put
$v=v_p(n)$. Condition 3 gives $v\ge1$ and $n\le1+v(p-1)$. But
$n\ge p^v\ge1+v(p-1)$, with the last inequality strict for $v\ge2$.
Thus $n=p$, and condition 3 forces $N=p$. Conversely $m=n=N=p$ satisfies it.
This recovers the dimension used for the first interval in the
[note on jumps, §2](lens-jumps-v31.md#2-a-first-interval-of-equality).

**A gap between the tests.** For $N=3,m=6,n=9$ the two input spheres are
$S^{11}$ and $S^{17}$. The ordinary mod 3 Euler test passes since
$(y-x)^9=y^9-x^9=0$ in $\mathbb F_3[x,y]/(x^6,y^9)$, where $x,y$ are
the two character Chern classes. Even the reduced class of the
underlying real plane bundle is killed by $9$.
Indeed write $T=\alpha-1$ and $y=r(T)$ for realification. Complexification
gives $c(y)=\alpha+\alpha^{-1}-2=T^2/\alpha$ and $c(y)^2=-3c(y)$
since $\alpha^3=1$. Now $T^6=0$ gives $9c(y)=c(y)^3=0$, so $18y=0$.
Equation (2) gives exact order $27$ for $T$, hence $27y=0$ and $9y=0$.
In particular the real $J$-class also vanishes after multiplication by $9$.
For comparison see [Kambe–Matsunaga–Toda](https://doi.org/10.1215/kjm/1250524531).
The obstruction in complex $K$-theory survives. No continuous difference map
into $S^{17}$ exists.

## 5. Relation to earlier work and verification scope

[Minowa, Definition 2.7 and Proposition 3.3](https://arxiv.org/pdf/2612.15373#page=6)
uses skew maps and constructs a unitary family for prime order under
$v_p(n)\ge1+\lfloor(m-1)/(p-1)\rfloor$ in our coordinates.
Conjugating one input switches between sum and difference conventions.
For $p-1\mid m-1$ the sufficient exponent there is one larger than the
exact exponent here. The lens space $K$-ring calculation has classical
precedents, including [Kambe, Theorem 1](https://doi.org/10.2969/jmsj/01820135).
[González, Theorems 1.1 and 5.2](https://msp.org/pjm/1996/176-2/pjm-v176-n2-p03-s.pdf)
treats stable homotopy types of stunted lens spaces. Our argument
retains both scalar actions to test the existence of a continuous map.

The proof above is on paper. It uses established equivariant $K$-theory
and makes no claim of bibliographic priority or complete Lean verification.
