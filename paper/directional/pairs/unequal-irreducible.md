# Irreducibility of every admissible octic

Let $t=\pm1$, and let $D$ be a positive multiple of four. Set

$$
 G(T)=13T^4+2T^2-3,\qquad
 F(T)=G(T)^2+4(T+t-D)G(T)-12(T+t)^2 .
$$

**Theorem.** The polynomial $F$ is irreducible over $\mathbb Q$
except at $(t,D)=(1,4)$, where $F(1)=0$.

This is unconditional. Since $F=48P_{t,D}$ in the
[fourth-term classification](unequal-fourth.md), the local checks
there now show that **under Hypothesis H** every candidate in both
progressions is a cluster value. Irreducibility alone does not imply
that the required pairs of primes occur infinitely often.

For $D\ge30000$ the proof uses a fixed resultant. Four roots of $F$
lie near the roots of $G$, and four escape to infinity. Any factor
containing more of the first kind than of the second would have a
resultant too small for its forced divisibility. In the balanced
case the same resultant would have to lie strictly between possible
divisors. The finite range $D<30000$ is covered by reductions modulo
primes at most 421.

## 1. A fixed integer and a divisibility constraint

The polynomial $F$ is primitive since its leading and cubic
coefficients are 169 and 8. Its resultant with $G$ satisfies

$$
 |\operatorname{Res}(F,G)|
 =13^8\,12^4\left|\prod_{G(\alpha)=0}(\alpha+t)\right|^2
 =156^6,
 \tag{1}
$$

using $G(-t)=12$. If $F$ is reducible, take a proper nonconstant
integer factor $A$ of degree $h$ and positive leading coefficient
$c\in\{1,13,169\}$. Count roots with multiplicity throughout.
By multiplicativity,

$$
 N=|\operatorname{Res}(A,G)|
  =c^4\left|\prod_{A(z)=0}G(z)\right|
 \quad\text{is a positive divisor of }156^6 .
$$

In fact

$$
 2^h c^3\mid N,\qquad
 \left|\prod_{A(z)=0}G(z)\right|\ge 2^h/169 .
 \tag{2}
$$

Use the valuations $v_\ell(\ell)=1$ in an algebraic closure of
$\mathbb Q_\ell$. At two, every root $z$ is integral since the
leading coefficient of $F$ is odd. If $v_2(G(z))<1$, the term
$G(z)^2$ would be uniquely smallest in valuation in $F(z)$.
Thus $v_2(N)\ge h$.

At 13 write $v=v_{13}$. If $v(z)\ge0$ and $G(z)$ is a nonunit,
$F(z)=0$ forces $z\equiv-t$ in the residue field, contrary to
$G(-t)=12$. If $v(z)<0$, both $z+t$ and $z+t-D$ have valuation
$v(z)$. Unless $v(G(z))=v(z)$ the first or last term in $F(z)$
would be uniquely smallest in valuation. Thus
$v(G(z))=\min(0,v(z))$ in both cases. Since $A$ is primitive,

$$
 v(c)+\sum_{A(z)=0}\min(0,v(z))=0.
$$

Indeed the minimum coefficient valuation is additive under
polynomial multiplication. Normalize each factor to have minimum
zero and observe that its reduction is a nonzero polynomial, as is
their product. Apply this to $A(T)=c\prod(T-z)$. We get
$v_{13}(N)=3v_{13}(c)$, proving (2).

## 2. The two kinds of roots

Suppose $D\ge30000$. The roots of $G$ are $\pm a,\pm ib$ with

$$
 a^2=\frac{\sqrt{40}-1}{13},\qquad b^2=\frac{\sqrt{40}+1}{13}.
$$

They lie in the unit disk at pairwise distances greater than $0.98$.
Exactly one root of $F$ lies in $|z-\alpha|<2/D$ for each root
$\alpha$ of $G$, and these are all its roots in $|z|\le1$.
Indeed on each small circle
$|G(z)|\ge 13(2/D)(0.97)^3$, and on $|z|=1$ we have $|G(z)|\ge8$.
Throughout the unit disk $|G(z)|\le18$ and
$|G(z)+4(z+t-D)|\ge4D-26$. On all five circles

$$
 |G(z)(G(z)+4(z+t-D))|>48\ge12|z+t|^2.
$$

Rouché's theorem now gives the counts.

Write $\epsilon=1/1800$. On a small root $z$ belonging to $\alpha$,

$$
 G(z)=-\frac{3(\alpha+t)^2}{D}(1+\theta),\qquad
 |\theta|<\epsilon.
 \tag{3}
$$

Indeed $|G(z)|\le 48/(4D-26)<13/D$ and

$$
 1+\theta=\left(\frac{z+t}{\alpha+t}\right)^2
  \left(1-\frac{z+t+G(z)/4}{D}\right)^{-1}.
$$

Since $|\alpha+t|>1/3$, the deviation from one is at most
$(1+6/D)^2/(1-3/D)-1<16/D<\epsilon$.

For a large root, $|z|>1$ gives $|G(z)|\ge8|z|^4$ and

$$
 |G(z)-4D|\le 4(|z|+1)+12(|z|+1)^2/|G(z)|\le4|z|+10.
$$

It follows that $|z|\le D^{1/4}$, since
$8s^4-4s-10>4D$ for $s\ge D^{1/4}$. Thus

$$
 G(z)=4D(1+\theta),\qquad
 |\theta|\le (D^{1/4}+5/2)/D<\epsilon.
 \tag{4}
$$

The final bound decreases in $D$ and uses $30000^{1/4}<14$.

## 3. Exclusion of proper factors

If the numbers of small and large roots in the factor are unequal,
replace the factor by its complement if necessary so that it has
$s$ small roots and $l<s$ large roots. By (3) the four values of
$D|G(z)|$ on the small roots, in decreasing order, are bounded by

$$
 8.2,\quad 4.8,\quad 4.8,\quad 0.4 .
$$

These bounds follow respectively from $3(1+a)^2$, twice
$3(1+b^2)$, and $3(1-a)^2$, with the factor $1+\epsilon$ included.
By (4) each large root contributes at most $4.1D$. Let $K_s$ be
the product of the first $s$ displayed bounds. Then

$$
 \frac{169}{2^{s+l}}\left|\prod_{A(z)=0}G(z)\right|
 \le \frac{169 K_s(4.1)^l}{2^{s+l}D^{s-l}}
 \le \frac{169 K_s(4.1)^{s-1}}{2^{2s-1}\cdot30000}<1 .
$$

The four last inequalities follow by substitution for $1\le s\le4$.
This contradicts (2).

Otherwise take the smaller factor, with $s$ roots of each kind
where $s=1$ or 2. Its roots are closed under complex conjugation.
For $s=1$ its small root lies near a real root of $G$. For $s=2$
the two small roots lie near either the two real or the two imaginary
roots. Hence, for one of the four numbers

$$
 B\in\left\{12(1-a)^2,\ 12(1+a)^2,\
             144(1-a^2)^2,\ 144(1+b^2)^2\right\},
$$

equations (3) and (4) yield

$$
 \left|\frac N{c^4 B}-1\right|
 \le(1+\epsilon)^4-1<1/400 .
 \tag{5}
$$

This is impossible for any positive divisor $N$ of $156^6$.
Here is a finite rational check. Enclose $a,b^2$ respectively in

$$
 [639985,639986]/10^6,\qquad [563427,563428]/10^6
$$

by substitution into $13a^4+2a^2-3$ and $13(b^2)^2-2b^2-3$.
Let $[B_-,B_+]$ be the resulting intervals from monotonicity.
For $N=2^i3^j13^k$ with $0\le i\le12$, $0\le j,k\le6$, and
$c=1,13,169$, the checker below verifies in every case

$$
 400N<399c^4 B_-\qquad\text{or}\qquad 400N>401c^4 B_+ .
$$

This contradicts (5) and proves irreducibility for $D\ge30000$.
The [Lean theorem `resultant_gap`](../../../lean/GrossCrossings/Directional/ResultantGap.lean)
proves the strict separation $|N-c^4B|>c^4B/400$ for the four
targets and all allowed $c,N$. The resultant divisibility and
root estimates are mathematical inputs supplied above.

## 4. The finite cover and reproduction

For each of the $14997$ admissible pairs with $4\le D<30000$,
the checker finds a prime $5\le q\le421$, $q\ne13$, satisfying

$$
 T^{q^8}\equiv T\bmod F,\qquad
 \gcd(T^{q^4}-T,F)=1
 \quad\text{in }\mathbb F_q[T].
$$

The first test forces every irreducible factor degree to divide
eight and excludes repeated factors. The second excludes all proper
divisors of eight. Since the leading coefficient survives, the
reduction proves irreducibility over $\mathbb Q$. For a given $q$
we need test only the distinct pairs $(D\bmod q,t)$ still uncovered.

Run [the standard-library checker](check_unequal_irreducible.py)
from the repository root.

~~~sh
python -B -O paper/directional/pairs/check_unequal_irreducible.py
~~~

~~~text
14997 octics certified, largest prime used = 421
637 divisors separated from all 12 centers by more than 1/400
unbalanced cases excluded at D >= 30000
~~~

The checker first verifies the coefficient expansion at nine
arguments and two values of $D$ per sign, enough by degree eight
and affine dependence on $D$. It then checks the finite cover,
divisor separation and numerical inequalities in Section 3.

An [independent computation](check_degree_intersections.py) includes
the endpoint $D=30000$ as well as the exceptional pair.
For each auxiliary prime from 5 to 83 except 13, it factors by
degree using successive Frobenius powers and records possible
degrees of a divisor up to four by subset sums, with multiplicities.
Any factorization over $\mathbb Q$ must preserve its factor degrees
at every one of these primes. The intersection of the degree sets
is empty for 14999 pairs. At $(1,4)$ it leaves degree one, and the
checker verifies that the quotient by $T-1$ is irreducible modulo five.

~~~sh
python -B -O paper/directional/pairs/check_degree_intersections.py
~~~
