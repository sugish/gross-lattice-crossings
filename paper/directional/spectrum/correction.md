# Exact correction for pairs agreeing below one sixth

This proof uses the [limit argument](https://github.com/sugish/gross-lattice-crossings/blob/80db1fc0f8bd652754ee5408bcf214fa4bd0c1b6/paper/directional/limits/README.md) and the [two-completion calculation](https://github.com/sugish/gross-lattice-crossings/blob/80db1fc0f8bd652754ee5408bcf214fa4bd0c1b6/paper/directional/limits/counting.md) at commit 80db1fc0. The general steps are on paper, with finite calculations for the local orbit counts and the small primes. The [Lean checks](CHECKS.md) cover the prime-power argument, selected cutoffs and the finite sign counts. The full correction formula uses this paper proof and finite computations.

## Statement

For a prime $p$, let $N(p)$ count unordered pairs of distinct maximal-order types in $B_{p,\infty}$ whose primitive Gross representation counts agree for all positive integers $n<p/6$. Count both signs. Let $h=h(-96p)$ be the proper class number of primitive positive definite integral binary forms of discriminant $-96p$. Write $[A]$ for the indicator of a condition, $\chi_q=(p/q)$ for the Legendre symbol, and $[p\bmod m\in S]$ for a residue condition.

**Theorem.** For all primes $p>953$,

$$
\begin{aligned}
2N(p)-h/8
={}&-[p\bmod 8\in\{5,7\}]
   +[p\bmod 24\in\{17,23\}]\\
 &+2[\chi_5=1,\ \chi_{19}=-1]
   +2[p\bmod 24\in\{17,19\}]\\
 &+2[\chi_7=1,\ \chi_{17}=-1]
   +2[\chi_{11}=1,\ \chi_{13}=-1]\\
 &+2[p\bmod 40\in\{17,33\}].
\end{aligned}
$$

The cutoff is sharp as a uniform starting point. At $p=953$ the two sides are $7$ and $5$. The proof uses geometry and finite congruences for $p\ge4096$, then the existing type certificate at the 402 primes strictly between 953 and 4096.

## 1. Two ways to agree

Suppose $p\ge4096$. Set $T=p/6$. Write $G=\operatorname{adj}M$ for the Gross Gram matrix in a basis, so $M=2pG^{-1}$ is positive definite, integral, symmetric with even diagonal and determinant $2p$. Conversely each such $M$ gives a type, and the type is determined by the integral isometry class of $G$.

Write $d,e$ for the first and second squared minima. The projected-basis estimate in Section 4 of the limit argument gives $27d^3\le256p^2$, hence $d\le U=9p^{2/3}/4<T$. By Section 1 there is at most one sign pair of vectors of a given norm below $p$. Thus $d$ is the first nonempty primitive shell, and $e$ is the next one. Indeed a shortest vector off the first axis must be primitive. A pair counted in $N(p)$ shares $d$, and either both second minima are at least $T$, or both equal the same $e<T$.

* In the first case only the shortest sign pair occurs below $T$ among primitive vectors. If there are $A_d$ types with this property and first minimum $d$, their contribution is $\binom{A_d}{2}$.
* In the second case the two shortest independent vectors span a common saturated plane of determinant $24p$, as proved next. Each such plane up to unoriented isometry gives exactly one unordered pair.

### Why the index is six

In either lattice, center the second vector along the first. Let $u$ be their inner product, so $2|u|\le d$. Their span is saturated. Otherwise in its saturation the height of a generator modulo the first vector is at most half the second vector's height. Centering gives an independent vector of norm at most $(e+d)/4<e$. By the norm transfer lemma of the directional draft, $|u|$ agrees in both lattices since $de<p^2$. Choose signs to match. Let $H$ be the common Gram matrix, of determinant $4kp$ with $k$ a positive integer.

In a basis extending the plane, write

$$
 M=\begin{pmatrix}C&q\\q^t&2k\end{pmatrix},\qquad
 \operatorname{adj}H=2kC-qq^t .
$$

The second identity follows from the Schur complement. Section 1 of the limit argument rules out $k=1,\ldots,5$. The same uniqueness holds for $k=7,8,9$. In fact for $k=\ell^j$ in this list one component of $q$ is a unit at $\ell$. Otherwise $\ell\mid\det M$ for odd $\ell$, or $4\mid\det M$ for $\ell=2$. Two completions have matching coordinate squares modulo $4k$ and matching products modulo $2k$. At the unit coordinate choose the sign giving equality modulo $k$ if $\ell$ is odd, using that at most one of the sum and difference is divisible by $\ell$. The product then matches the other coordinate modulo $k$. Parities match as well. For $\ell=2$ one of the sum and difference of the odd entries has valuation exactly one, giving equality up to sign modulo $2k$. The product again fixes the other coordinate. Thus $q'\equiv\pm q\bmod 2k$ in each case. A basis change as in Section 1 of the limit argument makes the completions isometric.

For larger indices, complete the first two vectors to a basis in the first lattice. The squared perpendicular height is $p/k$. First center the coefficient along the orthogonal projection of the second vector off the first, then center along the first. This leaves a basis with third squared norm $l$ satisfying

$$
 l\le p/k+kp/d+d/4\le p/k+(e+d)/4 .
$$

For $k\ge12$ this gives $l<T$. For $k=10,11$ use $de\ge4kp$ and $e<T$ to get $d>24k\ge240$. Then

$$
 l/p\le 1/10+10/d+d/(4p)<1/6 .
$$

For $k=11$ this uses $1/11+11/d\le1/10+10/d$ since $d>110$. The last function is convex on $[240,U]$. Both endpoint values decrease with $p$ and are below $1/6$ at $4096$. A third basis norm below $T$ would be matched in the other lattice, contradicting three-norm rigidity (Section 1). Only $k=6$ remains.

## 2. Counting the planes with two short generators

By Section 2 of the limit argument exactly $h/8$ proper primitive classes of determinant $24p$ have unit-value residue $23$ modulo $24$. Here the unit-value residue of a binary form is the residue of **any** value coprime to 6. The determinant identity implies all such residues agree, since units square to 1 modulo 24. The cited section proves the class count by composition, CRT and Dirichlet's theorem. No asymptotic class-number estimate is needed here.

Each plane arising above belongs to this group of classes. Indeed no odd prime divides all three polynomial coefficients, since its square would divide $24p$. If both diagonal entries were even, $\operatorname{adj}H=12C-qq^t$ would make both coordinates of $q$ even, forcing $4\mid\det M$. Thus the form is primitive. Put a primitive unit value first in the plane basis. The first entry of $H$ is $12C_{22}-q_2^2\equiv23\bmod24$.

For each class take a reduced form $[d,2u,e]$ with $2|u|\le d\le e$. The cut $e<T$ is equivalent to $d>144$.

* Necessity follows from $de=24p+u^2$. For sufficiency, the unit-value condition forces $d$ to be a negative square modulo 24, by the determinant identity with a unit vector. The only possible $d$ between 145 and 155 is 152. In this case $4\mid u$ and $19\nmid u$, so $|u|\le72$ and $e\le(24p+72^2)/152<T$.
* For $156\le d<192$ use $e\le24p/156+191/4<T$. For $d\ge192$ reduction gives $3de\le96p$, hence $e\le T$, strictly because $T$ is not integral.

When $d>144$ the reduction is strict and $u\ne0$. Otherwise one of $de=24p$, $d(4e-d)=96p$ or $(d-u)(d+u)=24p$ is a product of two positive integers below $p$, impossible. Only $\pm I$ preserve the plane, since an isometry preserves its unique shortest line and the strict centering of the second vector. Thus each unoriented plane contributes two proper classes.

For clarity, with a unit value first write $H=[n,2r,s]$, $n\equiv23\bmod24$. In the completion identity above $q_2^2\equiv1\bmod24$ and $q_1q_2\equiv r\bmod12$. Up to overall sign and addition of $12\mathbb Z^2$, the only possibilities are $Q_j=j(r,1)^t$ for $j=1,5$. These columns both give even integral matrices $M$ of determinant $2p$, by taking $C=(\operatorname{adj}H+Q_jQ_j^t)/12$. The Gross norm of $(v,z)$ is

$$
 H(v-zQ_j/12)+p z^2/6 .
$$

The short vectors therefore generate exactly the common plane. Its saturated inclusion preserves primitivity. An isometry would act by $\pm I$ on the plane and by a sign on the quotient, forcing $Q_1\equiv\pm Q_5\bmod12$ for the two completion columns, impossible in their last entries. Thus each unoriented class with $d>144$ gives one pair. Conversely the short vectors of any such pair recover this plane, so no pair is counted twice.

Let $C_d$ count the discarded proper classes of minimum $d\le144$, and let $C_d=0$ for $d>144$. Hence the contribution of two short generators to $N(p)$ is

$$
 \frac12\left(\frac h8-\sum_d C_d\right).
$$

To compute $C_d$, take $-d<2u\le d$ and $e=(24p+u^2)/d$ integral. Here $e>d$ automatically, so the half-open interval handles exactly the proper reduction convention. Require $\gcd(d,2u,e)=1$ and unit-value residue 23. A vector giving a unit exists by primitivity and CRT modulo 2 and 3, so one can test the 36 coordinate pairs modulo 6. All tests depend only on $p\bmod 24d$. Indeed $e\bmod24$ is then fixed, and any odd common prime divisor of the coefficients would have square dividing $24p$ and would divide $d$. This is also impossible if $p$ is replaced by any integer coprime to $24d$.

## 3. Counting the single-axis classes

Section 4 of the limit argument puts the shortest vector last and reduces the projected binary form. Use

$$
 M=\begin{pmatrix}2a&w&v\\w&2b&u\\v&u&2c\end{pmatrix},\quad
 0\le w\le a\le b,\quad d=4ab-w^2,\quad
 dc=p+F(v,u),\quad F(x,y)=bx^2-wxy+ay^2 .
$$

Here $3a^2\le d$ and $\gcd(a,b,w)=1$, since a common prime would divide $d$ and $p$. In these coordinates

$$
 dG(x,y,z)=4pF(x,y)+(dz+\lambda(x,y))^2,\qquad
 \lambda=(wu-2bv,\ wv-2au).
$$

Let $T_d$ count the orbits from these blocks with $d\le24a$ satisfying the determinant congruence. Such a block gives a genuine type with no independent vector below $T$, because $F$ has minimum $a$. The inequalities force $a\le8$ and $b\le6+a/4$. Equality $a=8$ would require $a=b=w=8$, which fails primitivity. In particular $d\le168<T$.

For fixed $d$ two single-axis lattices are isometric exactly when they use the same reduced triple $(a,b,w)$ and their covectors $\lambda\bmod d$ are in the same orbit under the integral automorphisms of $F$. Indeed the unique shortest axis must be preserved up to sign. The projected lattice determines $a,b$ as its two minima in the normalization $F$, hence also $w$. An isometry on the quotient acts by a binary isometry. Adjusting the lift adds $d$ times a linear form to $\lambda$, and the sign change is absorbed by $-I$. Conversely these operations give an integral isometry by the displayed norm identity. All possible lifts are found by taking $u,v\bmod d$ and requiring $F(v,u)\equiv-p\bmod d$.

For the finite automorphism test the columns lie in $\{-1,0,1\}^2$. Indeed
$F(x,y)\ge (b-w^2/(4a))x^2\ge3b x^2/4$, so any vector of norm at most $b$ has $|x|\le1$. If $|x|=1$, $F\le b$ forces $|y|\le1$. For $x=0$ primitivity suffices. This proves the asserted minima and exhausts the possible columns.

### The few extra single-axis types do not contribute pairs

If $d>24a$ and the type has only one short axis, the centered lift of every shortest projected vector must have norm at least $T$. For $d\ge243$ a centered lift has norm divided by $p$ at most

$$
 4/\sqrt{3d}+d/(4p)<1/6
$$

by convexity on $[243,U]$, with both endpoints largest at $p=4096$. For smaller $d$ define $t$ as the smallest absolute centered residue of $\lambda(x,y)$ over $F(x,y)=a$. Necessarily

$$
 6t^2\ge p(d-24a)\ge4096(d-24a),\qquad
 3d^2\ge8192(d-24a).
$$

The second test leaves the following five triples. The last column counts residues $p\bmod d$ surviving the first test with $4096$ in place of $p$.

| $d$ | $(a,b,w)$ | Potential residues |
|---:|---:|---:|
| 124 | (5,7,4) | 4 |
| 152 | (6,7,4) | 0 |
| 171 | (7,7,5) | 5 |
| 175 | (7,8,7) | 6 |
| 207 | (8,8,7) | 0 |

For each of these $d$ there are no ordinary orbits counted in $T_d$. There is at most one extra orbit per residue, as checked in [the finite calculation](check_correction.py). Thus even without deciding which extra orbits occur,

$$
 \binom{A_d}{2}=\binom{T_d}{2}
$$

for every $d$. It would be incorrect to infer $A_d=T_d$ from this argument.

## 4. The cancellation

Combining both counts gives

$$
 2N(p)-h/8=\sum_{d=1}^{168}\big(T_d(T_d-1)-C_d\big).
$$

The following are all nonzero rows, with the last column counting unit residues modulo $24d$ satisfying the condition. The hypotheses use the notation of the theorem.

| $d$ | $T_d$ | $C_d$ | Contribution | Condition | Residues |
|---:|---:|---:|---:|---|---:|
| 8 | 1 | 1 | −1 | $p\bmod8\in\{5,7\}$ | 32 |
| 24 | 2 | 1 | 1 | $p\bmod24\in\{17,23\}$ | 48 |
| 95 | 3 | 4 | 2 | $\chi_5=1,\ \chi_{19}=-1$ | 144 |
| 96 | 2 | 0 | 2 | $p\bmod24\in\{17,19\}$ | 192 |
| 119 | 3 | 4 | 2 | $\chi_7=1,\ \chi_{17}=-1$ | 192 |
| 143 | 3 | 4 | 2 | $\chi_{11}=1,\ \chi_{13}=-1$ | 240 |
| 160 | 2 | 0 | 2 | $p\bmod40\in\{17,33\}$ | 128 |

Each calculation is local to one $d$. The program checks all 103,640 pairs of a denominator $d$ and a unit residue modulo $24d$, so it does not need to run over their least common multiple.


The [integer checker](check_correction.py) implements a dual version of
the orbit calculation. With $A$ the leading block and $z=(v,u)^t$, store
$L=\operatorname{adj}(A)z\bmod d$. This is the negative of the column of
$\lambda$. Its image is exactly the kernel of $A$ modulo $d$, since a
kernel vector lifts using $z=AL/d$. The class of $z$ modulo $A\mathbb Z^2$
fixes $F(v,u)\bmod d$, as $A$ has even diagonal. An automorphism $U$ of
$A$ acts inversely on $L$. Taking the entire group gives the same orbits
with either convention. The column boxes follow by completing squares.
The program checks the five extra candidates as well.

For $953<p<4096$, [check_samples.py](check_samples.py) uses the
[complete type certificate](../../recognition/independent-audit/enumeration.md)
and the [proper class count](../limits/check_counts.py) to verify every
one of the 402 primes. For $953$ it finds $N=9$ and $h=88$. Thus
$2N-h/8=7$ while the seven-term answer is 5. As a further check the
same program reconstructs all types at one prime above 65536 for each
possible value of the correction. See the [replay guide](CHECKS.md).

## 5. Distribution over primes

A period is $38\,798\,760=24\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$. The last condition in the theorem means $p\equiv1\bmod8$ and $\chi_5=-1$. Thus the correction depends on a unit residue modulo 24 and six signs. CRT and the [prime number theorem in arithmetic progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) give each of the $8\cdot2^6=512$ choices the same relative prime density. Substitution into the theorem yields the following numerators.

| $2N-h/8$ | −1 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Density times 512 | 81 | 63 | 81 | 114 | 36 | 64 | 36 | 14 | 19 | 1 | 3 |

The correction has limiting mean 2 and variance 5.

In particular $N(p)-h(-96p)/16$ has mean 1 and variance $5/4$ over the primes.
