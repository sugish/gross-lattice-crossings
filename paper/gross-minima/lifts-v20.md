# Coincident phases and a reduction to squarefree moduli

This note supplements [the cross-term calculation](cross-v20.md). Sections 1
and 2 are finite identities. Section 3 assumes the short Salié sum
hypothesis (S) in that calculation. Write $e_d(x)=\exp(2\pi i x/d)$ and
$\chi_d$ for the Jacobi symbol at an odd modulus. Fractions inside $e_d$
denote modular division.

## 1. What summing the lifts can and cannot save

Take two reduced frequencies $j/d,j'/d'$ and set
$g=(d,d')$, $r=d/g$, $s=d'/g$, $t=sj-rj'$. Up to factors independent
of $j,j'$, the product of the two dual terms, conjugating the second, is

$$
 K(j,j')=\chi_d(j)\chi_{d'}(j')e_d(-A/j)e_{d'}(A'/j').
$$

Fix $t$ modulo $\operatorname{lcm}(d,d')=grs$ and a unit solution
$(j_0,j'_0)$. All solutions
modulo the two denominators are $j=j_0+rz$, $j'=j'_0+sz$ for $z\bmod g$,
retaining $(jj',g)=1$. Indeed $(r,s)=1$, and units at primes outside
$g$ follow from the fixed residues modulo $r,s$. Subtracting inverses
gives, without coprimality conditions on $g,r,s$ beyond $(r,s)=1$,

$$
 \frac{K(j,j')}{K(j_0,j'_0)}
 =\chi_g(jj'j_0j'_0)
 e_g\!\left(z\left(\frac A{jj_0}-\frac{A'}{j'j'_0}\right)\right).
 \tag{L1}
$$

For example, if $g$ is prime and $(g,rs)=1$, put $x=sj\bmod g$,
$u=As/r$ and $v=A'r/s$ modulo $g$. By CRT the varying local sum is

$$
 \sum_{x(x-t)\ne0\bmod g}\chi_g(x(x-t))e_g(-u/x+v/(x-t)).
$$

For $g\nmid t$, setting $y=x/(x-t)$ gives the complete sum
$\sum_{y\ne0}\chi_g(y)e_g((vy+u/y-u-v)/t)$ minus one. For $g\mid t$,
inversion of $x$ gives $g-1$ if $u=v$ modulo $g$ and $-1$ otherwise.

**An infinite family with identical phases.** Let $\ell$ be any odd
prime, $a=1+\ell(2\ell^{19}+1)$ and take the blocks $(a,a,1)$ and
$(a,a+2\ell^2,1)$ in the notation of [the return proof](return-v19.md).
Both are primitive, $2\ell^2\le a^{1/7}$, and
$D=a^2-1$, $D'=D+2a\ell^2$ have gcd $\ell$ since $(D,2a)=1$ and
$D/\ell\equiv2\bmod\ell$. Use $d=D,d'=D'$, so $r\equiv s\equiv2\bmod\ell$.
Take $t=\ell$ and the dual vector $(0,1)$ on both sides. Then
$A=A'=a/(2c)$ with $c=1$ for the original Poisson formula and $c=4$
for the parity version, as $Q(0,1)=a$. There are $\ell-1$ unit lifts
since $(t,rs)=1$ and exactly one lift has $j\equiv j'\equiv0\bmod\ell$.
All other lifts have $j\equiv j'\bmod\ell$. By (L1) their phases and
signs agree. The gap is $\ell^2/(DD')$, inside the near-frequency
range $1/N$ with $N\asymp a^3\lambda$, $0<\lambda\le1$, for large $\ell$.

Thus a uniform square-root bound over lifts alone fails even for close
blocks. The example concerns a single pair of dual vectors. It imposes
no squarefreeness or roughness sieve on the determinants and gives no
lower bound after summing over blocks, norms or $t$.

## 2. Moving all repeated factors out of the Salié sum

Let $p$ be the product of the primes occurring exactly once in $r$
and absent from $g$, and define $q$ likewise for $s$. Here $p,q$ can
be composite or one. Put

$$
 c_1=pq,\qquad b=rs/c_1,\qquad v=d/p,\qquad w=d'/q,\qquad L=gbc_1.
$$

Then $L=\operatorname{lcm}(d,d')$, $c_1$ is squarefree and
$(c_1,gb)=1$. At fixed $t\bmod L$ there are no unit pairs unless
$(t,c_1)=1$. Otherwise the CRT sum of $K$ at this difference is

$$
 \chi_p(s)\chi_q(-r)\chi_{c_1}(t)e_{c_1}(-B/t)\,S(t),
 \qquad B=Asq\,\overline v_p+A'rp\,\overline w_q ,
 \tag{L2}
$$

where $\overline v_p$ denotes the inverse of $v$ modulo $p$ and
similarly for $w$. Factors at modulus one are trivial. In fact
$j=t/s\bmod p$, $j'=-t/r\bmod q$, so $(B,c_1)=(A,p)(A',q)$.
The remaining factor is the correlation
$S(t)=\sum_{z\bmod gb}F(z)\overline{G(z-t)}$, where

$$
 F(sx)=\chi_v(x)e_v(-A/(px)),\qquad
 G(ry)=\chi_w(y)e_w(-A'/(qy))
$$

on units $x\bmod v$, $y\bmod w$, and both functions are zero elsewhere.
The maps are injective since $\gcd(s,gb)=gb/v$ and $\gcd(r,gb)=gb/w$.
The relation $sj-rj'=t$ holds modulo $gb$ and $c_1$ and hence modulo
$L$, giving the required correspondence after wrapping the frequencies.
For the Fourier transform normalized by $1/(gb)$, Cauchy and Parseval give

$$
 \|\widehat S\|_1\le gb\,\|\widehat F\|_2\|\widehat G\|_2
 \le\sqrt{vw}=g\sqrt b .
 \tag{L3}
$$


The finite Fourier step in (L3) is also the lemma `coeff_bound` in
[CrossSignedCorrelation.lean](../../lean/GrossCrossings/Directional/CrossSignedCorrelation.lean)
with the two squared norms bounded by $v,w$.

For $g=1$ the identity (L2) permits choosing $p=d,q=d'$ even when
they contain squares. With this choice and $d,d'\equiv3\bmod4$,
the constant character factor is one by quadratic reciprocity.
For $A=q_1/c,A'=q_2/c$, $a=q_1d'^2+q_2d^2$, $M=dd'$ and
$t\ne0$, additive reciprocity gives the exact phase

$$
 e_M(-a/(ct))=e_{ct}(a/M)\exp(-2\pi i a/(ctM)).
$$

The last fraction uses ordinary division. This identity alone supplies
no cancellation as $t$ varies.

## 3. Conditional consequence for primitive blocks

**Claim under (S).** The primitive box estimate (H3) of
[the Haar calculation](return-haar-v19.md) extends to $0<\beta<3/5$,
equivalently $0<\alpha<1/5$. We use only the odd squarefree case of
[Baier, Hypothesis 1.1](https://arxiv.org/pdf/2609.21195#page=2),
as in [the cross-term calculation](cross-v20.md). In particular, the
estimate pays the factor $(B,c_1)^{1/2}$. The unconditional result
remains $\alpha<4/21$.

Use the scales of (H3), writing $\lambda$ for the shrinking parameter,
$N\asymp R^3\lambda$. Take
$0<\eta<\min(\beta,1-\beta,2-3\beta,3-5\beta)/100$,
$Y=R^\eta$, $z=R^{\eta/10}$ and $V=Y/\sqrt\lambda$.
As there, $\lesssim$ absorbs $R^{o(1)}$. Treat $1<d\le z$ on **all**
primitive blocks as in Section 2 of that proof. For $d>z$ omit the
blocks with equal diagonal entries or with some $l^2\mid D$, $l>Y$.
The fraction on the scale $T$ is
$\lesssim H^{-1}+(Y^{-1}+R/(R^2\lambda))^{1/2}$ by the same
second-moment argument. Each omitted block costs $O(\lambda z^2)$ on
average over integers for its high frequencies, by bounding the full count with $|\phi|$
and adding the absolute costs of the constant and low terms.
Thus Markov's inequality permits this omission.

Truncate the dual vectors at $V$ as in Section 3 of that proof. For
each remaining block let

$$
 X_C=\lambda\sum_{0<|\xi|\le V}(Q_C(\xi),D)^{1/2}.
$$

Then $\sum_C X_C\lesssim T Y^{5/2}$. Indeed for primitive
$\xi=(x,y)$ put $m=(Q_C(\xi),D)$ and
$l=\prod_{\ell\mid m}\ell^{\lceil v_\ell(m)/2\rceil}$.
Then $\sqrt m\le\sqrt{Yl}$ and $l\mid(\operatorname{adj}C)\xi$
coordinatewise. To see the latter, use the rank-one identity in
Section 2 of the Haar calculation. If $A_0=Q_C(e)$ is a unit modulo $D$,
then $l\mid e^t(\operatorname{adj}C)\xi$ and
$A_0(\operatorname{adj}C)\xi\equiv (e^t(\operatorname{adj}C)\xi)(\operatorname{adj}C)e\bmod D$.

Writing the block as $(a_1,a_2,u)$, this implies $l\ll RV$,
$l\mid a_1y^2-a_2x^2$, and fixes $u$ modulo $l$ since $(x,y)=1$.
The integer being divided is nonzero. Otherwise
$\bigl||x|-|y|\bigr|\ll\lambda V=o(1)$, forcing $a_1=a_2$.
For fixed diagonals and primitive vector the sum over $u$ of $\sqrt m$
is therefore $\lesssim\sqrt Y(U+\sqrt{RV})\ll\sqrt Y U$ by the
divisor bound. A content $k$ costs at most a factor $k$ and
$\sum_{k\le V} k(V/k)^2\lesssim V^2$. This proves the bound for $X_C$.
Discard $X_C>Y^4$ in the same way as above, at a relative average
cost $\lesssim z^2Y^{-3/2}$.

For the retained subset, apply [the diagonal reduction, Sections 4–6](diagonal-v20.md)
with its cutoff $Q=U^2H^\tau$ and $0<\tau<\min(1/3,\beta/(6(1-\beta)))$.
Its counting and energy bounds in (1)–(4), (6) and (7) hold for a
subset by the same proofs. In particular
$z<d\le Q$ saves a power. For $d>Q$ separate the zero dual vector by
Cauchy. Its coefficients are $\ll m_D\lambda/\sqrt d$, so (9)–(10)
of the return proof give a normalized cost $\lesssim R/U^2$ using
$\sum m_D^2\lesssim T^2/U^2$ for $\beta<2/3$. For the positive norms
the equal-frequency energy saves a power by (7) of the diagonal reduction
applied **before** removing the zero vector, plus the energy of the
zero vector, by the squared triangle inequality. The truncation error
can be made smaller than every prescribed power. Thus only distinct
minors and distinct fractions in (8) of that reduction remain.

For a dual term at $d\mid D$ let $A$ be the inverse-phase numerator
in Section 1 above. The parity completion with $k=D/d$ gives
$Q_C(\xi)\equiv8k^2A\bmod d$, as follows by substituting
$A=\overline2 A_0(r_0/k)^2$ and
$Q_C(\xi)\equiv4A_0r_0^2\bmod D$ with $k\mid r_0$.
Hence $(A,d)\mid(Q_C(\xi),D)$ even if $(k,d)>1$.

Apply (L2) to a fixed pair of such terms. Each prime power in $b$
comes from a prime whose maximum exponent in $D,D'$ is
$e\ge2$. Its exponent in $b$ is at most $e\le3\lfloor e/2\rfloor$.
Thus $b\le Y^6$. On the support in (8) the signed representative has
$0<|t|\le X=L/(8N)$ and $X<c_1$ since $gb\ll R^2Y^6=o(N)$.
For $X<1$ there is no term. Otherwise $c_1>1$.
Expand $S$ by Fourier inversion and absorb the center phase $e(n_0t/L)$.
For each frequency round the combined linear coefficient to the nearest
multiple of $1/c_1$. The residual exponential has bounded variation
on each of $[-X,0]$ and $[0,X]$, as does the triangular weight.
Partial summation, (S) and (L3) bound the sum over $t$, including
the two Gauss normalizations, by

$$
 \lesssim \frac{g\sqrt b}{\sqrt{dd'}}\sqrt X\sqrt{(B,c_1)}
 \ll \sqrt{\frac{gb}{N}}\sqrt{(A,d)(A',d')}.
 \tag{L4}
$$

Each remaining dual weight is $O(\lambda)$. Summing (L4) over dual
vectors costs at most $O(X_C X_{C'})$ in place of the gcd factors.
Also

$$
 \sum_{D\ne D'}m_Dm_{D'}\sqrt{(D,D')}
 \lesssim U^2\sum_D m_D^2\lesssim T^2 .
$$

Indeed bound $2m_Dm_{D'}$ by $m_D^2+m_{D'}^2$. Each divisor $l\mid D$
has $O(U^2/l)$ other multiples in the interval of minors, and
$\sum_{l\mid D}l^{-1/2}\lesssim1$. Since $g\mid(D,D')$ and divisors
of both minors cost $R^{o(1)}$, the normalized contribution is

$$
 \lesssim \frac{Y^3Y^8}{\sqrt N\,\lambda^2}
 \asymp R^{11\eta-3/2+5\beta/2}.
$$

This saves a power. Markov for the omissions and Chebyshev for the
retained sums now give (H3) under (S), and the unchanged geometric
argument gives (H1). This argument does not reach $\alpha=2/7$.

## 4. Reproducing the finite checks

Run `python -I -B paper/gross-minima/check_lifts_v20.py` from the
repository root. The [script](check_lifts_v20.py) uses integer arithmetic
and exact rational turns modulo one. It compares 9,600 full-denominator
lifts with (L1), including 1,640 with $(g,rs)>1$. For $(g,rs)=1$ it
also checks the CRT phase and additive reciprocity. The prime local
checks compare multisets of signed phases in 746 Salié cases and 373
degenerate cases, including 39 with identical phases. Both choices of
$c$ in the family are tested at $\ell=3,5,7,11,17,31,61,127$.
Another 4,740 comparisons test (L2) at selected odd denominator pairs,
including repeated prime factors. Finite tests establish no uniform
cancellation estimate.
