# The least fundamental CM discriminant of a supersingular elliptic curve

**Hiroki Sugishita** · Forcus, Inc. · November 30, 2026

Research draft. Independent external review is open.

**Abstract.** For a supersingular elliptic curve in characteristic $p$, consider the smallest absolute discriminant of an imaginary quadratic **maximal** order that embeds in its geometric endomorphism ring. Let $M(p)$ be the largest such minimum among the curves in characteristic $p$. We prove that the upper and lower limits of $M(p)/p$ over primes are $3/8$ and $0$. The upper limit is attained asymptotically at every prime $p\equiv5\bmod 8$, by a Gross lattice of minimum $32$. A reduced binary form controls the first possible norm outside a shortest line. A squarefree sieve produces a fundamental discriminant near this norm when the line is short. For larger minima, a sieve on a saturated plane uses the uniqueness of short primitive vectors in a rational square class to control large square divisors.

## 1. The discriminant to be minimized

Let $p$ be an odd prime. For a maximal order $\mathcal O$ of the rational quaternion algebra ramified at $p$ and infinity, write

$$
L=\{2x-\operatorname{trd}(x):x\in\mathcal O\},\qquad
f(L)=\min\{N(v)>0:v\in L,\ -N(v)\text{ is a fundamental discriminant}\}.
$$

Here $N$ is the reduced norm and a fundamental discriminant is the discriminant of the full ring of integers of a quadratic field. The norm of $2x-\operatorname{trd}(x)$ is $4N(x)-\operatorname{trd}(x)^2$. Its negative is the discriminant of $\mathbb Z[x]$ for nonscalar $x$. Conversely, embedding a quadratic maximal order and choosing an integral generator produces just such a vector. By the endomorphism-ring and lifting correspondences of Deuring, $f(L)$ is the least absolute discriminant of a CM lift with maximal quadratic endomorphism order of the corresponding supersingular curve over $\overline{\mathbb F}_p$. For fixed $p$, the large-discriminant lifting theorem recalled by Kane also gives finiteness of $f(L)$. [Yang](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2008/0004/0004/PAMQ-2008-0004-0004-a014.pdf) · [Kane](https://doi.org/10.5802/jtnb.692)

**Theorem 1.** Put $M(p)=\max_{\mathcal O} f(\mathcal O^T)$, with one representative of each conjugacy class of maximal orders. Then

$$
\limsup_{p\to\infty}\frac{M(p)}p=\frac38,\qquad
\liminf_{p\to\infty}\frac{M(p)}p=0.
$$

Along the primes $p\equiv5\bmod8$ we have

$$
\frac{3p}{8}\le M(p)\le \frac{3p}{8}+O\bigl(\sqrt p\,(\log p)^4\bigr)
$$

for all sufficiently large $p$. Among the remaining primes the upper limit is $1/3$, attained asymptotically whenever $p\equiv2\bmod3$ and $p\not\equiv5\bmod8$.

Allowing orders of arbitrary conductor gives a different extremal scale. Yang cites the bound $2p^{2/3}$ of Elkies for every geometric supersingular curve and proves that the exponent cannot be reduced. Kane studies large *prescribed* fundamental discriminants at a fixed prime and the question of lifting every curve with that discriminant. Here the discriminant can vary with the curve, its conductor is one, and the prime varies. Kaneko's inequality for optimal embeddings of orders in one quadratic field supplies an important restriction on square divisors in our sieve. The sharp constant concerns a single curve's first possible lift. Identification of a pair of curves from a difference of representation counts is a separate problem. [Yang](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2008/0004/0004/PAMQ-2008-0004-0004-a014.pdf) · [Kane](https://doi.org/10.5802/jtnb.692) · [Kaneko, Theorem 2′](https://www2.math.kyushu-u.ac.jp/~mkaneko/papers/06supersingular_j_invariants.pdf#page=2)

## 2. A shortest line and its transverse binary form

Use the inner product $(v,w)=(N(v+w)-N(v)-N(w))/2$ and let $d=\min_{v\ne0} N(v)$. A shortest vector $v$ is primitive. Take it as the third vector of an integral basis. The even Clifford correspondence identifies the norm Gram matrix with $G=\operatorname{adj} M$, where $M$ is a symmetric integral matrix with even diagonal and determinant $2p$. In a Clifford basis this follows by taking the trace-zero images of the three standard generators. The identity $M=2pG^{-1}$ gives the same description after any unimodular change of Gross basis. Conversely, such a positive definite $M$ defines a definite quaternion order of reduced discriminant $p$. The quaternion algebra must ramify at a finite prime, hence at $p$, and the order is maximal. [Voight, Theorem 22.1.1, (22.3.18) and Lemma 22.3.19](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_22)

Reduce the leading binary block by an integral change of its two coordinates. In suitable coordinates the matrices and determinant equation become

$$
M=\begin{pmatrix}2a&w&v_1\\ w&2b&u\\ v_1&u&2c\end{pmatrix},
\qquad 0\le w\le a\le b,\qquad
d=4ab-w^2,\qquad dc=p+au^2-wuv_1+bv_1^2 .
$$

Let $U$ be this leading block, $h=(v_1,u)^{\mathsf T}$, and $\xi=(x,y)^{\mathsf T}$. Completing the square in the adjugate gives the norm identity

$$
dN(x,y,z)=4pF(x,y)+(dz-h^{\mathsf T}\operatorname{adj}(U)\xi)^2,\qquad
F(x,y)=b x^2-wxy+a y^2 .
$$

Binary reduction gives $\min F=a$ (at $(0,1)$) and $a\le\sqrt{d/3}$. Lift $(0,1)$ to $w_0\in L$ and adjust the lift by a multiple of $v$ so that $|s|\le d/2$, where $s=(w_0,v)$. With $e=N(w_0)$, the norm on their saturated plane is

$$
Q(z,y)=N(zv+yw_0)=dz^2+2szy+ey^2,\qquad de-s^2=4ap.
$$

Since $e\ge d$, we have $d^2\le16ap/3$. Together these inequalities give $d\ll p^{2/3}$ and $a\ll p^{1/3}$ with absolute constants. In particular $p>d$ eventually. A prime dividing $a,w,b$ would divide $d$ and $p$ by the determinant equation, so the reduced block is primitive for all large $p$.

If $-d$ is fundamental, then $f(L)=d$. Otherwise no vector on $\mathbb Zv$ has fundamental norm discriminant, since multiplying its quadratic order discriminant by a square multiplies the conductor by the corresponding integer. All nonaxial vectors have norm at least $4ap/d$. The rest of the proof finds a fundamental norm near this lower bound for bounded $d$ and establishes $f(L)=o(p)$ whenever $d\to\infty$.

### The possible large slopes

For $d\ge49$ we have $4a/d\le4/\sqrt{147}<1/3$. The table lists all reduced primitive blocks for $d\le48$ for which $-d$ is a nonfundamental order discriminant.

| $d$ | $(a,w,b)$ |
|---:|---|
| 12 | $(1,0,3)$ |
| 16 | $(1,0,4)$ |
| 27 | $(1,1,7)$ |
| 28 | $(1,0,7)$ |
| 32 | $(1,0,8)$, $(3,2,3)$ |
| 36 | $(1,0,9)$, $(2,2,5)$ |
| 44 | $(1,0,11)$, $(3,2,4)$ |
| 48 | $(1,0,12)$, $(3,0,4)$ |

For completeness, the ranges are $1\le a\le\lfloor\sqrt{d/3}\rfloor$ and $0\le w\le a$. Retain $(d+w^2)/(4a)$ if it is an integer $b\ge a$ and $\gcd(a,w,b)=1$. The admissible $d$ are exactly the integers $d\equiv0,3\bmod4$ in the window that are a fundamental absolute discriminant times a square greater than one.

Thus the largest slope $4a/d$ is $3/8$, from $(3,2,3)$ at $d=32$. The slope $1/3$ comes only from $d=12$. For $d=32$ the determinant congruence is

$$
p\equiv -3u^2+2uv_1-3v_1^2\pmod{32}.
$$

An odd value requires opposite parities, and then the right side is $5\bmod8$. Conversely $v_1=0$ and $u=1,3,5,7$ give all four residues $5,13,21,29\bmod32$. For $d=12$ the congruence is $p\equiv-u^2-3v_1^2\bmod12$. For $p>3$ it requires $p\equiv2\bmod3$, and $(u,v_1)=(1,0),(2,1)$ give the two possible residues $11,5\bmod12$. Each construction yields an integral $c$ and a positive definite $M$ by its leading principal minors. Once $4ap/d>d$, the displayed axis actually is shortest. This proves existence of the two blocks on their indicated progressions.

## 3. Local conditions and large square divisors

A positive norm $n$ gives a fundamental $-n$ exactly when it is free of odd prime squares and satisfies

$$
n\equiv 3\pmod4\quad\text{or}\quad n\equiv4,8\pmod{16}.
$$

**Lemma 2 (local conditions).** For $P(z)=Q(z,1)$ there is a residue class of $z\bmod4$ satisfying the dyadic condition. For each odd prime $q\ne p$, at least one class $z\bmod q$ satisfies $q\nmid P(z)$.

*Proof.* A Gross vector has norm congruent to minus the square of the trace of any lift modulo $4$. If either basis vector has odd trace parity, choose $z\bmod2$ giving odd parity for $w_0+zv$. If both have even parity then $4\mid d,e$. The inner product modulo $2$ of any two Gross vectors is the product of their trace parities (polarize $4N(x)-\operatorname{trd}(x)^2$). Thus $s$ and the pairings of these two vectors with a third basis vector are even. If $4\mid s$, expansion of the three-by-three Gram determinant would make it divisible by $16$, whereas $\det G=4p^2$. Hence $s\equiv2\bmod4$, and $(P(z+2)-P(z))/4=d(z+1)+s\equiv2\bmod4$. One of the two residues of $P(z)/4$ is $1$ or $2\bmod4$.

At odd $q\ne p$ the ambient ternary space is nondegenerate and the two basis vectors remain independent. Vanishing of $P$ on all of $\mathbb F_q$ would force its three coefficients to vanish, since its degree is at most two. Their plane would then lie inside its one-dimensional orthogonal complement. This proves the assertion. In particular the binary form $Q\bmod q$ is nonzero. ∎

**Lemma 3 (large squares).** If $2X<p$, at most $2\lfloor X/Y^2\rfloor$ primitive vectors of $L$ have norm at most $X$ divisible by $q^2$ for some prime $q>Y$.

*Proof.* All two-by-two minors of $G$ are divisible by $p$, because $\operatorname{adj}G=2pM$. In particular $p\mid N(v_1')N(v_2')-(v_1',v_2')^2$ for any two vectors. Suppose their norms are $mb_1^2,mb_2^2\le X$. Then $(v_1',v_2')\equiv\pm mb_1b_2\bmod p$. The inner product has absolute value at most $mb_1b_2\le X$ by Cauchy–Schwarz, so one of these congruences is equality over the integers. Equality in Cauchy–Schwarz forces collinearity. Primitive vectors on this line form a single sign pair. Now write the norm of each exceptional vector as $mq^2$, with $m\le X/Y^2$, and sum the bound of two vectors for each $m$. ∎

The uniqueness used here also follows for $X<p$ from Kaneko's Theorem 2′. A primitive Gross line gives an optimal embedding because the corresponding generator is primitive in $\mathcal O/\mathbb Z$, so the quadratic order it generates equals the intersection of its field with $\mathcal O$. Kaneko bounds below by $p^2$ the product of the absolute discriminants of two different optimal images from the same field. Lemma 3 applies this short-square-class restriction to the tail of a squarefree sieve. [Goren–Love, Proposition 3.6](https://arxiv.org/html/2307.16828#S3.SS2) · [Kaneko](https://www2.math.kyushu-u.ac.jp/~mkaneko/papers/06supersingular_j_invariants.pdf#page=2)

## 4. The first transverse line for small minima

Suppose $-d$ is nonfundamental and $d\le p^{1/4}$. Choose $z=z_0+4i$ on the class from Lemma 2 with $0\le z_0<4$ and $1\le i\le K=\lceil p^{7/20}\rceil$. Each vector $w_0+zv$ is primitive since its image in $L/\mathbb Zv$ is primitive. The centered lift and the table give

$$
4ap/d\le P(z)\le 4ap/d+O(dK^2)\le 3p/8+O(p^{19/20})<p/2
$$

uniformly for large $p$. Let $A$ be the product of the odd primes dividing $a$. First retain $i$ for which $\gcd(P(z),A)=1$. If $\rho_q$ is the number of roots modulo $q$ at a prime $q\mid A$, then $\rho_q\le2$ and $\rho_q<q$. By inclusion-exclusion and the Chinese remainder theorem, in any specified residue class of $i$ modulo $m$ coprime to $A$ the number retained is

$$
\delta K/m+O(3^{\omega(A)}),\qquad
\delta=\prod_{q\mid A}(1-\rho_q/q)\ge3^{-\omega(A)}.
$$

Indeed the sum of errors in rounding the progression lengths is bounded by $\prod_{q\mid A}(1+\rho_q)$. The elementary divisor bound gives $3^{\omega(A)}=p^{o(1)}$ uniformly. For $q\le Y=p^{1/3}$ odd and prime to $A$, the discriminant of $P$ is $-16ap\not\equiv0\bmod q$. There are at most two roots modulo $q^2$, including the case when $P$ is linear modulo $q$. Imposing each of these additional classes removes in total at most

$$
\left(2\sum_{j\ge3,\;j\ {\rm odd}}j^{-2}\right)\delta K
+O(Yp^{o(1)})<0.468\,\delta K+O(Yp^{o(1)}).
$$

For primes $q>Y$, Lemma 3 applies with $X=3p/8+O(p^{19/20})$, and costs $O(p^{1/3})$ vectors over the entire lattice. Both errors are $o(\delta K)$. At least one surviving candidate gives a fundamental discriminant. Consequently,

$$
4ap/d\le f(L)\le 4ap/d+O(dp^{7/10})\qquad(d\le p^{1/4},\ -d\text{ nonfundamental}).
$$

In particular the normalized error is $o(1)$ uniformly on this range. If $d\to\infty$ here, $4a/d\le4/\sqrt{3d}$ gives $f(L)=o(p)$.

## 5. The plane sieve for large minima

We prove the uniform estimate

$$
 f(L)\ll p(\log\log p)^4/\log p \qquad(d\ge p^{1/4}).
$$

Write $\ell=\log\log p$ and $X=p\ell^4/\log p$. In the plane of Section 2 consider the rectangle $0<z\le U_0,\ 0<y\le V_0$, with

$$
U_0=\kappa\sqrt{X/d},\qquad
V_0=\kappa\sqrt{Xd/(pa)},\qquad
\mathcal A=U_0V_0=\kappa^2 X/\sqrt{pa}.
$$

Here $\kappa>0$ is a sufficiently small absolute constant. We have $V_0\ll U_0$ by $d^2\ll pa$. Completing the square in $Q$ and using $|s|\le d/2$ gives $Q(z,y)\le X<p/2$ for large $p$. From $p^{1/4}\le d\ll p^{2/3}$ and $a\le\sqrt{d/3}$, both side lengths are at least $p^{1/20}$ eventually. Also $\mathcal A\gg p^{1/3}\ell^4/\log p$.

**Small primes.** Impose $z\equiv z_0,\ y\equiv1\bmod16$, choosing $z_0$ from Lemma 2. This ensures the dyadic condition for $Q(z,y)$. For each odd prime $q\le R=(\log p)^2$ exclude all zeros of $Q\bmod q$. By Lemma 2 their proportion $\beta_q$ is at most $2/q$, since the zero set of a nonzero binary quadratic form over $\mathbb F_q$ is a union of at most two lines or just the origin. Mertens' estimate and convergence of $\sum_{q\ge3}q^{-2}$ give

$$
\prod_{3\le q\le R,\ q\ {\rm prime}}(1-\beta_q)\gg(\log R)^{-2}.
$$

To apply this product to the rectangle, for any squarefree product $m$ of these primes count residues modulo $16m$. The number satisfying the dyadic condition and $m\mid Q$ is

$$
\frac{\mathcal A}{256}\prod_{q\mid m}\beta_q
  +O((U_0+V_0)m+m^2).
$$

Use the lower Bonferroni inequality with an odd cut at $s_0=20\log\log R+O(1)$. Its main term differs from the full product by at most the next elementary symmetric sum of the $\beta_q$, bounded by $(e\sum\beta_q/(s_0+1))^{s_0+1}=o((\log R)^{-2})$ since $\sum\beta_q\le2\log\log R+O(1)$. The moduli and their number are $\le R^{s_0+1}=p^{o(1)}$. The summed counting error is $(U_0+V_0+1)p^{o(1)}=o(\mathcal A/(\log R)^2)$. We therefore retain $\gg\mathcal A/\ell^2$ points. Remove pairs with a common prime factor larger than $R$ at a cost $\le\sum_{n>R}\lfloor U_0/n\rfloor\lfloor V_0/n\rfloor\ll\mathcal A/R$. Smaller common factors were excluded by the local conditions. The plane is saturated, so the remaining pairs give primitive Gross vectors.

**Intermediate primes.** A sublattice of $\mathbb Z^2$ of index $h$ has $O(1+\mathcal A/h)$ points in this rectangle primitive in $\mathbb Z^2$. Indeed, if the centered box of these side radii contains no two independent lattice points, there are at most two primitive points on its single line. Otherwise take two independent vectors in the box, spanning a sublattice of determinant $H$. Their fundamental parallelogram lies in twice the centered box. Translates in one coset have disjoint interiors and lie in three times the box when attached to points of the box. Thus there are $O(\mathcal A/H)$ points per coset, and $H/h$ cosets.

Put $Y=p^{1/3}\ell^{3/2}$. For $R<q\le Y$ with $q\nmid 2ap$, each projective root of $Q\bmod q$ is simple and lifts to one projective root modulo $q^2$. There are at most two. A primitive pair has a unit coordinate at $q$, so each root specifies one linear congruence of index $q^2$ (use the second chart if the first coordinate denominator vanishes). The cost of all these primes is $O(\mathcal A/R+\pi(Y))$ by the preceding bound. For $q>R$ dividing $a$, reduction gives a binary form of rank one because its determinant is zero and Lemma 2 excludes rank zero. Even $q\mid Q$ puts a pair in one index-$q$ sublattice. The cost is $O(\omega(a)(1+\mathcal A/R))$, where $\omega(a)\ll\log p$. The square of $p$ itself exceeds $X$.

**Large primes.** By Lemma 3, primes above $Y$ exclude at most $2X/Y^2$ primitive vectors. Now

$$
\pi(Y)\ll p^{1/3}\ell^{3/2}/\log p,\qquad X/Y^2=p^{1/3}\ell/\log p,\qquad
\mathcal A/\ell^2\gg p^{1/3}\ell^2/\log p.
$$

Every exclusion after the small-prime sieve is $o(\mathcal A/\ell^2)$. A primitive vector remains with fundamental norm discriminant and $Q\le X$. This proves the large-minimum estimate.

## 6. The extremal limits

Along any sequence of lattices with $d\to\infty$, Sections 4–5 give $f(L)/p\to0$. For fundamental $-d$ this follows directly from $f(L)=d\ll p^{2/3}$. For bounded $d$, pass to a subsequence with $d$ and its reduced binary block fixed. Its limiting ratio is zero for fundamental $-d$, and $4a/d$ otherwise. This subsequence argument applies in particular to maximizing lattices, as the number of types for each $p$ is finite. Section 2 now proves the upper limit $3/8$ and supplies examples at every sufficiently large $p\equiv5\bmod8$. All other blocks have slope at most $1/3$. Thus eventually every maximizer on this progression has the indicated $d=32$ block. Outside this progression the maximum slope is $1/3$, realized by $d=12$ at every sufficiently large $p\equiv2\bmod3$ there. All remaining slopes lie a fixed distance below $1/3$ by the explicit bound for $d\ge49$ and the finite list for $d\le48$. In particular small fixed neighborhoods of these two top slopes capture, eventually, exactly the two disjoint progressions just described. Their densities among the primes are $1/4$ and $3/8$, respectively, by the prime number theorem in progressions.

To prove the lower limit, take $T\to\infty$ and use Dirichlet's theorem to choose successively larger primes $p>T$ with $p\equiv1\bmod\operatorname{lcm}(1,\ldots,T)$. Any vector of norm $n\le T$ gives a quadratic order of discriminant $-n$, whose field discriminant divides $-n$. The corresponding primitive quadratic character has conductor $\le T$, so $p$ splits in that quadratic field. The field cannot embed in a quaternion algebra ramified at $p$, a contradiction. Thus even the smallest $d$ among all types exceeds $T$ on this sequence. The preceding growing-minimum bounds apply to the maximizing types and give $M(p)/p\to0$.

### A sharper error for a fixed block

For fixed nonfundamental $-d$, write $D=4ap$ and $t=dz+s$, so $dP(z)=D+t^2$. In addition to the dyadic condition, fix a residue class giving $q\nmid P(z)$ at every odd $q\mid da$, by Lemma 2. This gives one progression in $z$ of modulus $B=O_d(1)$. Take $H=C D^{1/4}(\log D)^2$ and $H<t\le2H$. There are $K=H/(dB)+O(1)$ candidates. At each odd prime $q\nmid 2dap$ there are at most two roots modulo $q^2$. Set $Y=\delta H\log H$. For $\delta>0$ sufficiently small in terms of $d$, primes up to $Y$ cost at most $0.468K+2\pi(Y)<0.6K$ eventually. Here $Y<p$.

For $q>Y$ with $q^2\mid P(z)$, necessarily $q^2\mid D+t^2$. In the full integer interval $(H,2H]$, Friedlander and Iwaniec, equation (4.1), bound the total number of such divisibilities by

$$
\ll \tau(D)(\log D)^2
\left(HD^{1/6}Y^{-2/3}+D^{1/3}Y^{-1/3}
 +D^{1/2}H^{-1}+H^2Y^{-2}+H^{4/3}D^{-1/3}\right).
$$

Their range $D^{1/4}\le4H\le\sqrt D$ holds eventually and $\tau(D)=O_d(1)$. On dividing by $K$, the first term is $O_d((\delta C)^{-2/3})$. The second and third are $O_{d,\delta,C}((\log D)^{-1})$ and $O_{d,C}((\log D)^{-2})$, respectively. The last two also tend to zero. Choose $C$ after $\delta$ so that the total is less than $0.3K$ before division. A survivor gives

$$
4ap/d\le f(L)\le4ap/d+O_d\bigl(\sqrt p\,(\log p)^4\bigr).
$$

Applying this to the maximizing $d=32$ block proves the error term of Theorem 1. The same estimate applies to the $d=12$ maximizing block on the second progression. [Friedlander–Iwaniec, §4](https://doi.org/10.1017/S0013091508000989)

## Finite verification and review

The accompanying programs cover the 95 primes from 5 through 509 and all 1,323 order types in these characteristics. Lattice enumeration at $p=59,97,293,389,509$ yields $M(p)=20,23,111,152,191$, respectively. An independent computation from reductions of CM class polynomials recovers the same multiset of least absolute discriminants at each prime and checks the supersingular orbit list against the Hasse invariant. The lattice program also checks the reduced-block table and the two congruence tests. [Lattice verification](verify.py) · [CM verification](check_cm.py)

From the repository root, run

~~~sh
python -B paper/fundamental-cm/verify.py
uv run paper/fundamental-cm/check_cm.py
~~~

The manuscript and computational checks were developed with AI assistance. The application of Kaneko's same-field bound to the large-square tail, the uniform transition between the line and plane estimates, and the bibliographic priority of the extremal statement are open to independent expert review.
