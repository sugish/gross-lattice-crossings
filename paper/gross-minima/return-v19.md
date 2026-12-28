# A return to the cubic shape for almost all primes

Let $L_E$ denote the Gross lattice of a geometric supersingular class in
characteristic $p$, with lengths divided by $(2p)^{1/3}$. Write
$\lambda_3$ for the third successive **length** and put

$$
 h_p=\min_{[E]}3\log\lambda_3(L_E).
$$

**Theorem.** Fix $0<\alpha<4/21$. There is a $\delta=\delta(\alpha)>0$
such that, among $P<p\le 2P$, at most $O_\alpha(P^{1-\delta})$
primes fail to satisfy
$$
 h_p\le p^{-\alpha}.
$$
In fact, on the same range outside a power-saving exceptional set, there
are $\gg_\alpha p^{1-7\alpha/2}/\log p$ distinct Gross shapes with
$3\log\lambda_3\le p^{-\alpha}$. No hypothesis about primes in short
intervals or independent sampling is required.

The proof counts symmetric matrices of **prescribed** determinant in an
anisotropic box. We first work over almost all integers. Two features
matter. The leading minors lie in a short interval. Also, grouping
different binary blocks of the same determinant *before* taking the
Fourier second moment replaces their multiplicity squared by their
multiplicity for nonzero dual norms.

The [extension to all primitive blocks](return-haar-v19.md) gives the
Haar main term in this same power range. It includes the
[finite checks](return-haar-v19.md#6-finite-checks) and the
[scope of the Lean proofs](return-haar-v19.md#7-formal-scope).

## 1. The box and the determinant equation

Set $R=P^{1/3}$ and $h=cP^{-\alpha}=cR^{-\beta}$ with $\beta=3\alpha<4/7$.
We take a sufficiently small fixed $c>0$ at the end. Use the scales
$$
 H=Rh,\quad U=R\sqrt h,\quad B=R^2h,\quad N=R^3h,\quad
 T=H^2U=R^3h^{5/2}.
$$
Partition $(P,2P]$ into $O(1/h)$ intervals $I$ of length comparable
to $N$, and write $t=(2\inf I)^{1/3}$. All constants below are uniform
in $I$. The notation $\lesssim$ allows a factor $R^{o(1)}$.

Take
$$
 C=\begin{pmatrix}a&u\\u&b\end{pmatrix},\qquad
 a,b\in[t,t+H]\cap2\mathbb Z,\quad 1\le u\le U,\quad (a,u)=1,
 \qquad D=ab-u^2 .
$$
Here $u$ is odd, $D$ is odd, $(a,D)=1$, $D\asymp R^2$, and all $D$
belong to one interval $\mathcal J$ of length $O(B)$. Both $C$ and
$\operatorname{adj}C$ have eigenvalues comparable to $R$.

For $v=(x,y)^t$ put
$$
 Q_C(v)=b x^2-2u xy+a y^2,\qquad s_C(v)=a y-u x.
$$
Since $aQ_C(v)=s_C(v)^2+Dx^2$, the matrix
$$
 M=\begin{pmatrix}C&v\\v^t&\ell\end{pmatrix},
 \qquad \ell=\frac{2n+Q_C(v)}{D}
 \tag{1}
$$
has integral entries if and only if
$$
 n+\overline{2a}\,s_C(v)^2\equiv0\pmod D .
 \tag{2}
$$
A bar denotes a modular inverse in the indicated modulus. In this case
$\ell$ is even, $M$ is positive definite for $n>0$, and $\det M=2n$.
For $n\in I$ and $\|v\|_\infty\le U$, we have $\ell=t+O(H)$.

When $n=p$ is prime, the [even Clifford correspondence](../fundamental-cm/draft.md)
([Voight, Chapter 22](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_22))
gives a definite quaternion order of reduced discriminant $p$. Its algebra
must ramify at a finite place, so that place is $p$ and the order is
maximal. Deuring's correspondence realizes its type by a geometric
supersingular class. The Gross Gram matrix is $G=\operatorname{adj}M$.
The diagonals of $G/(2p)^{2/3}$ are $1+O(h)$ and the other entries
are $O(\sqrt h)$. Thus $3\log\lambda_3\ll h$ by using the basis in (1).
A single shape accounts for at most 48 such matrices for large $P$.
Indeed a unimodular change between two such Gram matrices has columns
of squared Euclidean length less than two, hence is a signed permutation.
The Gram matrix determines $M=2pG^{-1}$.

## 2. A supply of blocks and their second moment

Retain only squarefree $D$ with all prime factors at least $z=R^\gamma$
for a sufficiently small absolute $\gamma>0$. Let $m_D$ count retained
blocks giving $D$. We claim
$$
 \sum_D m_D\gg T/\log R,\qquad
 \sum_D m_D^2\lesssim T^2/B .
 \tag{3}
$$

For the second bound even the unrestricted blocks suffice. If
$ab=a'b'$ then $u=u'$ and the divisor bound gives $\lesssim T$ pairs.
Otherwise $(u-u')(u+u')=ab-a'b'$ gives $\lesssim 1$ choices per
quadruple of diagonal entries, hence $\lesssim H^4$ pairs. Here
$H^4=T^2/B$ and $T/B=Rh^{3/2}\gg1$.

There are $\gg HU$ choices of $(a,u)$ with $(a,u)=1$. For example
restrict to odd $u$ and exclude common odd prime divisors by a union
bound. Their main fractions sum to less than one and the total rounding
error is $O((H+U)\log R+U)=o(HU)$. For fixed $(a,u)$, write $b=2b'$.
Each prime below $z$ excludes one residue class of $b'$ or none.
In the latter case exclude one arbitrary class as well. By CRT this is
ordinary sieving of a translated interval. The
[fundamental lemma of sieve theory, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
with $g(q)=1/q$ at primes, level $R^{1/4}$, and sufficiently large
fixed $s=1/(4\gamma)$ leaves $\gg H/\log R$ choices. Indeed the
dimension-one condition is Mertens' estimate and the total remainder
is $O(R^{1/4})$ since the discrepancy per squarefree divisor is at most
one. This is $o(H/\log R)$. Finally the possible $D\in\mathcal J$
divisible by a prime square $q^2$ with $q\ge z$ number
$O(B/z+R)$. Cauchy–Schwarz with the unrestricted second bound makes
their cost $\lesssim T(z^{-1}+R/B)^{1/2}=o(T/\log R)$, proving (3).

## 3. Fourier coefficients at one determinant

Fix a nonzero smooth function $0\le\phi\le1$ compactly supported
in $(-1,1)^2$. Count solutions of (2) over all retained blocks and
$v\in\mathbb Z^2$, with weight $\phi(v/U)$, and call the count $F(n)$.
Write $e(x)=\exp(2\pi i x)$ and $e_d(x)=e(x/d)$. Orthogonality gives
$$
 F(n)=M_0+\sum_D\sum_{\substack{d\mid D\\d>1}}
     \sum_{j\bmod d}^{*} A_D(j/d)e_d(jn),\qquad
 M_0=\sum_D\frac{m_D}{D}\sum_v\phi(v/U)\gg Th/\log R ,
 \tag{4}
$$
where the star restricts to units. The coefficient $A_D$ is the sum
over $C$ of determinant $D$ of
$$
 A_C(j/d)=\frac1D\sum_v\phi(v/U)e_d(j\overline{2a}\,s_C(v)^2).
$$
The following bounds hold for **every** divisor $d>1$ of $D$:
$$
 |A_D(j/d)|\ll m_D/\sqrt d,\qquad
 \sum_j^* |A_D(j/d)|^2\lesssim m_D^2 h^2+m_D h .
 \tag{5}
$$
If $d\le U$, one also has
$$
 \sum_j^* |A_D(j/d)|^2\lesssim m_D^2 h^2 .
 \tag{6}
$$
For (6), each residue of $s_C(v)$ receives $O(U^2/d)$ weight by
solving for $y$ at each $x$. Each square residue has at most
$2^{\omega(d)}$ roots since $d$ is odd and squarefree, even for
nonunits. Thus every residue of $\overline{2a}s_C(v)^2$ receives
$\lesssim m_D U^2/d$ weight over all blocks. Orthogonality over all
$j\bmod d$ proves (6).

### Transforming the large denominators

For $r\bmod D$ let
$$
 W_C(r)=D^{-1}\sum_v \phi(v/U)e_D(-r s_C(v)).
$$
Poisson summation gives
$$
 W_C(r)=\frac{U^2}{D}\sum_{\substack{w\in\mathbb Z^2\\s_C(w)\equiv ar\bmod D}}
          \widehat\phi\big(U(\operatorname{adj}C)w/D\big),
 \tag{7}
$$
using the Fourier transform with negative sign. Indeed the frequency
vectors are $r(-u,a)^t+D\mathbb Z^2$, exactly the displayed vectors
$(\operatorname{adj}C)w$ since the second column is $(-u,a)^t$,
$D\mathbb Z^2=(\operatorname{adj}C)C\mathbb Z^2$, and
$\ker(s_C\bmod D)=C\mathbb Z^2$ by surjectivity and index.
Each $w$ occurs once as $r$ varies. Its summand, including the prefactor,
is $O_L(h(1+\sqrt h\,|w|)^{-L})$ for every fixed $L$, so their total
absolute sum is $O(1)$.

Write $D=kd$. Fourier inversion on the $s$ residue gives
$$
 A_C(j/d)=\sum_{r\bmod D} W_C(r)
       \frac1D\sum_{s\bmod D} e_D(rs)e_d(j\overline{2a}s^2).
$$
The inner average vanishes unless $k\mid r$. In that case completing
the square gives
$$
 d^{-1/2}\epsilon_d\,\chi_d(2j)\chi_d(a)
             e_d\big(-\overline{2jk^2}\, Q_C(w)\big)
 \tag{8}
$$
for each summand of (7), where $\chi_d$ is the Jacobi symbol and
$|\epsilon_d|=1$ depends only on $d$. Here $(k,d)=1$ by squarefreeness.
Indeed $Q_C(w)\equiv ar^2\bmod D$, so the constant from translating
the square is $-a(r/k)^2/(2j)$ modulo $d$. The Gauss factor follows
by CRT from the prime case, where multiplying the quadratic coefficient
by a unit scales the sum by its quadratic character, and the squared
absolute value is the prime by the invertible substitution
$(x,y)\mapsto(x-y,x+y)$. The first bound of (5) follows at once.

### Why different blocks share few nonzero dual frequencies

Fix a small $\eta>0$ with $2\eta<1-\beta$. Up to an error smaller
than any prescribed inverse power of $R$ we may keep just
$|w|\le R^\eta/\sqrt h$ in (7). The surviving norms satisfy
$$
 0\le m=Q_C(w)\ll R^{1+2\eta}/h<D,\qquad k\mid m.
$$
The divisibility follows from $k\mid r$ and $m\equiv ar^2\bmod D$.
Consequently **equal residues of $m$ modulo $d$ imply equal integer
norms**, including at proper divisors $d$ of $D$.

For each positive $m$ there are $\lesssim 1$ pairs $(C,w)$ with
$\det C=D$ and $Q_C(w)=m$. Divide $w$ by its content first, at a
divisor-bound cost. For primitive $w$, complete it to an oriented
integer basis and shear the other vector. In that basis the form has
Gram matrix
$$
 \begin{pmatrix}m&b_0\\ b_0&(D+b_0^2)/m\end{pmatrix},
 \qquad 0\le b_0<m,\quad b_0^2\equiv-D\pmod m .
$$
There are $\lesssim 1$ such roots. At odd primes not dividing $D$
there are at most two lifts at any power. A prime dividing $D$ allows
one root at the first power and none higher. At two there are at most
four since $D$ is odd. For each fixed displayed matrix, any two of the
original marked forms are related by an integral isometry carrying one
marked vector to the other. Since all original Gram matrices have
eigenvalues comparable to $R$, its entries are bounded absolutely.
Thus the number of possibilities per root is $O(1)$.

Drop the common unit phase in (8) and sum squares over $\bar j$, extending
from units to all residues for an upper bound. Orthogonality cancels the
factor $1/d$ and gives a sum of squared grouped coefficients at each
integer norm. At zero only $w=0$ occurs, giving $O(m_D^2h^2)$. For
positive norms the maximum absolute grouped coefficient is $\lesssim h$
by the representation bound and (7), and the sum of their absolute
values is $O(m_D)$. This proves the second bound of (5).

## 4. Spacing with denominators in a short interval

Keep the frequencies $\theta=j/d$ in (4) labelled by $D$, even where
several copies give the same fraction. Let $K(\theta)$ count all labels
within circular distance $1/N$ of $\theta$. We have
$$
 \frac1N\sum_{n\in I\cap\mathbb Z}|F(n)-M_0|^2
 \ll \sum_{D,d,j} K(j/d)|A_D(j/d)|^2 .
 \tag{9}
$$
For a direct proof, translate the integer interval to $|n|\le 2N$,
absorbing a phase into the coefficients (take $|I|\le2N$). Place at
each frequency an arc of radius $1/(10N)$ weighted by its coefficient.
For $|n|\le2N$ the absolute Fourier multiplier of the arc is
$\gg1/N$. Parseval on the circle now gives (9), since an intersection
has length $O(1/N)$ and each cross product is bounded by half the
sum of the two squared absolute values.

Each $D'\in\mathcal J$ supplies at most one label in this neighborhood:
its full frequency grid has spacing $1/D'\gg1/N$. Such a label requires
$$
 \|D'\theta\|_{\mathbb R/\mathbb Z}\le C_0/(Rh).
$$
Put $J=\lfloor c_0 Rh\rfloor$ with $c_0>0$ sufficiently small.
If $1<d\le J$ this forces $d\mid D'$, hence $K(j/d)\ll1+B/d$.
If $d>J$ we claim
$$
 K(j/d)\ll R+E_d(j),\qquad
 \frac1d\sum_j^* E_d(j)\ll\log R,\qquad E_d(j)\ge0.
 \tag{10}
$$
Indeed the indicator of the last distance condition is majorized by
a constant times $J^{-2}|\sum_{l=1}^J e(lD'\theta)|^2$. On summing
over the entire interval of integers in $\mathcal J$, the constant
term contributes $O(B/J)=O(R)$. The remaining terms are bounded by a
constant times
$$
 E_d(j)=\frac1J\sum_{1\le l<J}
       \|lj/d\|_{\mathbb R/\mathbb Z}^{-1}.
$$
For $l<d$ and $j$ a unit the denominator is nonzero. Extending to all
$j$ with $lj\ne0\bmod d$ gives an average $O(\log d)$ since each
nonzero multiple of $(l,d)$ occurs $(l,d)$ times. This proves (10).

## 5. The exceptional set

For $d\le J$ use (6) and $d\ge z$. For $d>J$ use the energy estimate
in (5) on the $R$ term of (10) and the pointwise estimate on the
$E_d(j)$ term. Absorb divisors of $D$ and logarithms into $R^{o(1)}$.
Equations (3) and (9) give
$$
 \begin{aligned}
 \frac1N\sum_{n\in I\cap\mathbb Z}|F(n)-M_0|^2
 &\lesssim \sum_D\big((1+B/z)m_D^2h^2+
                        R(m_D^2h^2+m_D h)+m_D^2\big),\\
 \frac1{NM_0^2}\sum_{n\in I\cap\mathbb Z}|F(n)-M_0|^2
 &\lesssim
  z^{-1}+\frac{1}{Rh}+\frac{1}{R^2 h^{7/2}}+\frac{1}{R^2 h^3}.
 \tag{11}
 \end{aligned}
$$
All four terms save a fixed power for $\beta<4/7$. Chebyshev's
inequality and summation over the intervals therefore leave at most
$O(P^{1-\delta})$ integers with $F(n)<M_0/2$. Take the primes among
the remaining integers. By (1) and the bounded multiplicity of the
shapes they yield $\gg Th/\log R$ distinct shapes each. Choosing
$c$ sufficiently small ensures $3\log\lambda_3\le p^{-\alpha}$.
The prime number theorem is needed only to express the exceptional
count as relative density zero among primes.

## 6. Scope and the next obstruction

[Pham, Theorems A and B](https://arxiv.org/pdf/2611.18167#page=4)
treat geometric classes at each prime. The
[earlier shrinking-window argument](window-transfer-v17.md) gives a
relative asymptotic for every sufficiently large prime in a range
depending on the effective Sobolev parameters. The present explicit
exponent allows a sparse exceptional set, and the lower count has a
logarithmic loss from the sieve on $D$. [Kotsovolis and Woo,
Theorem 1.8](https://arxiv.org/pdf/2312.11445#page=4) count prime
determinants of symmetric matrices in expanding regions. Counting
matrices with prime determinant in aggregate would not control the
number of distinct prime values in these narrowing boxes.

The first obstruction in (11) as $\alpha$ increases is $R/(Th)$.
It comes from the $O(R)$ neighboring rational frequencies in (10)
times the positive dual norms in (5). A second moment saving across
different $D$ would be needed to improve that term by this method.
At $\alpha\ge2/9$ the use of $T^2/B$ alone in (3), and the pointwise
treatment of the spacing error, also need revision. The argument
does not establish the heuristic exponent $2/7$ or a Poisson law.

## 6. Why an estimate uniform in the coefficients cannot save the factor R

For the **retained** family in Section 2, take just the labels with
$d=D$ and $(j,D)=1$. By (3) and Cauchy–Schwarz there are at least
$B R^{-o(1)}$ distinct $D$. The elementary inequality
$D/\varphi(D)\le 2^{\omega(D)}\le \tau(D)$ gives at least
$L\ge B R^{2-o(1)}$ distinct reduced fractions. Partition the circle
into $\lceil N\rceil$ equal arcs. The number of ordered pairs at
distance at most $1/N$, including the diagonal, is at least
$L^2/\lceil N\rceil$ by squaring the occupancies. The average number
of neighbors is therefore at least $R^{1-o(1)}$.

In fact suppose the left side below admits the displayed bound for
every complex coefficient family on these labels,
$$
 N^{-1}\sum_{n\in I\cap\mathbb Z}
 \left|\sum_\theta c_\theta e(n\theta)\right|^2
 \le C\sum_\theta |c_\theta|^2 .
$$
Fix any integer $n_0\in I$ and take $c_\theta=e(-n_0\theta)$.
The single term at $n_0$ forces $C\ge L/N\ge R^{1-o(1)}$.
Both finite inequalities are [checked in Lean](../../lean/GrossCrossings/Directional/ReturnCrowding.lean).
They put no lower bound on the error for the actual coefficients in (8).
They isolate the need to use information about those coefficients if
one wants a uniform power improvement here.

For comparison, [Baier, Corrigan, Lynch and Zhao](https://arxiv.org/abs/2611.38704)
study large sieve bounds for moduli from a fixed univariate polynomial.
[Shparlinski and Xiao](https://arxiv.org/abs/2601.10113) study shifted
bilinear sums of Salié sums modulo a single prime. Our cross terms
involve varying determinants $ab-u^2$ and their dual norm weights.
