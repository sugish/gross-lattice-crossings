# Where signs become necessary

Fix a positive-volume rectangular box, one parity of the vector, and
a smooth nonnegative compactly supported test $\phi\not\equiv0$ in the
[distinct-minor problem](diagonal-v20.md#1-parameters-and-coefficients).
Recall that $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$, $B=U^2$,
$T=H^2U$, $N=RB$ and $Q=BH^\tau$ with the prescribed $\tau$.
Write $e(t)=\exp(2\pi i t)$ and $x_+=\max(0,x)$.

## 1. A sharp threshold for taking positive parts

Let $2/3\le\beta\le6/7$. A label $l=(D,d,j)$ with $d\mid D$,
$d>Q$ and $j$ reduced has frequency $\theta_l=j/d$ and coefficient
$$
 c_l=e(n_0\theta_l)A_D(j/d).
$$
This already sums the vector weights and **all** blocks of determinant
$D$ before taking any positive part. Write $\xi=\|\theta_l-\theta_{l'}\|$
for circular distance. For ordered labels of distinct minors with
$0<\xi\le Y/R^3$, set
$$
 \begin{aligned}
 P_*(Y)&=\sum_{\substack{d=D,\,d'=D'\\(D,D')=1}}
   (1-8N\xi)_+\,\big(\Re(c_l\overline{c_{l'}})\big)_+,\\
 A(Y)&=\sum_{l,l'}(1-8N\xi)_+ |c_l c_{l'}|.
 \end{aligned}
$$
The restrictions on distance and distinct minors apply to both sums.
In particular $P_*$ uses only **coprime full denominators**.

**Theorem.** For any fixed $\varepsilon>0$, uniformly in the local
interval and integer center $n_0$, if $H R^\varepsilon\le Y\le1/(8h)$,
then
$$
 \frac{Y}{H}\,R^{-o(1)}
 \le \frac{P_*(Y)}{(Th)^2}
 \le \frac{A(Y)}{(Th)^2}
 \le \frac{Y}{H}\,R^{o(1)}. \tag{1}
$$
The notation permits any small fixed power loss in either direction.
For $Y\le HR^{-\varepsilon}$ the normalized absolute sum saves a power
by [the upper bound (2)](near-v21.md#1-statement). That bound also
gives the last inequality of (1), since $Th\gg1$ in this range.
Thus the dividing exponent of the **absolute-value method** is
$1-\beta$ in the variable $Y$. No constant at $Y\asymp H$ is asserted.

At $\beta=6/7$ the full triangle has normalized positive part of order
$R^{5/7+o(1)}$ even with the two restrictions. A signed estimate may
be much smaller. Equation (1) says nothing against the proposed exponent
$2/7$ for the first return.

## 2. A large set of full denominators

Use $\lesssim$ for inequalities allowing $R^{o(1)}$. There are
$\gg T/(\log R)^2$ blocks with no prime below $z=R^\rho$ dividing $D$,
for sufficiently small fixed $\rho>0$. To see this, fix any even
diagonals $a,b$ in their intervals and vary $u$ over the odd integers
of its interval. At each odd prime below $z$ forbid the roots of
$u^2=ab$, padding to exactly two forbidden classes if necessary.
The prime two has no forbidden class. For squarefree odd $d$ the
intersection of the forbidden conditions has density
$2^{\omega(d)}/d$ on this progression and counting error
$O(2^{\omega(d)})$ by CRT. The Euler product is comparable to
$(\log z)^{-2}$ by Mertens' theorem and satisfies the dimension-two
product bounds uniformly on subintervals of primes.
Apply [the fundamental lemma, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
with level $R^{1/4}$, choosing $1/(4\rho)$ sufficiently large.
The summed remainder is $O(R^{1/4}\log R)=o(U/\log^2 R)$.
Among the survivors, $(a,u)>1$ requires a prime divisor of $a$
at least $z$, costing $\lesssim 1+U/z$ choices. Removing them
ensures primitivity. Sum over the $\gg H^2$ diagonal pairs.

Let $m_D$ be the number of all primitive blocks of that determinant
in the box. As $\beta\ge2/3$, [the elementary estimate (1)](diagonal-v20.md#1-parameters-and-coefficients)
gives $\sum_D m_D^2\lesssim T$. Discard determinants with
$m_D>R^\mu$ for any sufficiently small fixed $\mu>0$. This loses
$\lesssim TR^{-\mu}$ blocks. Retain each remaining rough determinant
with **all** its blocks, and denote the set of minors by $\mathcal D_0$.
We have $\sum_{\mathcal D_0}m_D\gg T/(\log R)^2$.

For one block and $d\mid D$ put $k=D/d$. Its proper-denominator energy
satisfies, uniformly for $D\in\mathcal D_0$,
$$
 \sum_{d\mid D,\ d<D}\sum_{j\bmod d}^{*}|A_C(j/d)|^2
 \lesssim h(R^{-\rho/2}+R^{-\beta/2}). \tag{2}
$$
Indeed $k\ge z$. For $d>1$, use the
[dual fourth-moment argument](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
with $V=R^\delta/\sqrt h$ for arbitrarily small $\delta>0$.
The Poisson identity and orthogonality there hold at every divisor.
For $k\le V^2$ the fourth moment is $\lesssim h^4 V^4/(kd)$,
so Cauchy gives $\lesssim h^2 V^2/\sqrt k$ for the second moment.
For $k>V^2$ the dual energy is $\lesssim V^2$. Indeed if the short
vectors span the plane there are $O(1)$ of them by slicing, and if
they lie on a line the two-squares bound in the same proof applies.
The resulting second moment is $\lesssim h^2 V$. The constant frequency
costs $O(h^2)$. Sum over divisors and take $\delta$ arbitrarily small.
This proves (2) without squarefreeness.

## 3. The absolute mass of the coefficients

On the entire grid $j\bmod D$ the sum of squares of the grouped
coefficients is at least a constant times $m_Dh$. Indeed orthogonality
counts pairs with the same residue, all weights are nonnegative, and
identical vectors in each block alone contribute
$m_D D^{-1}\sum_{v\equiv\epsilon\bmod 2}\phi(v/U)^2\gg m_D h$.
By Cauchy, (2) costs at most $m_D^2$ times its right hand side for
the grouped coefficient. Choose $0<\mu<\min(\rho,\beta)/4$.
Writing $\mathcal L_0$ for full labels at minors in $\mathcal D_0$,
we obtain
$$
 \sum_{\mathcal L_0}|c_l|^2\gg Th/(\log R)^2,\qquad
 \sum_{\mathcal L_0}|c_l|^4\lesssim R^{3\mu}T h^2/R^2 .
$$
The second inequality uses the fourth moment with $k=1$ and
$\sum_{\mathcal D_0}m_D^4\ll R^{3\mu}T$.
By interpolation the square of the sum of absolute values is at least
the cube of the second moment divided by the fourth moment. Hence
$$
 \left(\sum_{\mathcal L_0}|c_l|\right)^2
 \ge R^{-3\mu-o(1)} T^2 R^2 h. \tag{3}
$$

## 4. A lower bound in each frequency partition

Split the circle into $J=\lceil 2R^3/Y\rceil$ equal half-open cells.
Within each cell, for $v_l=(\Re c_l,\Im c_l)$ form the real matrix
$M=\sum_{v_l\ne0}v_l v_l^t/|v_l|$. Then
$$
 \sum_{l,l'}|\Re(c_l\overline{c_{l'}})|
 \ \ge\ \mathrm{tr}(M^2)
 \ \ge\ \tfrac12(\mathrm{tr}M)^2
 =\tfrac12\left(\sum_l|c_l|\right)^2 .
$$
The first inequality follows termwise by Cauchy. The second follows
by squaring the difference of the diagonal entries. The signed sum
in a cell is $|\sum_l c_l|^2\ge0$, so the sum of positive parts
is at least half the absolute sum. Summing over cells and applying
Cauchy gives at least $(\sum_{\mathcal L_0}|c_l|)^2/(4J)$.

Distinct points of one determinant cannot lie in the same cell,
since $Y/R^3\ll1/N=o(1/D)$. The diagonal costs $\lesssim Th$
by the [full-grid energy bound](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction)
and $\sum m_D^2\lesssim T$. Every remaining same-cell pair has
triangular weight at least $1/2$. With $A=Y/R$, the lower bound before
imposing coprimality is therefore
$$
 \gg R^{-3\mu-o(1)}T^2 h A
$$
provided $3\mu<\varepsilon$, by (3) and $TA=(Th)Y/H\gg R^\varepsilon$.

## 5. Removing common factors

For each retained $D$, the number of possible $E\ne D$ sharing
a prime with $D$ is $\lesssim T/z$. For each prime $\ell\mid D$
we have $\ell\ge z$, and each diagonal pair in the partner leaves
at most two residue classes of the new off-diagonal coordinate
modulo $\ell$. This costs $O(H^2(1+U/z))$ before summing over the
prime divisors. Take $\rho<1/7$.

For clarity, restrict the proof of [the near-pair upper bound](near-v21.md#3-counting-two-short-relations-at-once)
to this symmetric relation. Each row has at most $K\lesssim T/z$
minor shifts. In one dyadic range let $K_D(J')$ count these shifts
satisfying (6) of that note at the grid index $J'\bmod D$, with
partner multiplicities. Its row estimate (9) gives
$$
 D^{-1}\sum_{J'\bmod D} K_D(J')^2
 \lesssim R^{2\mu} K A(1+K(h+A)).
$$
Apply Cauchy as in §4 there. The first squared factor is
$\lesssim T h^2$, and there are $O(T)$ source determinants.
As $A\ge h$ the total absolute contribution is
$$
 \lesssim R^\mu T h \big(\sqrt{KA}+KA\big)
 \lesssim T^2 h A\, R^\mu
 \left((zTA)^{-1/2}+z^{-1}\right).
$$
This is negligible if $8\mu<\min(\rho,\varepsilon)$.
Dividing by $(Th)^2$ and taking $\mu$ arbitrarily small proves (1).
The proof even works with the sum restricted to rough determinants.

The same argument can exclude pairs admitting representatives that
share a diagonal entry or have equal absolute off-diagonal entries.
For fixed $D$ these have at most $O(R^\mu(HU+H^2))$ possible partners,
still $O(T/z)$ when $\rho+\mu<1/7$. One can also exclude
$|D-E|\le B R^{-\rho}$: fixing the second diagonal and off-diagonal
of the partner leaves $O(1+HR^{-\rho})$ first diagonals.

The estimate concerns taking positive parts **frequency by frequency**.
It does not rule out taking a positive part after summing an entire
row, as in [the row criterion](joint-moment-v21.md).
