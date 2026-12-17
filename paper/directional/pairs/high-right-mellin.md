# Excising large Mellin values from the signed test

Use the [dyadic blocks of the signed test](strip-balanced-characters.md#5-a-test-using-only-congruences)
after discarding [noncubefree rows](strip-cubefree.md). On each block
the smaller scale satisfies $P^{0.3759}\le U\le\sqrt{2P}$,
$V=P/U$. Split the classes modulo four between the coefficients.
Put
$$
 A_\chi(t)=\frac1U\sum_{U\le u<2U}\alpha_u\chi(u)(u/U)^{it},\qquad
 B_\chi(t)=\frac1V\sum_{V/2\le v\le2V}\beta_v\chi(v)(v/V)^{it}.
$$
The factors include the indicator coefficients of each rectangle.
We allow any common coefficients bounded by $P^{o(1)}$.

**Proposition.** In each retained row remove every character in
the high projection for which **at least one** of the following
occurs, with $t$ real:
$$
\begin{array}{ll}
 |A_\chi(t)|\ge P^{-0.03125},& |t|\le P^{0.25013},\\
 |B_\chi(t)|\ge P^{-0.0625},& |t|\le P^{0.25013},\\
 |A_\chi(t) B_\chi(t)|\ge P^{-0.0625},& |t|\le P^{0.5}.
\end{array}                                                       \tag{1}
$$
Take the union across all the fixed rectangles, residue classes
and dyadic blocks. Removing the entire contribution of these characters
changes $F_{\rm high}$ by $o(B_P)$. One may close the sets under
conjugation. Thus large twists of the indicated sizes cannot alone
account for a failure of the signed estimate. This conclusion does
not imply the desired lower bound for the other characters.

## 1. Why these frequencies occur

In the [character expansion](high-right-gram.md), for fixed $r,\chi$
put $D_\chi(s)=\sum_j V_{r,j}(s)\overline{\chi(-4j^2)}$ and
$$
 G_\chi(y)=D_\chi((P e^y-Z_r)/Y_r),\qquad T=P^{0.250125}.
$$
Its support has length $O(1/T)$, and the derivative of order $k$
is $O_k(H T^k)$ by the product rule. With
$\widehat G(t)=\int G(y)e^{-ity}\,dy$, Fourier inversion gives the
contribution on this block, before normalization and division by
$\varphi(q)$, as
$$
      \frac{P}{2\pi}\int_{\mathbb R}
                   \widehat G_\chi(t) A_\chi(t)B_\chi(t)\,dt .
$$
Integration by parts bounds $\widehat G_\chi(t)$ by
$O_k((H/T)(1+|t|/T)^{-k})$. The part beyond $P^{0.25013}$ is
negligible to any power by taking $k$ sufficiently large. The
last test in (1) also controls the product at much larger heights.

## 2. Counting the characters

We give direct estimates including imprimitive characters. For
context these are special cases of hybrid mean-value and large-value
methods such as [Chen–Gupta–Li, (1.2) and (1.3)](https://arxiv.org/pdf/2507.08296#page=2).
The bounds below only count the characters, once each.

For $1\le D\le2P$, a polynomial
$F_\chi(t)=D^{-1}\sum_{n\asymp D} a_n\chi(n)(n/D)^{it}$
with $a_n\ll P^{o(1)}$ satisfies, for $Z\ge1$,
$$
     \sum_{\chi\bmod q}\sup_{|t|\le Z}|F_\chi(t)|^2
         \ll P^{o(1)}(1+qZ/D).                                  \tag{2}
$$
In fact the unit-interval Sobolev inequality bounds each supremum
by a constant times the integral of $|F_\chi|^2+|F_\chi'|^2$ on
$[-Z-1,Z+1]$. The derivative only changes coefficients by a bounded
factor. Majorize the interval by a smooth nonnegative weight on
scale $Z$. Orthogonality imposes $n'\equiv n\bmod q$ on units
and the integral costs $O(Z(1+Z|n'-n|/D)^{-2})$. Summing this
over $n'$ costs $O(Z+D/q)$ per $n$, giving (2).

Apply (2) to $A_\chi^2$ of length $U^2$ and $A_\chi B_\chi$ of
length $P$, using the divisor bound for their coefficients. Since
$q\asymp P^{0.5}$, $U^2\ge P^{0.7518}$, each right side is
$P^{o(1)}$ at its respective height. The first and third tests
in (1) therefore each exclude at most $P^{0.125+o(1)}$ characters.

For the second test choose one witnessing $t_\chi$ for each character.
Partition the height interval into pieces of length $P^{0.24998}$.
In one piece with $M$ witnesses form the Gram matrix of the vectors
$$
   W(v/V)\chi(v)(v/V)^{it_\chi},
$$
with a fixed smooth real $W$ supported in $(1/4,4)$, equal to one on
$[1/2,2]$. The diagonal costs $O(V)$ per entry. Off the diagonal
the product character is nonprincipal, of conductor $f\mid q$.
For $t=t_\chi-t_{\chi'}$ we claim that an off-diagonal entry is
$$
     \ll P^{o(1)}\sqrt{f(1+|t|)}.                               \tag{3}
$$
Remove extra unit conditions by inclusion-exclusion, writing $v=dn$
with $(d,f)=1$. For each such $d$ the length is $N=V/d$.
Poisson summation against the primitive inducer gives zero at
frequency zero and bounds the rest by
$$
 \frac{N}{\sqrt f}\sum_{h\ne0}
  \left|\int W(y)^2 e^{it\log y-2\pi i hNy/f}\,dy\right|.
$$
Writing $Z_0=1+|t|$, the integral is $O(Z_0^{-1/2})$ by the second
derivative test on the fixed support, using the trivial bound for
$|t|\le1$. At $|h|N/f>10 Z_0$ it is $O((|h|N/f)^{-2})$ by two
integrations by parts. The number of nonzero small frequencies
is $O(f Z_0/N)$ even when this is below one. Summing the tails
gives $O(\sqrt f)$ after the prefactor, proving (3).

The coefficient vector in $B_\chi$ before normalization has squared
norm $\ll VP^{o(1)}$. Bound the Gram operator norm by the maximum
absolute row sum and use (3). This gives
$$
  M P^{-0.125}
    \ll P^{o(1)}\left(1+M P^{0.37499}/V\right).
$$
Since $V\gg P^{0.5}$, the term involving $M$ on the right is absorbed
and $M\ll P^{0.125+o(1)}$. There are $O(P^{0.00015})$ height pieces.
Thus all three tests together exclude at most $P^{0.12515+o(1)}$
characters, including the union across $O(\log P)$ blocks for each
of the fixed rectangles. This is below the
[sparse-set allowance](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum)
$P^{0.1252}$, proving the proposition.

## 3. An obstruction to taking absolute values simultaneously

For general coefficients one needs more than bounds on the separate
magnitudes of the factors. Fix one block with $U\asymp\sqrt P$ in
the allowed range. There exist coefficients of modulus at most one,
common to all rows, for which **none** of the tests in (1) triggers
in this block, but for some fixed small $\lambda>0$
$$
 \frac{P}{2\pi\mathcal M}\sum_r\frac1{\varphi(q)}
 \sum_{\chi\in\mathcal H_r}
 \int_{-\lambda T}^{\lambda T}
       |\widehat G_\chi(t)A_\chi(t)B_\chi(t)|\,dt
      \ \gg\ P^{0.12525-o(1)}.                                  \tag{4}
$$
Here $\mathcal H_r$ consists of all $\chi\bmod q$ with
$\operatorname{cond}(\chi^2)>P^{0.3745}$. One may delete any further
$P^{0.4}$ characters per row. Expression (4) is the absolute-value
majorant for the bilinear sum **divided by $P$**. The signed test
could still hold. In particular, the example uses general coefficients
and does not evaluate the prescribed rectangle indicators.

First, uniformly in $|t|\le\lambda T$,
$$
 \sum_{\chi\bmod q}|\widehat G_\chi(t)|^2
      \asymp \frac{q c_r H}{T^2},\qquad
 \sum_{\chi\bmod q}|\widehat G_\chi(t)|^4
      \ll P^{o(1)}\frac{q(c_rH)^2}{T^4}.
$$
To see this, change variables from $y$ to $s=(Pe^y-Z_r)/Y_r$.
After removing the common phase $\exp(-it\log(Z_r/P))$, the
coefficient of $\overline{\chi(-4j^2)}$ is
$$
 \int V_{r,j}(s)\exp\big(-it\log(1+sY_r/Z_r)\big)
                              \frac{Y_r}{Z_r+sY_r}\,ds .
$$
Its modulus is $O(C_r(j) W_1(j/H)/T)$ and its real part is at
least a positive constant times $C_r(j)W_1(j/H)/T$, since
$Y_r/Z_r\asymp1/T$, the support of $s$ is bounded, and $W_2$
has integral one. The sum of $C_r(j) W_1(j/H)^2$ over units is
$\asymp c_r H$ by the [progression count](strip-balanced-i.md#1-the-main-mass-and-common-divisors).
The unit squares of positive $j<5H$ are distinct modulo $q$
since $25H^2<q$. The second moment follows by orthogonality.
The fourth moment follows by the same product count as in
[the input fourth moment](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum).
Hölder now gives
$$
      \sum_{\chi\bmod q}|\widehat G_\chi(t)|
                 \gg P^{-o(1)}q\sqrt{c_rH}/T .                   \tag{5}
$$

Take independent uniform signs on $u\equiv1\bmod4$ in
$[U,1.01U]$ and $v\equiv3\bmod4$ in $[1.05V,1.95V]$, zero elsewhere.
There are $\gg U,\gg V$ units of $q$ respectively on these supports
by roughness. For every character and $t$ we have
$\mathbb E|A_\chi(t)|\gg U^{-1/2}$ by its second and fourth moments
in the signs. Indeed these moments are $\asymp1/U$ and $O(1/U^2)$
by pairing equal indices. Similarly $\mathbb E|B_\chi(t)|\gg V^{-1/2}$.
Independence gives $\mathbb E|A_\chi(t)B_\chi(t)|\gg P^{-1/2}$.

We can impose the simultaneous bounds
$$
 |A_\chi(t)|\ll U^{-1/2}\log P,\qquad
 |B_\chi(t)|\ll V^{-1/2}\log P,\qquad |t|\le P^{0.5}
$$
in every row at negligible cost. Indeed apply the elementary
subgaussian bound for independent signs to real and imaginary
parts on a mesh of spacing $P^{-2}$ and take a union bound over
the polynomially many tests. Both derivatives are bounded
absolutely. The failure probability is smaller than any fixed
inverse power, so the lower bound for the expectation of the
product persists with the good-event indicator inserted. These
bounds preclude all the triggers in (1).

Taking expectations on this event and using (5) proves the
lower bound for some choice of signs, initially summing over
all characters. In fact its order up to subpower factors is
$$
 \frac{P}{c_r H^2}\,\frac{\sqrt{c_rH}}{\sqrt P}
     \asymp P^{0.12525},
$$
since the row masses are comparable. The low-conductor terms
number at most $P^{0.3745+o(1)}$ per row by the local decomposition
of characters according to the conductor of the square. For any
set of $O(P^{0.4})$ characters in a row, Cauchy and the second
moment of $\widehat G_\chi$ bound their contribution to the left
side of (5) by $O(P^{0.2}\sqrt{q c_rH}/T)$. By the simultaneous
bounds on the two factors this saves $P^{0.05-o(1)}$ relative
to the displayed scale after summing and normalizing. This proves
(4), including the optional deletions.
