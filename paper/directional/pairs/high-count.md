# An individual modulus bound for the rounded quadratic rows

Use the [row notation](strip-balanced-model.md). In particular
$R=P^{1/8}$, $r\asymp R$ is a prime, $q=(13r^4+2r^2-3)/12$ is odd,
$H=R^{1.999}=P^{0.249875}$, and
$$
 N(j,l)=3q^2+4q(j-l)-4j^2,\qquad
 C_r(j)=\mathbf1_{\|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le R^{-0.001}} .
$$
Write $w(j,l)=C_r(j)W_1(j/H)W_2(l/H)$, where the smooth factors are
the fixed nonnegative densities supported inside $(4,5)$ and $(1,2)$.
For positive integers $m,b$ put
$$
 A_r(m)=\sum_{m\mid N(j,l)} w(j,l),\qquad
 M_r(b)=\sum_{b\mid j} w(j,l),\qquad M_r=M_r(1)\asymp P^{0.499625}.
$$

## 1. A square-root error at each modulus

**Proposition.** Uniformly for every row and $1\le m\le 2P$,
$A_r(m)=0$ for even $m$. For odd $m$ write
$$
 g=(m,q),\qquad f=m/g,\qquad
 b=\prod_{\ell^a\parallel g}\ell^{\lceil a/2\rceil}.
$$
Then
$$
                 A_r(m)=\frac{M_r(b)}f+O(P^{o(1)}\sqrt H).       \tag{1}
$$
In particular the main term is $M_r/m$ for $(m,q)=1$.
The estimate holds separately at each modulus. It gives a restriction
on concentrating mass in selected divisors. It does not improve the
[maximal Type I range](strip-typei-nonzero.md) on summing over all
moduli.

**Proof.** We have $N\equiv3\bmod4$. For $m$ odd the congruence
first forces $g\mid j^2$, or equivalently $b\mid j$. Put
$j=bz$, $q'=q/g$, $c=b^2/g$. Since $(q',f)=1$, the remaining
condition is
$$
            l\equiv 3q\overline4+bz-c\overline{q'}z^2\pmod f.
                                                               \tag{2}
$$
Indeed divide $N$ by $g$ and reduce modulo $f$. The case $f=1$
is exact. We can assume $b\le5H$, since otherwise both sums vanish.
Put $J=H/b\ge1/5$, $E=(c,f)$ and $F=f/E$. We have $E\le c\le b$.

Expand the condition on $l$ into additive characters modulo $f$,
writing $e(t)=\exp(2\pi i t)$. The constant gives the main term of
(1) exactly. For $1\le |a|\le f/2$ the coefficient in absolute
value satisfies, for each fixed integer $B\ge2$,
$$
 \left|\frac1f\sum_l W_2(l/H)e(al/f)\right|
       \ll_B \frac H f (1+|a|H/f)^{-B}.
$$
This follows from finite differences of the smooth weight. The
indicator $C_r(bz)$ is the pullback of an interval of residues
modulo $r$ under $z\mapsto 2bz$. Its finite Fourier expansion costs
$O(\log r)$ in coefficient sum by the geometric sum formula.
Thus partial summation in $z$ reduces the other factor to
$$
 S_a=\sup_{I,\alpha}
  \left|\sum_{z\in I} e\left(\frac{a c\overline{q'} z^2}{f}
                                     +\alpha z\right)\right|,
$$
where $I$ is an integer subinterval of $[4J,5J]$ and $\alpha$ is
real. The sign of the quadratic coefficient is immaterial.

For $1\le A\le f$ we claim
$$
 \sum_{1\le a\le A} S_a^2
     \ll P^{o(1)}(AJ+F+AJ^2/F).                                \tag{3}
$$
One differencing step bounds $S_a^2$ by a constant times
$$
 J+\sum_{1\le h\le J}
      \min\{J,\|a h\,2(c/E)\overline{q'}/F\|^{-1}\}.
$$
At integer arguments the minimum is $J$. Since $J\ge1/5$, the diagonal has at most $J+1\le6J$ terms. This bound is uniform
in the interval and linear phase. Bundle $a,h$ by the integer
$w=ah\le AJ$ at cost $\tau(w)=P^{o(1)}$. Multiplication by
$2(c/E)\overline{q'}$ permutes the classes modulo $F$. A full
period therefore contributes $O(J+F\log(2F))$, also for $F=1$.
There are at most $1+AJ/F$ periods to count. This gives (3),
using $J\ll AJ$.

Set $A_0=\max(1,f/H)$. By (3) and Cauchy, the nonzero modes
together contribute at most
$$
 P^{o(1)}\frac H f\!
 \sum_{\substack{A=2^i A_0\le f\\i\ge0}}
     (1+AH/f)^{-B} A
     \left(\sqrt J+\sqrt{F/A}+J/\sqrt F\right).                \tag{4}
$$
Here the first block covers $1\le |a|<2A_0$ and subsequent
blocks $A\le |a|<2A$, always truncated at $f/2$. Use (3) with upper limit $\min(2A,f)$ in each block. When $A_0>1$,
the first decay factor stands for a constant, as $A_0H/f=1$.
For $f\ge H$ we have $F/A\le H$ and
$J/\sqrt F\le H/\sqrt{bf}\le\sqrt H$. For $f<H$ the bracket is
$O(\sqrt H+H/\sqrt f)$, while the prefactors sum to
$O((H/f)^{1-B})$. Either way (4) is $O(P^{o(1)}\sqrt H)$,
proving (1).

## 2. Consequence for a prescribed set of smaller prime factors

In each row prescribe an arbitrary set $\mathcal T_r$ of primes
greater than $P^{0.3759}$ and at most $\sqrt{2P}$. Distinct rows
can use different sets. For $\ell\in\mathcal T_r$ dividing $q$ we
have $A_r(\ell)=0$ since $\ell\mid j$ would be necessary but
$0<j<5H<\ell$. Otherwise
$$
       A_r(\ell)\ll P^{0.499625-0.3759}+P^{0.1249375+o(1)}
                   \ll P^{0.1249375+o(1)}.
$$
Set $\mathcal M=\sum_r M_r$, $K=P/\mathcal M$ and
$B_P=\sum_{p\ {\rm prime}} b_p\sim 2P/\log P$. Thus the total
normalized input weight carried by integers divisible in their
row by a member of the prescribed set is at most
$$
            K \sum_r\sum_{\ell\in\mathcal T_r}A_r(\ell)
       \ll P^{1-0.3746875+o(1)}
              \frac{\sum_r|\mathcal T_r|}{|\mathcal R|}.       \tag{5}
$$
Consequently, to carry a fixed positive fraction of $B_P$, the
average set size must be at least $P^{0.3746875-o(1)}$. This
holds for the actual quadratic rows before any geometric exclusions.
It still holds after discarding inputs with the same normalization.

In particular the [narrow semiprime switch](strip-least-switch.md#5-how-narrow-can-the-omitted-interval-be)
cannot concentrate that much mass in the quadratic rows. In that
example one prescribes smaller primes in an interval of length
$O(P^{\beta-0.25025}\log P)$ at scale $P^\beta$. Even allowing
$\beta\le1/2$ this length is at most $P^{0.24975+o(1)}$.
The argument also allows a union of prescribed sets subject to
the same bound on their total size. It leaves open the possibility
of a discrepancy spread over many more primes in a fixed band.

## 3. Deleting factors from the actual large-conductor sum

Write $W^{\rm high}_{r,n}$ for a single row's contribution, **including**
$K=P/\mathcal M$, in [the congruence formula](strip-balanced-characters.md#5-a-test-using-only-congruences).
For every integer $P^{0.3754}\le u\le2P$ we have
$$
  \sum_{v\ge1}|W^{\rm high}_{r,uv}|
            \ll K P^{0.1249375+o(1)} .                             \tag{6}
$$
The statement concerns a sum of absolute values **after** the
characters in each entry have been combined.

To see this, the row vanishes unless $(u,q)=1$. At such a unit,
write $W^{\rm high}_{r,n}=a_{r,n}^{\rm unit}-E_{r,n}$, where the
first term is the normalized input with $(j,q)=1$ and $E$ uses
$g=\operatorname{cond}(\chi^2)\le G=P^{0.3745}$. The input is
nonnegative. By (1) its sum over multiples of $u$ is bounded by
$K(M_r/u+P^{o(1)}\sqrt H)$, also when $u$ is even.

In the divisor formula for $E$, each $d\mid g\mid q$ contributes
a kernel of modulus at most $d\,2^{\omega(q)}$, supported on
$uv\equiv-4j^2\bmod d$. For each of the $O(H)$ choices of $j$,
this permits only one class for $v$ in an interval of length
$O(Y_r/u)$, where $Y_r=4qH$. There are at most $\tau(q)^2$
choices of the divisor pair. Hence
$$
 \sum_{v\ge1}|E_{r,uv}|
  \ll K P^{o(1)}\,\frac Hq\left(\frac{Y_r}{u}+G\right)
  \ll K P^{0.124375+o(1)}.
$$
Here $0.749875-0.3754=0.374475<0.3745$. Also
$M_r/u\ll P^{0.124225}$ and $\sqrt H=P^{0.1249375}$, proving (6).

Consequently one may discard **both orientations** of an arbitrary
set of factors $\mathcal T_r\subset[P^{0.3754},2P]$ in each row
of the [fixed signed test](strip-least-boxes.md). If
$$
 \frac1{|\mathcal R|}\sum_r|\mathcal T_r|\le P^{0.3746},
$$
the total cost is $O(P^{1-0.0000875+o(1)})=o(B_P)$, using
$K|\mathcal R|\asymp P^{1-0.499625}$ and the fixed number of
rectangles. In fact the same cost works with arbitrary coefficients
of size $P^{o(1)}$ on the discarded pairs. No separability of
those coefficients is required, and the sets can depend on the row.

This deletion controls concentration in a few factor labels.
It gives no bound of the required strength on the sum over the
remaining labels. In particular the two sides of a product
cannot be chosen independently for every character **inside** (6).
