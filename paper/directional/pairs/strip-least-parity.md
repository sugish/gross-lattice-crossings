# A parity obstruction inside the comparison windows

Keep $P$, $x=2P$, $L=\log P$, the selected rows, the mass
$\mathcal M$ and the comparison weights $b_n$ of
[the quadratic model](strip-balanced-model.md). In particular
$B_P=\sum_{p\ {\rm prime}}b_p\sim2P/L$. We construct a different
nonnegative sequence in those **same** windows and in the same
class modulo four. This isolates the limitation of using a Type I
estimate alone at the precision needed for the signed test.

**Proposition.** There are nonnegative weights $a_n^*$, supported
where $b_n>0$, with the following properties.

* They vanish on all integers having an odd number of prime factors
  counted with multiplicity. In particular there are no primes and
  no products of three primes, including products with repetitions.
* We have $0\le a_n^*\le 2b_n$. Alternatively we can require
  $a_n^*\in\{0,P/\mathcal M\}$ and support size
  $(1+o(1))\mathcal M$. In either version $a_n^*-b_n\ge-b_n$.
* For any fixed $A,B>0$, with $\alpha=0.376$,
  $$
   \sum_{m\le x^\alpha}\tau(m)^B
   \max_{J\ {\rm interval}}\left|
      \sum_{n\in J,\,m\mid n}(a_n^*-b_n)\right|
       \ll_{A,B}P L^{-A}.                                       \tag{1}
  $$

The comparison sequence itself is unchanged, so its prime and
three-factor estimates still hold. This is an obstruction at
**arbitrary logarithmic savings**. It does not establish a fixed
power saving in (1), and it does not impose the quadratic
parametrization of the original $a_n$.

An alternative [prime-to-semiprime construction](strip-least-switch.md)
gives power savings, keeps the triple weights before thinning and
concentrates the change on a prescribed band of smaller prime factors.
The example here instead excludes all odd factor counts.

## 1. A maximal estimate on each row

Set $\lambda(n)=(-1)^{\Omega(n)}$ and take
$a_n^*=b_n(1+\lambda(n))$. For an odd modulus $m\le x^\alpha$
and one row, write $X=Z_r/m$ and $H_0=5Y_r/m$.
Thus $X\asymp P/m$, $H_0\asymp P^{0.749875}/m$, and the row support
after division by $m$ lies in $(X,X+H_0]$. We claim that for any
fixed $C>0$,

$$
 \max_{\mathcal P\subset(X,X+H_0]}
       \left|\sum_{j\in\mathcal P}\lambda(j)\right|
       \ll_C H_0 L^{-C},                                         \tag{2}
$$

the maximum taken over finite arithmetic progressions of integers.

We use [Matomäki, Shao, Tao and Teräväinen, *Higher uniformity of
arithmetic functions in short intervals I. All intervals*,
Theorem 3.1(i)](https://arxiv.org/pdf/2204.03754#page=35), with
[the maximal-sum convention (1.4)](https://arxiv.org/pdf/2204.03754#page=3).
For fixed $\eta>0$ and $C>0$ this bounds the analogous maximal
Möbius sum over progressions in $(X',X'+H']$ by
$O_{C,\eta}(H'(\log X')^{-C})$ when
$X'\ge3$ and $(X')^{7/12+\eta}\le H'\le (X')^{1-\eta}$.

By the prime-power identity
$\lambda(j)=\sum_{d^2\mid j}\mu(j/d^2)$, take $X'=X/d^2$,
$H'=H_0/d^2$ for $d\le L^{C+2}$. The remaining index $j/d^2$
still runs over an arithmetic progression or the empty set.
With $\eta=1/100$ the lower-length condition has a fixed margin,
since
$$
 0.749875-\alpha-(1-\alpha)(7/12+1/100)=0.003635>0.
$$
The upper one follows from $H'/X'\asymp P^{-0.250125}$
and $X'\ll P$. Also $\log X'\asymp L$. Summing the estimate
over these $d$ costs only $\sum d^{-2}$. Larger $d$ contribute
$O(H_0 L^{-C-2}+\sqrt X)$ by counting multiples of $d^2$.
The same margin absorbs the square-root term, proving (2).

For $n=mj$, complete multiplicativity gives
$\lambda(n)=\lambda(m)\lambda(j)$. The class $n\equiv3\bmod4$
and any further interval restriction select a progression in $j$.
Partial summation with the fixed profile $W$ thus gives a row
contribution to the inner expression in (1) bounded by
$$
 \ll_C \frac P{\mathcal M}\frac{M_r}{Y_r}
                  \frac{Y_r}{m} L^{-C}.
$$
Even moduli contribute zero. Sum over the rows and then $m$,
using $\sum_{m\le x}\tau(m)^B/m\ll_B L^{O_B(1)}$ and choosing
$C$ sufficiently large. This proves (1) in the first version.

## 2. Matching the sparsity and the pointwise scale

Write $K=P/\mathcal M=P^{0.375375+o(1)}$, by
$M_r\asymp R^{3.997}$ and the row-count bounds in the model.
As $b_n\le P^{0.13}$ for large $P$, the first construction
$\bar a_n=b_n(1+\lambda(n))$ has $\bar a_n/K\in[0,1]$.
Independently choose $a_n^*=K$ with probability $\bar a_n/K$
and zero otherwise. This preserves all the required zeros.

For any fixed interval $J$ and $m\le x^\alpha$, the expected
number of retained multiples of $m$ in $J$ is
$\mu_{m,J}\ll P/(Km)$ since $\bar a_n\le2b_n$ and summing the
profile on a progression gives $\sum_{m\mid n} b_n\ll P/m$
in this range. With positive probability, simultaneously for
all such $m,J$,
$$
 \left|\sum_{n\in J,\,m\mid n}(a_n^*-\bar a_n)\right|
 \ll \sqrt{KP L/m}+KL.
$$
Indeed, for a sum $Z$ of independent indicators of mean total
$\mu$, its centered exponential moment at $\pm t$ is at most
$\exp(\mu t^2)$ for $0<t\le1$ by $1+y\le e^y$ and
$e^{\pm t}-1\mp t\le t^2$. Take $t=\min(1,\sqrt{L/\mu})$
for $\mu>0$ and threshold $10(\sqrt{\mu L}+L)$. The two tails
together have probability at most $2e^{-9L}$. There are only
$O(P^2 x^\alpha)$ distinct tests on the integer support.

Fix one such outcome. After summing with the divisor weights,
the total rounding error is
$$
 \ll P^{o(1)}\left(\sqrt{KP x^\alpha}+K x^\alpha\right)
 =P^{0.8756875+o(1)}.
$$
This proves (1) for the second version as well. At $m=1$ we
get $\sum_n a_n^*\sim\sum_n b_n\sim P$ by the profile
normalization, hence the support size is asymptotic to
$\mathcal M$. Each nonzero weight has the same scale as the
pointwise upper bound $O(P/\mathcal M)$ from injectivity in
the original rows.

**Range.** The same obstruction to a Type I argument holds at
any fixed level $x^\alpha$ with $0.376\le\alpha<0.3997$.
Indeed $(1-\alpha)(5/12)>0.250125$ permits a sufficiently small
fixed $\eta>0$ in Section 1. In Section 2 the rounding exponent
$(1+0.375375+\alpha)/2$ remains strictly below one.

## 3. What the signed test sees

Use [the exact identity (3)](strip-least.md#2-an-exact-identity-on-integers)
with $\theta'=0.3759$ in place of $\theta$, and $w_n=a_n^*-b_n$.
The proof is unchanged since $(1-2\theta')>\theta'/2$
and $n^{3759/10000}$ cannot be prime for integer $n>1$.
Let $I'$ and $T'$ denote the corresponding ordered triple
integral and region. The Möbius average $M$ is $o(B_P)$ by (1),
as $d\le n^{\theta'}$ is an interval restriction for each $d$.
On primes and on the entire triple region $a_n^*=0$, so
$$
 S=-B_P-M+\sum_{\mathbf v(n)\in T'}(\omega(n)-1)b_n
   \le -(1-2I'-o(1))B_P .
$$
Here $\omega$ counts distinct prime factors. The comparison
estimate applies because $T'$ is a convex subset of the model's
triple region. By inclusion and
[the rational bound](strip-least.md#3-a-rational-bound-for-the-triple-loss),
$2I'<0.07472$. Thus even the one-sided target
$S\ge-0.925 B_P$ fails in these examples. The signed test
requires information that distinguishes the actual rows from
this class of parity examples.
