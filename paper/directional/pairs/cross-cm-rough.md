# A direct lower bound from the integer inputs

Keep $X=2P$, $z=X^{.075}$, $Y'=X^{.924}$ and the odd prime
columns $d_v$ of [the rough cofactor estimate](cross-rough-sieve.md).
Write $Q$ for the product of the odd primes below $z$.
We obtain the stronger bound
$$
                \sum_{\substack{v\le Y'\\(v,Q)=1}} d_v
                     \ \ge\ 14.93-o(1).                          \tag{1}
$$
It includes $v=1$ and supplies no separate lower bound on $d_1$.
This proof sieves the original integers and charges the short
range of prime divisors for which the cofactor cutoff can fail.

## 1. Two applications of the linear sieve

Put $w_n=\mathcal M^{-1}\sum_r A_{r,n}\mathbf1_{(n,q(r))=1}$
with the [unnormalized row weights](strip-balanced-i.md).
For every positive integer $m\le X^{.376}$ write
$$
 \sum_{m\mid n}w_n=\frac{\mathbf1_{2\nmid m}}m+e_m,\qquad
                 \sum_{m\le X^{.376}} |e_m|\ll P^{-c}
$$
for some $c>0$. This is [maximal Type I](strip-typei-nonzero.md)
on the full intervals. For odd $m$ smooth summation in the
comparison class gives $M_r/m+O(M_r/Y_r)$ in each row. Removing
[nonunits](strip-balanced-i.md#1-the-main-mass-and-common-divisors)
costs a power saving even after counting their divisors.

Use [Merikoski, Lemma 14 and the differential equations above it](https://arxiv.org/pdf/1811.03008#page=14)
with $g(\ell)=1/\ell$ at odd primes and $g(2)=0$. Mertens'
product estimate gives the dimension-one hypothesis uniformly
and product $(2e^{-\gamma}+o(1))/\log z$. An endpoint prime
at $z$ does not affect this asymptotic. Write $f,F$ for the
lower and upper linear sieve functions.

* At level $X^{.376}$ the lower bound with $s=376/75$ gives
  $$
   (\log P)\sum_{(n,Q)=1}w_n
          \ge \frac{2e^{-\gamma}}{.075} f(s)-o(1).
  $$
* Set $z_1=X^{.076}$. For each prime $z\le p<z_1$ use the
  upper bound on $j\mapsto w_{pj}$ at level $X^{.300}$, so
  the sieve parameter is $4$. The model mass is $1/p$,
  with remainders $e_{pd}$ since $pd\le X^{.376}$.
  The Type I estimate allows $p\mid d$. After weighting by
  $\log p$ and summing, these errors still save a power since
  each product has $O(1)$ prime divisors above $z$.
  As $p\nmid Q$ and $\sum_{z\le p<z_1}(\log p)/p=.001\log X+O(1)$,
  $$
   \sum_{z\le p<z_1}(\log p)
             \sum_{\substack{p\mid n\\(n,Q)=1}}w_n
         \le \frac{2e^{-\gamma}}{.075}\,.001F(4)+o(1).
  $$

Every $n$ surviving the first sieve is odd with all prime factors
at least $z$. If $p\mid n$ and $p\ge z_1$ then $n/p\le Y'$,
so this divisor contributes $\log p$ to the column sum per unit
of $w_n$. To pass from $\log n\ge\log P$ to the sum over
distinct prime divisors, the cost of repeated factors is $o(1)$.
Indeed for $z\le p\le P^{.32}$ use the
[individual estimate](high-count.md#1-a-square-root-error-at-each-modulus)
at $p^2$ with the unit condition, at total normalized cost
$\ll P^{o(1)}(z^{-1}+P^{.32+.1249375-.499625})$ including
the factor $\log X$ per input. For $P^{.32}<p\le P^{.4}$ and
for $p>P^{.4}$ use the [row and global counts](cross-cm-prime.md#2-dropping-higher-powers-before-taking-the-square)
respectively. Thus subtracting the second sieve bound from the
first proves a lower bound with constant
$2e^{-\gamma}(f(s)-.001F(4))/.075$.

## 2. Verifying the constant

Integrating $(uF(u))'=f(u-1)$ for $3\le u\le5$, then
$(uf(u))'=F(u-1)$ up to $s$, gives
$$
 \frac{2e^{-\gamma}}{.075}\left(f(s)-.001F(4)\right)
 =\frac{500}{47}\left(\log(s-1)+J\right)-\frac{1+K}{75},
$$
$$
 J=\int_0^{s-4}\frac{\log(1+x)}{2+x}
                    \log\frac{s-1}{3+x}\,dx,\qquad
 K=\int_0^1\frac{\log(1+x)}{2+x}\,dx .
$$
Here $f(u)=2e^\gamma\log(u-1)/u$ on $[2,4]$ and $J$ comes
from reversing the order in the double integral. [The rational checker](check_cross_rough.py)
uses a lower sum for $J$ and an upper sum for $K$, bounding each
factor separately. For $x\ge1$ put $t=(x-1)/(x+1)$ in the
series for $\log x$. Bounding the remaining denominators by
$43$ from below gives the indicated geometric upper tail.
Running `python -B -O check_cross_rough.py` prints **14930538 millionths**.
