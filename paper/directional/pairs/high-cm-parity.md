# A parity comparison at higher divisor levels

The [Liouville example](strip-least-parity.md) also passes the
[balanced divisor test (8)](high-cm-zero.md#5-a-maximal-type-i₂-consequence)
at every logarithmic precision, even with a much larger outer
range. Here we prove a stronger Type I statement for the same
example. This distinguishes a limitation of these tests from
a property of the quadratic rows. No quadratic parametrization
or fixed power saving is claimed for the example.

## 1. Two estimates for the same example

Use the comparison weights $b_n$, $L=\log P$, $x=2P$ and write
$$
 \lambda(n)=(-1)^{\Omega(n)},\qquad
 a_n^*=b_n(1+\lambda(n)),\qquad w_n^*=a_n^*-b_n.
$$
Then for any fixed $A,B>0$ and $\alpha<0.6248125$,
$$
 \sum_{m\le x^\alpha}\tau(m)^B
  \max_{\mathcal L}
   \left|\sum_{n\in\mathcal L,\,m\mid n}w_n^*\right|
                \ll_{A,B,\alpha} P L^{-A}.                        \tag{1}
$$
The maximum is over intervals. Also for every $\gamma<0.249625$,
$$
 \sum_{a\le x^\gamma}\tau(a)^B
   \max_{I,J,\mathcal L}
   \left|\sum_{\substack{u\in I,\,v\in J\\auv\in\mathcal L}}
                  w_{auv}^*\right|
                \ll_{A,B,\gamma} P L^{-A}.                         \tag{2}
$$
Both estimates allow the maxima to be taken separately in
each comparison row before summing over the rows.

There is also a sparse example supported on $(1+o(1))\mathcal M$
integers with every nonzero weight equal to $P/\mathcal M$.
It satisfies (1) for each $\alpha<0.624625$ and (2) on the
entire stated range, with the maxima as displayed.
All these examples have no primes or products of three primes,
so the same [signed test fails](strip-least-parity.md#3-what-the-signed-test-sees).

## 2. Short intervals of the Liouville function

For fixed $\epsilon>0$, $V^{1/3+\epsilon}\le H_0\le V^{1-\epsilon}$
and $V$ large, one has for every fixed $C>0$
$$
 \max_{\mathcal P\subset(y,y+H_0]}
   \left|\sum_{j\in\mathcal P}\lambda(j)\right|
       \ll_C H_0(\log V)^{-C}
$$
for all $y\in[V,2V]$ outside a set of measure
$O_{C,\epsilon}(V(\log V)^{-C})$, with the maximum over all finite
arithmetic progressions. To see this, use
[Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 1.1(i)
and (1.4)](https://arxiv.org/pdf/2411.05770#page=3)
for the fixed constant nilsequence $1$, with $\theta=1/3$
and margin $\epsilon/2$. Expand
$\lambda(j)=\sum_{d^2\mid j}\mu(j/d^2)$. For
$d\le D=(\log V)^{2C+3}$ the shifted initial point $y/d^2$
is at scale $V/d^2$, and the interval has length $H_0/d^2$.
The stated margin holds for large $V$. Dividing the relevant
multiples by $d^2$ gives an arithmetic progression or the empty set.
Take logarithmic exponent $4C+6$, rescale the exceptional sets
and take their union. This costs $\ll V(\log V)^{-C}$ in measure,
while summing the good bounds costs only the factor $\sum d^{-2}$.
The integral of the absolute upper bound for the omitted terms is
at most
$$
 H_0\sum_{d>D}\#\{j\le3V:d^2\mid j\}\ll H_0 V/D .
$$
Markov's inequality proves the assertion for the tail.
The conclusion applies on any fixed compact multiple of $[V,2V]$
by a fixed number of dyadic intervals, assuming the length
conditions with a fixed margin.

## 3. Transferring the exceptional measure to integer divisors

The [all-interval estimate](strip-least-parity.md#1-a-maximal-estimate-on-each-row)
already gives (1) through $x^{.376}$ separately on each row.
In the remaining range fix a row and $m\sim M$, and put
$$
 V=P/M,\quad Z=3q^2,\quad Y=4qH,\quad T=P^{.250125},
 \quad h=5Y/M\asymp V/T .
$$
For each $m$, the relevant integers $j$ with $n=mj$ are inside
$(Z/m,Z/m+h]$. At $m$ odd the additional congruence
$mj\equiv3\bmod4$ and an arbitrary interval cut give a progression.
Even $m$ give nothing. Since
$$
 \frac23(1-\alpha)>.250125 ,
$$
Section 2 applies on the relevant scale $V$ with length $2h$
and with a positive margin depending only on $\alpha$.

Suppose the maximal progression bound with right-hand side
$O_C(hL^{-C})$ fails for this $m$, choosing the implicit constant
large enough. Then **all** initial points in $[Z/m-h,Z/m]$
are exceptional for the length $2h$, because every corresponding
larger interval contains $(Z/m,Z/m+h]$. Consecutive points
$Z/m$ have spacing $\asymp V/M$. The multiplicity of these
length-$h$ intervals is therefore $O(1+hM/V)\ll hM/V$, since
$M\gg P^{.376}$. Comparing measures proves that there are
$O_C(ML^{-C})$ bad $m$. The constants here may also depend on
$\alpha$. By Cauchy and
$\sum_{m\sim M}\tau(m)^{2B}\ll_B M L^{O_B(1)}$
their total divisor weight is $\ll_B M L^{-C/2+O_B(1)}$.

On a good $m$ use complete multiplicativity and partial summation
with the smooth profile $W$. Before the row normalization the
maximal contribution is $O_C(h L^{-C})$, and on a bad $m$
the trivial $O(h)$ suffices. Thus after multiplying by
$4P M_r/(\mathcal M Y)$ and summing over $m$ in this block
the bound is
$$
 \ll \frac{P M_r}{\mathcal M} L^{-C/2+O_B(1)} .
$$
Sum the logarithmically many blocks, then the rows, and take
$C$ sufficiently large. This proves (1).

To deduce (2) split into $u\le v$ and $u>v$. In the former put
$m=au$, leaving $v$ in an interval. In the latter put $m=av$,
leaving $u$ in an interval. In each case $m\le x^{(1+\gamma)/2}$
and the total multiplicity with weights for a given $m$ is
$\le 2\tau(m)^{B+1}$. Apply (1), since
$(1+\gamma)/2<.6248125$.

## 4. Keeping the sparse weights

Use the [same independent thinning](strip-least-parity.md#2-matching-the-sparsity-and-the-pointwise-scale)
with $K=P/\mathcal M=P^{.375375+o(1)}$ and retention probability
$a_n^*/K$. In (1) the simultaneous rounding cost is
$\le P^{o(1)}(\sqrt{KP x^\alpha}+K x^\alpha)$, a power saving
for $\alpha<.624625$. Here the same progression calculation
works because $x^\alpha=o(Y)$, and the number of interval
tests remains polynomial.

To retain all of (2), thin its tests directly. For each fixed
$a,I,J,\mathcal L$ group by integer $n$. The multiplicity
$c_n$ satisfies $0\le c_n\le\tau(n)$ and vanishes unless
$a\mid n$. Thus $c_n\le P^{o(1)}$ and the expected count of
retained multiples is $\ll P/(aK)$. Apply the same exponential
moment argument to $c_n$ divided by the maximum divisor count
up to $x$. The resulting error is at most
$$
 P^{o(1)}\left(\sqrt{KP/a}+K\right)
$$
simultaneously for all choices. Indeed there are only polynomially
many tests, so one may take a sufficiently large absolute multiple
of $\log P$ in the tail exponent. Summing gives
$P^{o(1)}(\sqrt{KP x^\gamma}+K x^\gamma)$, again a power saving.
The zero restrictions and asymptotic cardinality are as in the
linked construction.
