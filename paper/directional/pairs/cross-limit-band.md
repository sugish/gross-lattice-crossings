# Removing the low prime factors from the rough pair test

Use the [positive pair test](cross-rough-sieve.md) with
$X=2P$, $L=\log X$, $z=X^{.075}$, $Y'=X^{.924}$,
$N=\lfloor P^{.029}\rfloor$ and log width $\Delta=.849L/N$.
Write $x_I=\sum_{e\in I}t_e$ with the roughness and unit conditions
of that test. Remove every bin meeting $[X^{.852}/2,Y']$ and write
$\mathcal T$ for the removed bins. In particular this removes
**every entry with $p\le X^{.148}$**, since $pv>P=X/2$.
Unconditionally,
$$
 \sum_{I\in\mathcal T}x_I\le1.158+o(1),\qquad
 N\sum_{I\in\mathcal T}x_I^2\le15.83+o(1).                  \tag{1}
$$
The second estimate counts even pairs which are not good.
A sufficient condition for $d_1\gg1$, still **open**, is
$$
 N\sum_{I\notin\mathcal T}
    \sum_{\substack{e,e'\in I\\\text{good}}}t_et_{e'}\le207.24
                                                               \tag{2}
$$
along an unbounded sequence. Indeed the [bad-pair estimate](cross-rough-sieve.md)
costs $o(1)$, and the remaining fraction of bins is
$.777/.849+o(1)=259/283+o(1)$. Apply Cauchy only there and use
[the lower bound including one](cross-cm-rough.md) to get
$$
 d_1\ge14.93-1.158-\sqrt{207.24\cdot259/283}-o(1)>.0001
$$
for sufficiently large such blocks. Simply subtracting the second
bound of (1) from $14.93^2$ would give a smaller threshold.

## 1. Sieve in each log interval

Fix $.851\le b\le.924$ and use whole bins $I\subset[X^b,Y']$.
For the **unsifted** odd [prime columns](cross-weighted-prime.md)
and $D_b=X^{b-.624}$, we claim
$$
 \sum_{v\in I,\ d\mid v} d_v
     =\frac{\mathbf1_{2\nmid d}}d\,U_I+E_{I,d},\qquad
 U_I=(1+o(1))\Delta,\qquad
 \sum_I\sum_{d\le D_b}|E_{I,d}|\ll P^{-c}                      \tag{3}
$$
for some $c>0$, uniformly in the bins. Take
$$
 U_I=\sum_r \frac{M_r}{\mathcal M}\int W(t)
       \sum_{p:\,(Z_r+Y_rt)/p\in I}\frac{\log p}{p}\,dt .
$$
The inner prime interval has lower endpoint $u$ between constant
multiples of $X^{.076}$ and $X^{.149}$ and length
$u(e^\Delta-1)$. This lies between $u^{.61}$ and $u^{.99}$ for
large $P$, since $1-.029/.076>.61$. Thus
[Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3)
applies ($17/30<.61$), giving $(1+o(1))\Delta$ after weighting.

To prove the remainder bound, for each row and odd $d$ count
$n\in pI$ with $pd\mid n$. Here $p\le X^{1-b}$ and
$pd\le X^{.376}$. For each fixed $r,p$ at most two bins meet
the combined supports of the actual and comparison weights
after division by $p$, since their log diameter is
$O(P^{-.250125})=o(\Delta)$. The
[maximal Type I estimate](strip-typei-nonzero.md) therefore
applies even after summing absolute errors over bins. Each product
$pd$ has at most $\tau(pd)$ decompositions. Removing the
[nonunit inputs](strip-balanced-i.md#1-the-main-mass-and-common-divisors)
on the actual side costs a power saving since each receives only
$P^{o(1)}$ total divisor weights. On the comparison side, smooth
summation with the two sharp endpoints in the single class
$n\equiv3\bmod4$, $pd\mid n$ gives the displayed main term,
with error $O(M_r/Y_r)$ per progression before weighting and
normalization. Its total normalized cost is
$O(P^{.376-.749875+o(1)})$. This proves (3).

Apply [Merikoski, Lemma 14](https://arxiv.org/pdf/1811.03008#page=14)
to $d_v\mathbf1_{v\in I}$ at level $D_b$ with density
$1/\ell$ on odd primes and zero at two. Mertens' product theorem
gives the dimension-one condition and product
$(2e^{-\gamma}+o(1))/\log z$. With $s=(b-.624)/.075$ this gives
$$
 x_I\le\frac{A(s)+o(1)}N+e_I,\qquad
 A(s)=\frac{.849}{.075}\,2e^{-\gamma}F_{\rm lin}(s),\qquad
 e_I=\sum_{d\le D_b}|E_{I,d}|.                                \tag{4}
$$
The errors in (4) may be discarded in (1) also after squaring.
Indeed $\max_I x_I\ll P^{o(1)}/N$ by the
[individual bound](high-count.md): in each row, eligible primes
are in an interval of length $O(u\Delta)$ at scale $u$ as above.
Each contributes at most $O(L(1/u+P^{-.3746875}))$ after row
normalization, since $p\mid q(r)$ is excluded. Thus the excess
in $N\sum x_I^2$ is $O(P^{o(1)}\sum e_I)=o(1)$ by (3).

## 2. Charging the bins

The bins of $\mathcal T$ not wholly inside $[X^{.852},Y']$
cost $o(1)$ in both sums by (4) with $b=.851$, since there
are $O(N/L)$ of them. Divide $[.852,.924]$ into 256 equal
pieces in the variable $\log_X v$. Discarding the $O(1)$ bins
crossing their boundaries costs $o(1)$ by the same argument.
Each piece contains $(.072/.849)N/256+O(1)$ full bins. Use (4)
with the left endpoint of each piece. For $3.04\le s\le4$,
the [linear sieve equations](https://arxiv.org/pdf/1811.03008#page=14)
give
$$
 A(s)=\frac{4\cdot.849}{.075s}(1+K(s-3)),\qquad
 K(x)=\int_0^x\frac{\log(1+t)}{2+t}\,dt .
$$
Using only $s=3.04$ and $K(x)\le x^2/4$ would already give
$A(3.04)<14.901$ and an energy bound $18.84+o(1)$.
For the finer calculation substitute $y=\log(1+t)$.
Since $e^y/(1+e^y)\le1/2+y/4$ for $y\ge0$,
$K(x)\le w^2/4+w^3/12$ whenever $w\ge\log(1+x)$.
Use the series for $2\operatorname{arctanh}(x/(2+x))$ with a
geometric tail. Run `python -B -O check_cross_bins.py` for the two enclosures in millionths and the residual margin.

## 3. Continuing to the quarter power

Alternatively remove all bins meeting $[X^{.75}/2,Y']$. This
includes **all** entries with $p\le X^{.25}$. The argument for
(3) and (4) is uniform down to $b=.749$. The upper end of the
interval of possible $u$ is then $O(X^{.251})$, which still gives
$u^{.61}\le u(e^\Delta-1)\le u^{.99}$. For the individual bound
one still has $u\ll P^{.3746875}$. The new endpoint bins cost $o(1)$
as before. On $.849\le b\le.852$ use the upper bound at $.849$.
On $.75\le b\le.849$ the sieve parameter is between $1.68$ and
$3$, so that $A(s)=4\cdot.849/(b-.624)$. Take a fixed fine
subdivision, pass to the limit in $P$, then refine. The additional
upper bounds for mass and normalized second moment are respectively
$$
 \frac{.012}{.225}+4\log\frac{.225}{.126},\qquad
 16\cdot.849\left(\frac{.003}{.225^2}+\frac1{.126}-\frac1{.225}\right)
$$
up to $o(1)$. Thus their totals over the enlarged set of removed
bins are at most $3.531+o(1)$ and $64.072+o(1)$.
The remaining fraction of bins is $.675/.849+o(1)$.
A bound of **163.4** in (2) on this smaller remaining set would
imply $d_1>.001$, since
$$
            14.93-3.531-\sqrt{163.4\cdot.675/.849}>.001.
$$
This last bound on the remaining pairs is open.
