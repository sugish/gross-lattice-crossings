# A lower bound for the fixed signed high-conductor sum

Take the [quadratic rows](strip-balanced-model.md), $x=2P$,
$L=\log P$, $t_m=\log m/L$, $\theta=0.3759$,
$\nu=1-2\theta$, and $B_P=\sum_{p\ {\rm prime}}b_p\sim2P/L$.
Use exactly the [inner boxes](strip-least-boxes.md) with tolerance
$\xi=1/20000$. Choose $\epsilon$ sufficiently small as there, then
take the fixed mesh $h$ sufficiently small in terms of $\epsilon$
as in Section 1 below. Define $F$ and
[$F_{\rm high}$](strip-balanced-characters.md#5-a-test-using-only-congruences)
with the original signs and the original cutoff
$\operatorname{cond}(\chi^2)>P^{0.3745}$.

**Proposition.** For all sufficiently large $P$,
$$
                    F_{\rm high}\ge -12.87 B_P .
$$
The [sufficient lower bound](strip-least.md#4-two-ways-to-isolate-the-remaining-estimate)
is $-0.925B_P$. There is still a substantial gap. The point here
is a bound on the scale of the comparison prime mass, with an
explicit constant independent of the fixed mesh and the roughness
parameter. We use cancellation between the signed boxes of each
integer. No estimate for arbitrary coefficients is inferred.
Section 4 gives a necessary margin and a sufficient margin for
the open inequality in terms of three nonnegative masses.

## 1. A reverse comparison with the signed sum

Use $S$ of [the least-prime identity](strip-least.md#2-an-exact-identity-on-integers)
at the above $\theta$, including all cutoffs with powers of $n$.
By that identity,
$$
 S=\sum_{p\ {\rm prime}}a_p-B_P-M+
              \sum_{n\in T}(\omega(n)-1)(b_n-a_n),                  \tag{1}
$$
where $n\in T$ means that its three prime factors with multiplicity
all have log ratios to $n$ in $(\nu,\theta)$, and $\omega$ counts
distinct primes. Here $M=o(B_P)$ by the maximal Type I estimate
applied to each interval $d\le n^\theta$ separately.

The inner-box inequality $S\ge F-\xi B_P$ has the wrong direction
to give a lower bound for $F$. For its reverse, define $D(n)$
to count just the following omitted terms of $S$.

* The divisor $u=pj$ is a product of two distinct primes $p<j$,
  and $p=P^-(n)>P^a$ with $a=\theta/2=0.18795$.
* Write $v=n/u$ and $q=P^-(v)$. We require $0\le t_q-t_p\le2h$.

Here **omitted** requires both that the ordered pair occurs in $S$
and that it does not occur in any accepted box. Proximity alone
does not count a pair. Each term here has sign $+1$. Then
$$
             \left|F-S+\sum_n a_nD(n)\right|\le\xi B_P .            \tag{2}
$$
Indeed remove the [small least primes](strip-least-small.md)
at cost at most $\xi B_P/2$ in absolute value. As in
[the box argument](strip-least-boxes.md#3-what-can-be-lost-at-a-boundary)
count semiprimes in both orientations with weight $-1/2$.
There are no prime squares on the support $3\bmod4$.
The only possible losses in passing to the inner boxes are
$O_\epsilon(hP/L)+o(P/L)$ for **either sign** at the boundaries
$|t_m-\theta|\le3h$ with $m=u,v,u/p$, by the rough-multiple
bound there. The remaining boundary $|t_q-t_p|\le2h$ occurs
only for composite $u$. On this face the same bound holds for
all the $b$ terms since $p^3\le n$ and $t_{pq}<0.70$.
On the $a$ side set aside the terms counted by $D(n)$ first,
including any that also meet a different boundary.
A negative term on the remaining near face has squarefree
composite $u$ with at least three prime factors. Hence
$p^2\le u/p\le n^\theta$ and $t_{pq}\le\theta+3h$.
A positive term has squarefree $u$
with an even number of prime factors. If it has at least four,
$p^3\le u/p\le n^\theta$, hence $t_{pq}\le\theta+3h$ for large $P$.
The same last inequality holds if $p\le P^a$. In all these cases
the rough-multiple bound for $a$ applies to $pq$, even when $q=p$.
Taking $0<h<10^{-6}$ small enough makes
the combined other boundary costs at most $\xi B_P/2$ for all
sufficiently large $P$. Both directions of approximation then
use the same boxes.

## 2. A single majorant for the triple and the omitted terms

Put $b=0.20001$, $c=0.25001$ and use the function
$$
 f(s)=\begin{cases}
 4/9 & a<s\le b,\\
 1/3 & b<s\le c,\\
 0 & \text{otherwise}.
 \end{cases}
$$
For every $P<n\le2P$ with $P$ large,
$$
 (\omega(n)-1)\mathbf1_{n\in T}+D(n)
 \ \le\ \mathbf1_{P^-(n)>P^a}
       \left(2+\sum_{\ell\mid n,\ \ell\ {\rm prime}} f(t_\ell)\right).
                                                                    \tag{3}
$$
The triple costs at most two, and $\nu>a$. An integer counted
by $D$ has at most five prime factors with multiplicity, since
$6a>1$. Three factors are impossible. Indeed $v=q\ge n^\theta$
would give $t_q\ge\theta$ and $t_j\ge t_p\ge\theta-2h$,
contradicting $n\le2P$. Thus the two terms on the left are disjoint.

For $k=\Omega(n)=4$ or $5$, let $d=\omega(n)$ and let $e$ count
the distinct primes of $n$ with $t_\ell\le t_p+2h$. There is
at most one summand for each distinct $j\ne p$ since $u=pj$
determines $v$. Consequently $D(n)\le d-1$, even for repeated primes.
If equality holds with $d=k$, deleting $p$ and the second smallest
prime leaves a third prime within $2h$ of $t_p$, so $e\ge3$.

* For $k=4$ the only cost above two comes from $D=3$, forcing
  $d=4$ and $e\ge3$. These $e$ primes have $t_\ell\le t_n/4+2h<c$
  and together supply at least one.
* For $k=5$ every prime satisfies $t_\ell\le t_n-4a<c$.
  At $D=3$ we have $d\ge4$, supplying at least $4/3$.
  At $D=4$ we have $d=5$ and $e\ge3$. The latter primes satisfy
  $t_\ell\le t_n/5+2h<b$, so $d/3+e/9\ge2$.

In particular we do not need an estimate counting two nearby
primes as independent events at product moduli above the Type I level.

## 3. Selberg upper bounds using odd divisors

For $d=1$ and for primes $P^a<d\le P^c$ put $Z_d=P^{(\theta-t_d)/2}$.
Thus $Z_1=P^a$ and all $Z_d\le P^a$. We have
$$
 \sum_{d\mid n,\ P^-(n)>P^a}a_n
 \ \le\ \frac{P}{dG(Z_d)}+E_d,\qquad
 G(Z)=\sum_{m\le Z,\ m\ {\rm odd}}\frac{\mu^2(m)}{\varphi(m)},
 \quad \sum_d |E_d|=o(B_P).                                         \tag{4}
$$
Here the left-hand sum is over $n$ for the given $d$.
To prove it choose weights supported on odd squarefree $j\le Z_d$ by
$$
          \sum_{m\mid j}\frac{\lambda_j}{j}
             =\frac{\mu(m)}{\varphi(m)G(Z_d)}
$$
for odd squarefree $m\le Z_d$, summing over those $j$ divisible by $m$.
Inverting on this divisor-closed set gives $\lambda_1=1$ and
$|\lambda_j|\le j/\varphi(j)$. On multiples of $d$ the majorant
$(\sum_{j\mid n/d}\lambda_j)^2$ equals one for the desired terms.
In its expansion replace the mass at $d[j,k]$ by $P/(d[j,k])$,
where $[j,k]$ denotes the least common multiple. The main term
is $P/(dG(Z_d))$ by $(j,k)=\sum_{m\mid(j,k)}\varphi(m)$.
All moduli are at most $d Z_d^2=P^\theta$. An individual modulus $m$
has at most $\tau(m)^3$ triples $d,j,k$, with each coefficient
bounded by $\tau(m)^2$. Thus the
[maximal Type I estimate](strip-typei-nonzero.md#1-the-required-second-moment)
with fixed divisor weights absorbs the errors on $a-b$.
The comparison progression errors are $O(P^{0.250125})$ per
modulus before divisor weights by [smooth summation](strip-least-small.md#2-intervals-and-accumulated-errors),
so their total also saves a power.

We have $G(Z)\sim\frac12\log Z$. Indeed its summand is the
Dirichlet convolution of $1/n$ with an absolutely summable sequence.
The latter has local generating polynomial $1-X/2$ at two and
$1+(X-X^2)/(\ell(\ell-1))$ at each odd prime $\ell$, giving
total sum $1/2$. Summing the convolution gives the asymptotic
by dominated convergence. This is uniform at the above $Z_d$.
Dividing (4) by $B_P$, using Mertens' theorem in the two fixed
prime bands and (3), yields
$$
 \frac{\sum_n a_n((\omega(n)-1)\mathbf1_{n\in T}+D(n))}{B_P}
 \ \le\ \frac2a+\frac49 J(a,b)+\frac13 J(b,c)+o(1),
 \qquad
 J(u,v)=\frac2\theta\log\frac{v(\theta-u)}{u(\theta-v)}.                \tag{5}
$$
Indeed $J(u,v)=\int_u^v 2\,ds/(s(\theta-s))$.

## 4. Returning to the high-conductor test

The constant on the right of (5) is below $11.934$. By the
[comparison box estimate](strip-balanced-model.md#3-prime-product-regularity),
the comparison triple in (1) contributes $(2I+o(1))B_P$ with
$I=\int_T ds_1\,ds_2/(s_1s_2s_3)$. Equal-prime faces have zero
projected area. Alternatively, such repetitions cost
$O(P^{0.13}\sum_{m>P^\nu}P/m^2)=o(B_P)$ by the comparison maximum.
The ordered projected triangle has area $(3\theta-1)^2/12$ and
$1/(s_1s_2s_3)\ge27$, giving $2I\ge27(3\theta-1)^2/6>0.073$.
By (1), (2), nonnegativity on primes and
[$F_{\rm high}=F+o(B_P)$](strip-balanced-characters.md#5-a-test-using-only-congruences),
the lower bound follows since $1+11.934-0.073+\xi<12.87$.

There is a more precise comparison. Write
$$
 A=\sum_{p\ {\rm prime}} a_p,\qquad
 C=\sum_{n\in T}(\omega(n)-1)a_n + \sum_n a_n D(n).
$$
Then (1) and (2) give
$$
 \left| F_{\rm high}-\big(A-C-(1-2I)B_P\big)\right|
                  \le (\xi+o(1))B_P.                               \tag{6}
$$
Here $\xi$ is a fixed tolerance for the small-prime and boundary
errors together. Only the projection error, $M$ and the comparison
triple asymptotic need be absorbed into the $o(1)$.

Let $z=s_1s_2s_3$ on the triangle with uniform projected area.
By the [simplex moment calculation](strip-least.md#3-a-rational-bound-for-the-triple-loss)
with $h_0=3\theta-1$,
$$
 m=\mathbb E z=\theta^3-h_0\theta^2+h_0^2\theta/4-h_0^3/60.
$$
Jensen for $1/z$ gives the lower bound and the secant estimate
of the same calculation gives the upper bound
$$
 0.07432<\frac{40768225000}{548529469063}
 =\frac{h_0^2}{6m}\le2I\le
 \frac{h_0^2}{6}\left(27+\frac{1-27m}{\nu\theta^2}\right)<0.07437 .
$$
Allowing $1/200000$ for the vanishing errors in (6), we obtain
for all sufficiently large $P$
$$
 A-C\ge0.00074 B_P
 \quad\Longrightarrow\quad F_{\rm high}\ge-0.925 B_P
 \quad\Longrightarrow\quad A-C\ge0.00057 B_P .
$$
Thus this particular choice of inner boxes asks for prime mass
in excess of both the triple penalty and the omitted positive
terms. The first inequality in this display remains open.

[The rational checker](high-lower-check.py) runs with Python 3 as
**python -B -O high-lower-check.py**. It enumerates every ordered
multiplicity pattern and every possible initial set of nearby
distinct prime factors in Section 2, then bounds the logarithms in
(5) by the positive series for twice the inverse hyperbolic tangent.
Expected output is 20 and 48 cases, maximal losses 3 and 4,
cost below 11.934, triple credit above 0.073 and final constant
below 12.87. It also checks the two margins.
[HighLower.lean](../../../lean/GrossCrossings/Directional/HighLower.lean) proves the discrete credit
inequalities from the partner count and the third-prime condition,
checks the rational bounds on the constants, and proves the final
implications from (6) with the stated error budget. The analytic
estimates, the series majorant and the interpretation of the
discrete conditions in terms of the boxes are paper arguments.
