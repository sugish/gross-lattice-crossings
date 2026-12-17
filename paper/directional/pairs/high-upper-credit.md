# A gap between the two bands charged for omitted terms

With the notation, mesh, tolerance and hypotheses of
[the signed lower bound](high-lower.md), for all sufficiently large $P$,
$$
                         F_{\rm high}\ge -12.817 B_P.
$$
The improvement uses a constraint on **all** omitted terms at an
integer. If four distinct factors produce three omissions, then even
the largest factor has to pass the cutoff on $u/p$. Five factors
permit a different allocation. This leaves a gap in the prime bands
that require a weight. The target $-0.925 B_P$ remains open.

## 1. The weights

Write $\theta=0.3759$, $a=\theta/2$, $t_y=\log y/\log P$,
$0<h<10^{-6}$ and take $P$ large enough that $t_n<1+10^{-6}$
throughout the support. Put
$$
 z=0.194643,\quad b=0.200003,\quad d=0.208031,\quad c=0.250003.
$$
Use the nonnegative function
$$
 f(s)=
 \begin{cases}
 5/9 & a<s\le z,\\
 2/3 & z<s\le b,\\
 1/3 & d<s\le c,\\
 0   & \text{otherwise}.
 \end{cases}
$$
Let $T$ be the triple region and $D(n)$ the omitted count of
[Section 1](high-lower.md#1-a-reverse-comparison-with-the-signed-sum).
Except for a set of $a_n$-mass $o(B_P)$ treated below,
$$
 (\omega(n)-1)\mathbf1_{n\in T}+D(n)
 \le \mathbf1_{P^-(n)>P^a}
      \left(2+\sum_{\ell\mid n,\ \ell\ {\rm prime}} f(t_\ell)\right).
                                                                    \tag{1}
$$

As in [the original majorant](high-lower.md#2-a-single-majorant-for-the-triple-and-the-omitted-terms),
the two costs are disjoint, and the base two suffice unless
$D(n)\ge3$. Then $k=\Omega(n)$ is four or five. Write
$s_1\le\cdots\le s_k$ for the prime logarithms $t_\ell$ with
multiplicity. We have $s_1>a$. There is at most one omission for
each distinct prime $j$ other than $p=P^-(n)$, coming from $u=pj$.
In particular at $D(n)=k-1$ the primes are distinct. The omission
using the second smallest prime then gives $s_3\le s_1+2h$.

* If $k=4$ and $D(n)=3$, the omission using the largest prime
  requires $s_4\le\theta t_n$. Thus
  $3s_1+4h\ge(1-\theta)t_n$, giving $s_1>d$.
  Also $s_3\le t_n/4+2h<c$. The first three primes supply one.
* Suppose $k=5$ and the primes are distinct. If $D(n)\ge3$,
  at least one remaining prime after removing $p,j$ is within
  $2h$ of $s_1$, so $s_2\le s_1+2h\le t_n/5+2h<b$.
  The first two primes supply at least $10/9$, enough at $D(n)=3$.
  At $D(n)=4$ we also have $s_3<b$. If $s_1>z$ the first three
  supply two. Otherwise they supply at least $5/3$, and
  $$3z+4h+2d<1,\qquad s_5\le t_n-4a<c.$$
  The first inequality forces $s_5>d$ because
  $t_n\le3s_1+4h+2s_5$. Its additional $1/3$ suffices.

For five factors all above $P^a$, a repeated prime $\ell$ is
in $(P^a,P^{0.24821}]$ since $t_\ell\le t_n-4a$.
In one [quadratic row](strip-balanced-model.md#1-rows-and-weights)
and for $\ell\nmid q$, each $j$ fixes one residue of the second
variable modulo $\ell^2$. Its interval has length $H=P^{0.249875}<
\ell^2$. The unnormalized mass of all such repetitions is at most
$O(HP^{0.24821})=o(M_r/\log P)$ since $M_r\asymp P^{0.499625}$.
For $\ell\mid q$ we must have $\ell\mid j$ and the cost is
$O(H^2/P^a)$ per prime, with only boundedly many primes this large.
These estimates prove the stated exception after summation and
normalization. The cost per such integer is bounded by four.

## 2. Evaluating the bound

Use [the odd-divisor Selberg estimates](high-lower.md#3-selberg-upper-bounds-using-odd-divisors)
for the three bands in (1). All are inside the original range.
With
$$
 J(s,t)=\frac2\theta\log\frac{t(\theta-s)}{s(\theta-t)},
$$
the ratio of the total cost to $B_P$ is at most
$$
 \frac2a+\frac59J(a,z)+\frac23J(z,b)+\frac13J(d,c)+o(1)
                              <11.8908+o(1).
$$
By [the signed comparison and Jensen bound](high-lower.md#4-returning-to-the-high-conductor-test)
the lower bound in the introduction follows from
$1+11.8908-0.07432+1/20000<12.817$.
Run **python -B -O high-upper-credit.py** to check the strict cutoffs
and the logarithms using rational arithmetic.
