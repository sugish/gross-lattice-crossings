# A singular continuous law for the normalized partner mean

Use the [mean law](law-v22.md) and its notation. For odd primes $p$, let
$$
 f_p=(1+1/p-1/p^3)^{-1},\qquad
 \Pr(B_p=1)=1-f_p,\qquad Y=\prod_{p>2}f_p^{B_p},
$$
where the $B_p$ are independent Bernoulli variables.

**Corollary of Sehrawat's criteria.** There is a Borel set $E\subset[0,1]$ of Hausdorff
dimension zero with $\Pr(Y\in E)=1$. Together with the absence of atoms
and the support calculation in the mean law, this gives a singular
continuous measure with topological support $[0,1]$. The random
variable here describes a normalized row mean. Also, $Y$ is almost surely
a Liouville number. The limiting distribution of the integer partner
count $K_{D,j}$ remains a separate question.

## Relation to prior work

Peled, Peres, Pitman and Tanaka prove singularity for prime sums with
success probability $1/p$ in
[Theorem 1.4 and Remark 5.1](https://arxiv.org/pdf/1505.06428v2#page=15).
Here the success probabilities are $1/p+O(p^{-2})$. The dimension
claim already follows from the more general criterion in V. S. Sehrawat,
[Corollary 3.5, arXiv:2603.11196v19](https://arxiv.org/pdf/2603.11196v19#page=43).
Indeed $Z_p=-B_p\log f_p$ satisfies $\Pr(Z_p\ne0)=1/p+O(p^{-2})$,
$\mathbb E|Z_p|\ll p^{-2}$ and discrete entropy $O((\log p)/p)$.
Set $Z_2=0$. The map $t\mapsto e^{-t}$ is Lipschitz on $[0,\infty)$.

The rational approximation claim is a corollary of
[Sehrawat, Lemma 4.1, pp. 59–60](https://arxiv.org/pdf/2603.11196v19#page=59)
and atomlessness. In that lemma take dimension one, initial factor one,
and independent positive rational factors $R_p=f_p^{B_p}$ for $p>2$.
Then $\Pr(R_p=1)=f_p>0$ and Mertens' prime reciprocal estimate gives
$$
 \sum_{2<p\le y}-\log f_p
 =\sum_{2<p\le y}(1/p+O(p^{-2}))=\log\log y+O(1).
$$
Also $\sum_{p>z}\mathbb E|\log R_p|\ll z^{-1}$.
For the reduced denominator $q_p$ of $R_p$ we have $q_p\le p^{4B_p}$,
hence $\sum_{2<p\le y}\mathbb E\log q_p\ll\sum_{p\le y}(\log p)/p
\ll\log y$ by the factorial bound below. Thus one can take
$c_*=\beta=1$ in that lemma. Irrationality almost surely rules out
equality with a rational approximant.

The arithmetic step in this application is the identification of
the local factors and their selection probabilities under the source
weights. We give a direct proof of the dimension claim for these factors.

## Proof

Write $b_p=-\log f_p$. Both $b_p$ and $1-f_p$ lie in $(0,1/p]$.
Thus $S=\sum B_pb_p$ is almost surely finite, since its expectation
is at most $\sum_{n\ge3}n^{-2}$. We work directly with $Y=e^{-S}$.

Fix an integer $A\ge2$ and put $z_n=2^{(A+1)^n}$. Define
$$
 P_n=\prod_{2<p\le z_n}p^{B_p},\qquad
 G_n=\{B_p=0\text{ for every }z_n<p\le z_n^A\}.
$$
For every integer $N\ge2$,
$$
 \frac N2\sum_{p\le N}\frac{\log p}{p}
 \le\sum_{p\le N}\lfloor N/p\rfloor\log p
 \le\log(N!)\le N\log N.
$$
Consequently $\mathbb E\log P_n\le2\log z_n$, so
$\Pr(P_n\le z_n^4)\ge1/2$. Also
$$
 -\log\Pr(G_n)=\sum_{z_n<p\le z_n^A} b_p
 \le \frac1{\log z_n}\sum_{p\le z_n^A}\frac{\log p}{p}
 \le 2A .
$$
The two events use disjoint sets of primes. Hence the events
$G_n\cap\{P_n\le z_n^4\}$ occur infinitely often with probability
at least $e^{-2A}/2$, since each union over $n\ge m$ has at least
this probability.

In particular the event
$$
 \liminf_{\substack{n\to\infty\\ G_n\ \mathrm{occurs}}}
     \frac{\log P_n}{\log z_n}\le4
$$
has positive probability, with the liminf defined as $+\infty$ if
only finitely many $G_n$ occur. This is a tail event. Removing all
primes up to any fixed cutoff leaves the late $G_n$ unchanged and
changes the ratio by $O(1/\log z_n)$. Kolmogorov's zero-one law
therefore gives probability one. Almost surely, $G_n$ occurs with
$P_n\le z_n^5$ for infinitely many $n$.

The expected tail $\mathbb E\sum_{p>z_n^A} B_pb_p$ is at most
$z_n^{-A}$. By Markov's inequality and the first Borel–Cantelli lemma,
almost surely this tail is at most $z_n^{-A/2}$ eventually. On the
infinitely many indices just obtained, $Y$ therefore lies within
$z_n^{-A/2}$ of the prefix $\prod_{p\mid P_n}f_p$. Unique factorization
bounds the number of possible centers by $z_n^5$.

Let $E_A$ be the limsup of these deterministic finite unions of closed
intervals, intersected with $[0,1]$. Then $E_A$ is Borel of full
probability. For $s>10/A$ the covering sum
$$
 \sum_{n\ge1}z_n^5(2z_n^{-A/2})^s
$$
converges. Taking arbitrarily late tails of the cover gives
$\mathcal H^s(E_A)=0$. Thus $E=\bigcap_{A\ge2}E_A$, over integers $A$,
has full probability and Hausdorff dimension zero.

**Rational approximation.** The direct proof also yields the Liouville
conclusion. Indeed $f_p=p^3/(p^3+p^2-1)$ gives a prefix denominator at most
$P_n^4\le z_n^{20}$. Almost surely $Y$ is irrational by the absence of
atoms. For any fixed integer $m\ge1$, choose $A>40m$. Along the above
subsequence the prefix errors are positive in absolute value and
smaller than $q^{-m}$, with $q$ the reduced prefix denominator.
These denominators tend to infinity, since the prefixes converge to
an irrational limit. This last assertion concerns the normalized $Y$
itself. A general real scaling need not preserve the Liouville property.
