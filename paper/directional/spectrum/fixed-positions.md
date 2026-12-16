# Sharp separation at two prescribed positions

Use the simultaneous limits $\mathcal C_k$ of the
[four-step note](ap-step-four.md), with $k\ge5$ fixed and indices starting
at zero. Fix $0\le i<j<k$. If $i\equiv j\bmod4$, allow all prime
progressions. For arbitrary $i,j$ require $24\mid v$, so that all
positions have the same residue modulo 24. Denote the maximum of
$|z_i-z_j|$ in the indicated family by $D_{k;i,j}$.

Call a prime $\ell>k$ **separating** if for some integer $1\le a\le\ell-k$

$$
 \left(\frac{a+i}{\ell}\right)\ne\left(\frac{a+j}{\ell}\right).
$$

Let $Q$ be the least separating prime congruent to $23\bmod24$.

**Theorem.** For every such pair,

$$
 6D_{k;i,j}=\max\left(\{25/Q\}\cup
 \{17/P:P\in\{31,79\}\text{ is separating}\}\right).
$$

Both signs of the maximal difference occur, even with every term
$1\bmod24$ and $v/u\to0$. Uniformly in the two positions,
$kD_{k;i,j}\to25/6$.

**First and fifth.** At $(i,j)=(0,4)$ the winner is 31 for $23\le k\le29$
and 79 for $69\le k\le77$. Elsewhere it is $Q$. For instance at lengths
69 and 70 the only possible starts $a$ at 71 are among $1,2$, and
$1,5,2,6$ are squares modulo 71. At 79 the start 2 works, since 2 is a
square and 6 a nonsquare. Thus $6D_{70;0,4}=17/79$, whereas maximizing over
the starting position gives $25/71$.

## Proof

When $\ell\nmid v$, set $a=u/v\bmod\ell$. Nonvanishing of all $k$ terms
forces $1\le a\le\ell-k$ for sufficiently large $u$. The two signs
at $\ell$ differ precisely when they differ at this start. When
$\ell\mid v$ they agree. This also explains the strict condition
$\ell>k$.

Every prime $\ell>k$ with $\ell>2k-3$ is separating. Over the field,
$a\mapsto(a+i)/(a+j)$ takes every value except 1 exactly once as
$a$ runs over $a\ne-j$. Of the $(\ell-1)/2$ nonsquares at most $k-2$
are lost by forbidding a zero in one of the other positions. For
$k\ge263$ take a prime $2k<q\le4k$ congruent to $23\bmod24$ by
[the prime bound in Section 2](ap-step-four.md#long-axes) applied to
$2k$. Thus $Q<5k$. The finite check below gives the same bound for
$5\le k<263$.

Suppose one limit exceeds the other. The fixed-axis argument of
[Section 2](ap-step-four.md#2-which-axes-can-separate-two-positions)
shows that some prime divisor of a distinguishing axis $d$ must be
separating. Indeed the common residue modulo 24 and equality of every
sign at the prime divisors above 3 would force identical tests.
For $d\ge300$ write $d=cD$ as there. The scaled excess $6s-1$ of
the higher score satisfies

* if $w\ne5$, it is at most $3/D<3/k<25/Q$,
* if $w=5$ and $d$ is composite, it is $25/d<25/Q$ since $d>5k$,
* otherwise $d$ itself is separating and $d\ge Q$.

For the short axes put $H(\ell)$ equal to the maximum of $0$ and
$24m/d-1$ over **all** unit rows with $\ell\mid d$ and $3\le d<300$.
The finite check proves that $H(\ell)$ never exceeds the claimed
maximum at any separating prime. No positive short row involves
a prime larger than 263. These bounds suffice since the smaller
limit is at least $1/6$.

For equality let $P$ realize the maximum, and choose a separating start
$a$ there. Impose $(u,v)=(ta,t)\bmod P$ with $t$ a unit, and $(1,0)$
modulo 24 and at every other prime above 3 up to an increasing cutoff.
Choosing $t$ square or nonsquare sets the desired orientation.
All terms are units at the prescribed primes. By
[Sections 1 and 3](ap-step-four.md#1-realizing-finite-residue-conditions)
the resulting sequences exist, and the designated square position
tends to $1/6$. The nonsquare position has at least the target score
by the short prime-axis rows or the $w=5$ construction for $P\ge300$.
Pass to a convergent vector subsequence. The upper bound forces equality.

## Uniformity in the positions

If $q>k$ is a nonseparating odd prime, $f(x)=\chi_q((x+i)(x+j))$
equals 1 for $1\le x\le L=q-k$. Set $H=\lceil\sqrt q\rceil$.
For $L\ge H$,

$$
 (L-H+1)H^2\le \sum_{x\bmod q}
       \left(\sum_{h=0}^{H-1}f(x+h)\right)^2
 \le Hq+3H(H-1)\sqrt q.
$$

For different shifts the two translated root pairs are distinct.
Otherwise a nonzero translation of odd prime order would preserve a
two-element set. The product is therefore a monic nonsquare, even
when one root is shared. Apply [Weil's bound, Lemma 2.1](https://link.springer.com/article/10.1007/s11139-024-00888-5)
with the quadratic character and at most four distinct roots.
Consequently $L\le5\sqrt q$, also when $L<H$. For every fixed
$\epsilon>0$ the prime number theorem modulo 24 supplies a prime
$q\equiv23\bmod24$ between $(1+\epsilon)k$ and $(1+2\epsilon)k$
for all large $k$. It is separating for every pair. Thus $Q/k\to1$
uniformly, as required.

## Finite certificate

Run [check_fixed_positions.py](check_fixed_positions.py) with Python 3.10
or later. The first command needs no input. The second compares the
[separately generated table](CHECKS.md).

~~~sh
python -B -O check_fixed_positions.py
python -B -O check_fixed_positions.py --csv spectrum.csv
~~~

The script enumerates both coordinates $u,v\bmod d$ of each primitive
block in [the fixed-axis test](proof.md#1-fixed-axes-and-the-residue-test)
and retains both signs in its lift sets. It checks all 27,316 unit rows,
the short-axis sign dependence, and the prime-axis witnesses. At each
prime $p>k$ it encodes the signs at starts $1,\ldots,p-k$ as a bit
string for each position. Two different strings are exactly the
separating condition. Checking all 2,997,401 pairs over $5\le k\le262$
gives $Q\le311$, $Q<5k$ and the required upper bound on every applicable
$H(\ell)$. It also checks the two exceptional intervals for the first
and fifth positions. The check uses exact rational arithmetic.
