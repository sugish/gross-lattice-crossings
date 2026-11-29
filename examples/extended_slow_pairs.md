# The slowest crossings at 89, 97 and 101

The two lattices in Proposition 6.1 give the unique slowest pair at 59 and 71. At the next primes in the same two families, 89 and 101, other pairs take longer. The intervening prime 97 gives the largest ratio in this interval, $B(97)/97=39/97>2/5$. These are exact finite maxima over every pair at every prime in $[89,101]$. The asymptotic size of $B(p)/p$ is still open.

For an ordered difference of primitive representation counts, $n_+$ and $n_-$ denote the first positive and negative indices. We maximize $\max(n_+,n_-)$ over unordered pairs. In the table the difference uses the left label minus the right label. Its value at the displayed first indices is always $+2,-2$.

| $p$ | Types | Pairs | $B(p)$ | All maximizing pairs | Minima | $(n_+,n_-)$ |
|---:|---:|---:|---:|---|---|---|
| 89 | 7 | 21 | 31 | $(6,7)$ | $19,23$ | $(19,31)$ |
| 97 | 5 | 10 | 39 | $(3,5)$ | $19,23$ | $(19,39)$ |
| 101 | 8 | 28 | 32 | $(i,8)$ for every $1\le i\le7$ | $d_i,32$ | $(d_i,32)$ |

At 101 the seven values of $d_i$ in label order are $3,7,8,11,12,15,15$. The Proposition 6.1 pair has first indices $(24,27)$ at 89 and $(27,28)$ at 101. Its two types have minimum 15 in both cases. The [full table of 59 pairs](extended_slow_pairs.csv) gives ordinary and primitive first indices, signed differences and every tie. Type labels are the one-based positions in the [list of Clifford forms](extended_slow_pairs.py).

## Why the larger minimum can give a tie

The [test of all 59 pairs](minimum_ties.md) compares equality of primitive counts at the larger minimum with attainment of the squared-area bound. It includes a proof of both implications in the range covered here and a separate check using all shortest vectors.

At 89 and 97 the maximizing lattices have minima 19 and 23. Both lattices represent 23 twice, so the right-hand lattice's shortest vectors produce a tie there. These are all the nonempty primitive shells of the pair up to its later witness, with counts given as (left, right).

| $p$ | First positive | Tie at 23 | Next positive | First negative |
|---:|---|---|---|---|
| 89 | $19:(2,0)$ | $23:(2,2)$ | $24:(2,0)$ | $31:(0,2)$ |
| 97 | $19:(2,0)$ | $23:(2,2)$ | $28:(2,0)$ | $39:(0,2)$ |

The left-hand lattice attains the squared-area lower bound $4p$ from the paper. In the listed Gross bases, take $x=(0,0,1)$ at both primes, $y=(0,1,1)$ at 89 and $y=(0,1,0)$ at 97. Their squared norms are 19 and 23. Their inner products are 9 and 7, respectively, so

$$
19\cdot23-9^2=4\cdot89,\qquad
19\cdot23-7^2=4\cdot97 .
$$

The difference $y-x$ has norm 24 or 28, respectively. This exhibits the additional positive shell in each row. At these primes $19\cdot23>4p$, and the criterion $d_i d_j<4p$ that forced crossings at the two minima in the earlier four genera no longer applies. [Area bound](../paper/geometry.tex) · [Comparison with the earlier genera](README.md#which-pairs-take-longest-to-show-both-signs)

## How the lists are certified complete

For the three primes, all congruent to 1 modulo 4, Deuring's type number formula gives $t=H/2+h(-4p)/4$. Here $H$ is the maximal-order ideal class number and $h(-4p)$ counts proper classes of primitive positive binary forms of discriminant $-4p$. The class-number formula gives $H=\lfloor p/12\rfloor$ when $p\equiv1\bmod12$ and one more when $p\equiv5\bmod12$. The code enumerates the reduced binary forms with $|b|\le a\le c$, $a\le\sqrt{4p/3}$ and the usual boundary convention $b\ge0$ when $|b|=a$ or $a=c$. [Deuring's type number formula, Voight, Proposition 30.9.2](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_30#FPar43) · [Xue–Yu, equations (1.1)–(1.2)](https://arxiv.org/html/1809.04316#S1.E2)

| $p$ | $H$ | $h(-4p)$ | Supersingular $j$ in $\mathbb F_p$ | $t$ |
|---:|---:|---:|---|---:|
| 89 | 8 | 12 | 0, 6, 7, 13, 52, 66 | 7 |
| 97 | 8 | 4 | 1, 20 | 5 |
| 101 | 9 | 14 | 0, 3, 21, 57, 59, 64, 66 | 8 |

The code also checks the count by Frobenius orbits on the $H$ supersingular $j$-invariants in $\mathbb F_{p^2}$. If $R$ of them lie in $\mathbb F_p$, their number of orbits is $(H+R)/2=t$. For each $j\in\mathbb F_p$, count the points on a model $y^2=x^3+ax+b$ by summing the quadratic character. For $j\ne0,1728$ use $(a,b)=(3k,2k)$ with $k=j/(1728-j)$. At the two exceptional values take $(0,1)$ and $(1,0)$, respectively. For these primes a model is supersingular exactly when its trace is zero. [Chevyrev–Galbraith, §2, Deuring correspondence](https://arxiv.org/html/1301.6875v4#S2)

Each ternary form in the script has a positive-definite doubled Gram matrix of determinant $2p$ and gives a maximal even Clifford order. Its Gross Gram matrix is the adjugate. The script enumerates all vectors through norm 256 using the inverse-Gram coordinate bounds and checks the primitive counts by square-content decomposition. Every pair has different representation counts within this range, which certifies that the listed types are distinct. Their number reaches $t$ at each prime, proving completeness. [Clifford construction and enumeration bounds](README.md#certificates-for-the-orders)

Run from the repository root with Python 3.9 or later.

~~~sh
python examples/extended_slow_pairs.py --check
~~~
