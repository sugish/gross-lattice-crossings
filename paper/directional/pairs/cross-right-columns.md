# Removing the smaller prime labels in the rough correlation test

Use the [rough correlation test](cross-rough-sieve.md), with its
original positive weights $t_e$, unit restriction, $\kappa=0.24$,
$X=2P$, $N=\lfloor P^{0.029}\rfloor$ and good ordered pairs.
We change the partition and allow different cutoffs. Take
$$
 \alpha=0.376,\quad 0<a\le0.075,\quad a\le\beta\le\alpha-3a,
 \qquad z=X^a,\quad R_0=\alpha/a,\quad s=(\alpha-\beta)/a.
$$
Both parameters are fixed before taking $P$ large. Keep only
entries $e=(r,p,v)$ with $v>1$, $p>X^\beta$ and every prime
divisor of $v$ at least $z$. Partition **the rows** into $N$
groups of masses $\mathcal M/N+O(\max_r M_r)$ by cutting the
cumulative input mass at multiples of $\mathcal M/N$. Each entry
belongs to the group of its row. In particular these are not the
equal logarithmic bins in $v$.

Let $G$ denote $N$ times the sum of $t_e t_{e'}$ over good pairs
in the same group. Write $b_i$ for the mass of the prime column
$v=1$ in group $i$, with the same normalization, so that
$\sum_i b_i=d_1$. Put $V=N\sum_i b_i^2$.
For the linear sieve functions $f,F$ define
$$
 H(g)=2e^{-\gamma}\left(\frac{1-\alpha}{a}g(R_0)
                                 +(1+s)g(1+s)\right),\quad
 B=H(f),\qquad U=H(F).
$$

**Proposition.** Unconditionally
$$
 B^2-2B d_1+V-o(1)\le G\le U^2-2U d_1+V+o(1),\qquad
 d_1^2\le V\le(4/\alpha+o(1))d_1 .                               \tag{1}
$$
In particular $G\le B^2-\eta$ for fixed $\eta>0$ would imply
$d_1\ge\eta/(2B)-o(1)$. The missing sign matters. With
$\beta=0.3759$ and $a=1/160000$, **both** prime labels now exceed
$X^{0.3759}$ and $U^2-B^2<10^{-6}$. Hence $G\le B^2+10^{-6}$
eventually, but (1) allows $d_1=0$. The small excess is achieved by
lowering the roughness cutoff and increasing $B$. It does not
approximate a solution for the original fixed test.

## 1. Sieve the integer, then subtract all smaller labels

Use a single row normalized by $M_r$, writing
$w_n=A_{r,n}\mathbf1_{(n,q(r))=1}/M_r$. Uniformly in the row,
$$
 \sum_{m\mid n} w_n=\mathbf1_{2\nmid m}/m+e_m
 \quad\text{(sum over $n$)},\qquad
 \sum_{m\le X^\alpha}|e_m|\ll P^{-c}
$$
for some $c>0$, by [maximal Type I](strip-typei-nonzero.md),
smooth progression summation and [nonunit removal](strip-balanced-i.md#1-the-main-mass-and-common-divisors).
Write $n$ rough if all its prime divisors are at least $z$.
First keep repeated powers in the total logarithm and put
$$
 T_r=\sum_{n\ {\rm rough}}w_n\left(\log n-
                  \sum_{\substack{p\mid n\\z\le p\le X^\beta}}
                         \log p\right).
$$
Apply [Merikoski, Lemma 14](https://arxiv.org/pdf/1811.03008#page=14)
with density $1/\ell$ on odd primes and zero at two, using Mertens'
theorem for the dimension and product. The first term, at level
$X^\alpha$, is between $2e^{-\gamma}f(R_0)/a$ and
$2e^{-\gamma}F(R_0)/a$ up to $o(1)$ since
$\log n=\log X+O(1)$.

For each subtracted prime $p$, sieve $j\mapsto w_{pj}$ at level
$X^\alpha/p$ with model mass $1/p$ and errors $e_{pd}$.
Here $p\ge z$, so roughness is a test on $j$ alone. The weighted
sum of the errors is $O_a(P^{-c}\log X)$ because each modulus
has boundedly many such prime divisors. The sieve parameters
lie in the fixed interval $[s,R_0-1]$. Partial summation using
$\sum_{p\le y}(\log p)/p=\log y+O(1)$ gives upper and lower
costs, respectively,
$$
       2e^{-\gamma}\int_s^{R_0-1} g(t)\,dt+o(1),
                         \qquad g=F,\ f.
$$
Subtract the upper cost for the lower bound and conversely.
The equations $(u f(u))'=F(u-1)$ and $(u F(u))'=f(u-1)$
telescope the integrals exactly, giving $B-o(1)\le T_r\le U+o(1)$.

This counts each eligible large prime once plus a nonnegative
excess from repeated prime factors of any size above $z$.
The excess is $o(1)$ after averaging rows with weights $M_r/\mathcal M$.
For $z\le p\le P^{0.32}$ the [individual modulus bound](high-count.md)
on $p^2$ gives $P^{o(1)}(1/z+P^{0.32+0.1249375-0.499625})$
after normalization, allowing a factor $\log X$ on the input
and using the unit restriction. For larger primes apply the
[row and global counts](cross-cm-prime.md#2-dropping-higher-powers-before-taking-the-square).
No rowwise saving is needed for the last range.

## 2. The two sides of the square

Let $x_i$ be the mass of the retained composite entries in group $i$.
The row bound gives
$$
 (B-o(1))/N\le x_i+b_i+r_i\le(U+o(1))/N,\qquad
                        r_i\ge0,\quad\sum_i r_i=o(1),
$$
where $r_i$ is the excess just described. Indeed
$\max M_r/\mathcal M=P^{-1/8+o(1)}=o(1/N)$.
The upper sieve on a row at level $X^\alpha$ with cutoff
$X^{\alpha/2}$ gives $N b_i\le4/\alpha+o(1)$.
Also $B>4/\alpha$ since $f$ increases weakly,
$R_0\ge5$, $s+1\ge4$ and
$2e^{-\gamma}f(4)=\log3$.
Squaring after subtracting $b_i$, and then dropping $r_i$ at
total cost $O_{a,\beta}(\sum_i r_i)$, proves (1) for $N\sum_i x_i^2$.
The bounds on $V$ follow from Cauchy and the bound on $N b_i$.

The good-pair restriction costs $o(1)$. For fixed $e$ each
prime dividing $q(r)pv$ is at least $P^{\min(a,0.03)}$.
When such a prime $\ell$ divides the other row modulus it is
at least $P^{0.03}$, so even after the factor $N$ the quartic
root count of [the original test](cross-rough-sieve.md) saves a
power. For $\ell\mid p'v'$ use the individual modulus bound in
each row of this group. The unit restriction discards
$\ell\mid q(r')$. The group mass supplies the extra $1/N$,
so the corresponding partner mass after multiplication by $N$
is $O(P^{o(1)}(\ell^{-1}+P^{-0.3746875}))$. The number of
primes considered is bounded for fixed $a$, proving (1).

## 3. Size of the remaining interval

For $u\ge1$ the linear sieve equations give
$u(F(u)-f(u))=2e^\gamma\rho(u-1)$, where $\rho=1$ on $[0,1]$
and $t\rho'(t)=-\rho(t-1)$ above 1. Indeed the initial data
and the delay equation agree. The relation
$t\rho(t)=\int_{t-1}^t\rho(v)\,dv$ for $t\ge1$ shows positivity
and hence monotonicity and $\rho(t)\le1/\lfloor t\rfloor!$.
Also $f\le1\le F$ by applying the sieve to independent uniform
residues at odd primes through the level, with zero remainders
and odd inputs. Thus $f$ increases and $F$ decreases weakly.
Consequently
$$
 U-B=4\left(\frac{1-\alpha}{\alpha}\rho(R_0-1)+\rho(s)\right)
                   \le\frac4{\alpha\lfloor s\rfloor!}.
$$
At $s=16$ in the displayed example, $B\le 2((1-\beta)/a+1)$.
Multiplying the last bound by $2B+4/(\alpha\,16!)$ gives
$U^2-B^2<10^{-6}$. The excess can be made arbitrarily small by
increasing the fixed integer $s$ with $a=(\alpha-\beta)/s$,
since $B=O_\beta(s)$. Each such choice gives a different test.

For the original $a=0.075,\beta=0.076$, (1) also holds with the
original cofactor cutoff $v\le X^{0.924}$ **in the row partition**.
The extra prime labels belong to $[X^\beta/2,X^\beta]$ and cost
$O(1/\log X)+o(1)$ per normalized row by the same upper sieve.
Here $U\le 2e^{-\gamma}\,13.32 F(5)<15$, hence $G\le225+o(1)$.
Indeed $5F(5)/(2e^\gamma)=1+\int_2^4\log(t-1)\,dt/t<1.407$.
For a rational check divide $[2,4]$ into 4096 equal parts, taking
the right endpoint for the numerator and the left endpoint for
the denominator. Bound $\log x$ above by
$2\sum_{j=1,3,\ldots,31}h^j/j+2h^{33}/(33(1-h^2))$ with
$h=(x-1)/(x+1)$. The original equal-logarithm partition is not
covered by this upper bound.

Run `python -B -O check_cross_bins.py` for this last computation.
[CrossRowMass.lean](../../../lean/GrossCrossings/Directional/CrossRowMass.lean)
checks the telescoping algebra, the square with explicit remainders,
the prime implication and the $16!$ bound. The sieve estimates and
their uniformity are paper inputs.
