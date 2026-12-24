# The full moment above the leading logarithmic scale

Use the [zero-shift experiment](poisson-fixed-fraction.md#1-statement)
with fixed dimension $d\ge2$, $k=d-1$, fixed $x>0$, the first $m$
odd primes $p_i$, and $M=2^{m-1}$, $\kappa_d u^d=x/M$. Put
$$
 P_m=\prod_i p_i,\qquad
 A_m=u^{dk}\prod_i\frac{p_i^k-1}{p_i^d-1}
     =M^{-k}P_m^{-1}\exp(O(\log m)).
$$
The last equality uses $\sum_{i\le m}1/p_i=O(\log m)$.

**Theorem.** Let $1\le r\le M$ be integers with
$$
            r-\log_2 m-2\log_2\log m\longrightarrow+\infty.
$$
Then
$$
 \frac{\mathbb E(Y)_r}{(M)_r}\sim\Pr(Y=M)\sim C_{1,d}A_m,\qquad
 C_{1,d}=\frac{\kappa_d}{2\zeta(d)}
          \int_{X_k}R_1(\Lambda)^{-dk}\,d\mu_k(\Lambda).           \tag{1}
$$
Here $(Y)_r$ is a falling factorial and $R_1$ is the covering radius.
Thus a perfect score has probability tending to one under weighting
by ordered distinct $r$-tuples of hits. A sufficiently large fixed
positive offset also suffices. The optimal offset remains open here.

## 1. A lower order suffices

Write $Z=Y/M$, $L_0=\log m$ and take
$$
 n=\lceil\log_2 p_m+\log_2 L_0+k+8\rceil,\qquad
 \Delta=n-\log_2 p_m .
$$
By $p_m\sim m\log m$ we have $r-n\to\infty$. The estimate to prove is
$$
             \mathbb E Z^n\le A_m\exp(O_{d,x}(m/L_0)).            \tag{2}
$$
This power allows repeated sign labels. Choose $0<c<(\log 2)/d$,
$s=\lfloor c m/\log p_m\rfloor$ and $a=2^{-s}$. Then $a\to0$ and
$d u p_m^s<1$ eventually. By (2) the part of the normalized factorial
moment with $Z\le a$ is at most
$$
             a^{r-n}\mathbb E Z^n\le
             A_m\exp(O_{d,x}(m/L_0)-(r-n)s\log2)=o(A_m),
$$
since $(Y)_r/(M)_r\le Z^r$ and $s\asymp m/L_0$.
Fixing, for instance, $c=(\log2)/(2d)$, the same bound suffices
when $r-n$ is bounded below by a sufficiently large constant
depending only on $d,x$.
The [decreasing fraction theorem](poisson-fixed-fraction.md#6-a-decreasing-fraction)
applies to $Z>a$. Together with the perfect-score formula there, this
gives (1). The remainder of this proof establishes (2).

## 2. Frequencies at a fixed lattice

Fix $L$ and choose a basis $b_1,\ldots,b_d$ of $L^*$ with
$b_1$ shortest and $\prod_i |b_i|\le C_d$. For example use the
[successive projected shortest vectors](poisson-fixed-fraction.md#4-a-uniform-cutoff-for-the-last-minimum).
The projected lengths $h_i$ have product one, and
$h_{i+1}\ge(\sqrt3/2)h_i$ and
$|b_i|\le h_i+\sum_{\ell<i}|b_\ell|/2$ give $|b_i|\le C_d h_i$.
Here and below positive constants depending only on the fixed model
may change between displays.

For each $i$ take $K_i$ to be the largest power of two at most
$1/(4u|b_i|)$, or one if that quantity is below one. Write
$$
           H=\max_i K_i,\qquad U=\prod_i K_i\gg_{d,x} M .
$$
In particular $H>1$ eventually. A hit requires
$\|\langle b_i,z\rangle\|_{\mathbb R/\mathbb Z}\le u|b_i|$
for its sum $z$. Its indicator is bounded by the product of
$$
 C K_i^{-1}\mathcal F_{K_i}(\langle b_i,z\rangle),\qquad
 \mathcal F_K(t)=K^{-1}\left(\frac{\sin(\pi Kt)}{\sin(\pi t)}\right)^2,
$$
using continuous extension at integers. Indeed $\mathcal F_K\gg K$
on $\|t\|\le1/(4K)$, and $\mathcal F_1=1$.

Given the inputs, $Z^n$ is the probability that $n$ independent uniform
full sign rows all hit, because reversal preserves the test. Their
columns $c_v\in\{-1,1\}^n$ are independent uniform. For fixed columns
bound the probability over inputs by first allowing zero in each
$\mathbb F_{p_v}^d$, at total cost at most
$\prod_v(1-p_v^{-d})^{-1}=O_d(1)$. The coordinates in the dual basis
are now independently uniform residues. Expanding the kernels, whose
Fourier coefficients are in $[0,1]$ and vanish outside $(-K,K)$,
leaves in each direction only frequencies belonging to
$$
 \mathcal L_m,\quad
 \mathcal L_v=\{z\in\mathbb Z^n:\ c_i\cdot z=0\bmod p_i,\ i\le v\}.
$$
Thus the conditional probability is at most
$$
   O_d(1) C^{dn}\prod_{i=1}^d\left(K_i^{-n}
           \#(\mathcal L_m\cap[-K_i,K_i]^n)\right),              \tag{3}
$$
where each point count is for a single direction.

Let $\lambda_1\le\cdots\le\lambda_n$ be the sup norm successive minima
of $\mathcal L_m$. For any dyadic $K\ge1$ the point count is at most
$4^n\prod_{\lambda_i\le K}K/\lambda_i$. Indeed subdivide into classes
modulo $2^a\mathcal L_m$ starting at $a=0$. Within a class, differences
from one representative divided by $2^a$ span at most
$\#\{i:\lambda_i\le 2K/2^a\}$ dimensions for $a\ge1$. For $a=0$
use $\#\{i:\lambda_i\le K\}$ since the original points lie in that
span. A subgroup of rank $h$ has at most $2^h$ residues modulo
$2\mathcal L_m$. Multiplying until all classes are
singletons gives the bound, as in the
[scalar kernel argument](poisson-multiscale.md#4-the-gain-from-the-successive-minima).

Put $b=\#\{i:\lambda_i\le H\}$, $j=n-b$ and
$X=\sum_{i\le b}\log\lambda_i$. For $1\le y\le H$,
$\min(y,K_i)\ge y^{\log K_i/\log H}$. Hence (3) is at most
$$
             \exp(O_d(n))\,M^{-j}\exp(-\beta X),
             \qquad \beta=\frac{\log U}{\log H}\ge1.              \tag{4}
$$
We keep the factor $\beta$ to distinguish the exceptional shapes.

## 3. A cut in the successive minima

We give the counting step explicitly. It is the
[cut inequality](poisson-subcritical.md#3-the-cost-of-a-cut-in-the-list-of-lengths)
with the actual prime costs. Fix $b$ and a candidate list
$H_i$ of the $\lambda_i$ rounded **up** to powers of two for
$1\le i\le b$. The number of lists is $\exp(o(m))$ uniformly in
the shape since $P_m\mathbb Z^n\subset\mathcal L_m$, so each minimum
is at most $P_m$ and each rounded value has $O(m\log m)$ choices.
In particular the logarithm of the number of lists is $O(L_0^2)$.
Let $x_i=\log H_i$ and $X_i=\sum_{\ell\le i}x_\ell$.

At each $i$ follow the nested spaces
$$
 W_{i,v}=\operatorname{span}_{\mathbb R}
         (\mathcal L_v\cap[-H_i,H_i]^n),\qquad
 D_{i,v}=\mathcal L_v\cap W_{i,v}.
$$
They decrease with $v$, and increase with $i$. Mark column $v$
at level $i$ when its congruence fails to annihilate $D_{i,v-1}$.
The marked levels form a suffix of length $u_v$ between zero and $b$.
For all matrices realizing the list,
$$
 X\ \ge\ \sum_{v=1}^m(\log p_v)\, g(u_v)
       -O(n\log(n p_m)),\qquad
 g(u)=\frac{u}{j+u}\ (u>0),\qquad g(0)=0.                      \tag{5}
$$

To see this, write $Q_i$ for the sum of $\log p_v$ at marks at level
$i$. While the space is unchanged a mark multiplies the covolume of
$D_{i,v-1}$ by $p_v$. At a dimension drop of size $e$, adjoining $e$
old short vectors to a basis of the new lattice bounds the old
covolume by the new one times $(\sqrt n H_i)^e$. There are at most
$n$ drop positions. The initial covolume is one. If the final dimension
is $s_i\ge i$, the final covolume is at most
$n^{s_i/2}\exp(X_i+(s_i-i)x_i)$ by independent short vectors.
Since the total drop is $n-s_i$, we obtain
$$
    Q_i\le X_i+(n-i)x_i+O(n\log(n p_m)).
$$
For $j>0$ multiply by $j/((n-i)(n-i+1))$ and sum over $1\le i\le b$.
The right side telescopes to $X_b$ plus the indicated error, and the
weights on a suffix of length $u$ sum to $g(u)$. For $j=0$ use $Q_b$
alone. Since $X_b-X\le n\log2$, this proves (5), including the empty
list by direct inspection.

## 4. Averaging one column at a time

For $1\le\gamma\le\beta$ with $\gamma\le2$, replace $\beta$ by $\gamma$
in (4). Combining (4) and (5), the probability for any matrix realizing
the list is bounded by
$$
 P_m^{-1}\exp(O_{d,x}(L_0^2))\prod_{v=1}^m
                 2^{-j}p_v^{1-\gamma g(u_v)}.                  \tag{6}
$$
Here $M^{-j}=2^j2^{-jm}$. The errors are uniform since $n=O(\log m)$.

Consider a prefix which can still realize the fixed list. Write
$\ell=b-u_v$. Given this prefix, for any $1\le i\le b$ the probability
that $\ell\ge i$ is at most $2^{-i}$, **before** restricting the next
column to extendible choices. Indeed the dimension of $W_{i,v-1}$
is at least $i$. The reduction of $D_{i,v-1}$ modulo $p_v$ has that
same rank. It contains $(\prod_{t<v}p_t)(\mathbb Z^n\cap W_{i,v-1})$,
and the integral lattice of the rational subspace is primitive.
Annihilation therefore fixes at least $i$ pivot coordinates of the
column given the others. Its signs are distinct modulo the odd prime.

We bound the conditional mean of the multiplier in (6) with
nonextendible branches given weight zero. On $\ell\le\Delta$
we have $j+u_v=n-\ell>0$, and
$$
 \log_2(2^{-j}p_v^{1-\gamma g(u_v)})
 =-j\left(1-\frac{\log_2 p_v}{n-\ell}\right)
  -(\gamma-1)\frac{u_v\log_2p_v}{n-\ell}\le0.                    \tag{7}
$$
All these possibilities together thus cost at most one. For any
particular $\ell$, include the factor $2^{-\ell}$ for its probability.
At $\gamma=1$ the resulting base-two logarithm is at most
$$
        -\frac{\ell u_v+\Delta j}{j+u_v}
        =-\Delta-\frac{(\ell-\Delta)u_v}{j+u_v},                \tag{8}
$$
which only improves for larger $\gamma$. If $j=u_v=0$ use
$p_v2^{-n}\le2^{-\Delta}$ directly.

If $j\le n/2$ then $b\ge n/2$. On $\ell>\Delta$ the last fraction
in (8) is at least $u_v/8$ when $u_v\le b/2$, since then
$\ell-\Delta\ge n/8$ eventually. For $u_v>b/2$ it is at least
$(\ell-\Delta)/4$. The two geometric sums, including the exceptional
zero denominator separately, cost $O(2^{-\Delta})=O(1/L_0)$.
If $j>n/2$, (7) for $\ell\le\Delta/2$ is at most $-\Delta/4$.
For $\Delta/2<\ell\le\Delta$ sum the bounds $2^{-\ell}$ from (8),
getting $O(2^{-\Delta/2})$. For $\ell>\Delta$ the crude sum is
$(n+1)2^{-\Delta}\le 2^{-k-7}$ eventually, since $n+1\le 2L_0$.
Thus in both cases the conditional mean is at most $1+O(1/L_0)$.
Iterating over the tree of prefixes, then summing over the lists,
using $L_0^2=o(m/L_0)$, gives
$$
            \mathbb E[Z^n\mid L]\le P_m^{-1}\exp(O_{d,x}(m/L_0)). \tag{9}
$$

For $H\le M^{1-\eta}$, where $\eta=16(k+4)/L_0$, we have
$\beta\ge1+\eta/2$ since $U\gg M$. Use $\gamma=1+\eta/2$.
For $p_v\ge\sqrt m$ and $\ell\le\Delta/2$, (7) is at most $-k-4$
eventually. Indeed if $j\ge(n-\ell)/2$ the first term is at most
$-\Delta/4$. Otherwise the second is at most
$-(\eta/4)\log_2 p_v\le-k-4$. For every $j$ the contribution from
$\ell>\Delta/2$ is at most $O(2^{-\Delta/2})+2^{-k-7}$ as above.
This bounds the conditional mean by $2^{-k-2}$ for large $m$.
There are at most $\sqrt m$ smaller primes, to which the bound
$1+O(1/L_0)$ applies. Absorbing the list and rounding costs gives
$$
       \mathbb E[Z^n\mid L]\le P_m^{-1}2^{-(k+1)m}
                   \quad(H\le M^{1-\eta}).                      \tag{10}
$$

## 5. Shape averaging

For $H>M^{1-\eta}$ we have
$\lambda_1(L^*)\le(4uH)^{-1}\ll M^{-k/d+\eta}$. Duality preserves
Haar probability. The expected number of nonzero dual vectors in this
ball, by Siegel's mean formula, is $O_{d,x}(M^{-k+d\eta})$.
This bounds the exceptional probability. Combining it with (9) and
using (10) on the complement gives
$$
 \mathbb E Z^n\le P_m^{-1}M^{-k}\exp(O_{d,x}(m/L_0)).
$$
This proves (2) and hence (1).

The only lattice average in the proof of (2) is the first moment of
the number of short dual vectors. The higher power enters through
independent sign columns, with all repetitions allowed. The conclusion
for distinct labels uses the [large-fraction calculation](poisson-fixed-fraction.md).
