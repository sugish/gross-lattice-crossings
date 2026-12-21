# Only one vertical fiber contributes in the cusp

## 1. Statement

Take a Haar random area-one planar lattice. Given the lattice take
independent uniform points $U_v$ of exact orders $N_v\ge3$ on its
torus, with pairwise coprime orders, and an independent common
shift $T$ with $2T=0$. For a sign label $\sigma$ modulo simultaneous
reversal, count a hit if $T+\sum_v\sigma_v U_v$ has distance at most
$u$ from zero. Put
$$
 M=2^{m-1},\quad u=\sqrt{x/(\pi M)},\quad 1/2\le x\le2,\quad
 \rho=ru,\quad L=\log m,\quad w=2^{r-1}.
$$
Here $m$ counts inputs and $r$ is a positive integer. Assume
$w/(mL)\to d_*$, where $(1+d_*)\log(1+d_*)-d_*\log d_*=\log2$.
The radius $\rho$ is used only for frequency cutoffs.

In the cusp $s<M^{-1/8}$, where $s$ is the shortest lattice length,
take a reduced basis $(s,0),(\alpha s,1/s)$. The **vertical fiber**
of a hit is its second basis coordinate modulo one and up to sign,
or equivalently the absolute value of its representative in
$[-1/2,1/2]$. This definition is independent of the chosen sign
representative and of the reduced basis.

**Proposition.** Fix $\epsilon>0$. The expected number of ordered
$r$-tuples of distinct hits **in the cusp** for which either
$s/u>e^{\epsilon m}$ or at least two vertical fibers occur is
$O(e^{-c_\epsilon m})$ for some $c_\epsilon>0$, uniformly in the
orders, shifts and $x$ above. The ordinary region $s\ge M^{-1/8}$
is excluded from this estimate. Its contribution to the factorial
moment is $x^r+O(e^{-cm})$ by
[the inner-window argument, §2](poisson-inner-window.md#2-shape-and-frequency-bookkeeping).

## 2. The count with a non-sign normal

We use [the inner-window argument](poisson-inner-window.md), abbreviated
IW. Sort the inputs by decreasing least prime factor. For a sign
matrix with columns $c_v\in\{\pm1\}^r$ write
$$
 \mathcal L_a=\{z\in\mathbb Z^r:N_v\mid z^tc_v\ (v\le a)\},
 \quad W_a(h)=\operatorname{span}_{\mathbb R}
                    (\mathcal L_a\cap[-h,h]^r).
$$
Let $\lambda_i(a)$ be its successive minima in the sup norm.
For a fixed dyadic cutoff $H$ write $W=W_m(H)$, $k=\dim W$,
$j=r-k$ and $X=\sum_{i\le k}\log\lambda_i(m)$. Use the normalized
count $\mathcal W=\sum 2^{-jm}e^{-X}$ over all such matrices,
allowing all signs and repetitions. With $p_i$ the $i$th prime
starting at two, put
$$
 q_v=p_{m+1-v},\qquad l_v=1+w/q_v,\qquad
 \prod_v l_v=\exp(m\log2+o(m)).
$$
The last equality is IW (I).

We claim, for an absolute $c>0$,
$$
 \mathcal W(j=1,\ W^\perp\cap\{\pm1\}^r=\varnothing)
        \le e^{-cm}\prod_v l_v .                              \tag{1}
$$
Let $k=r-1$, and use [IW §6](poisson-inner-window.md#6-proof-of-ivc-by-the-first-occurrence-of-the-final-plane).
Let $t$ be the first $a$ with $W_a(h_k(a))=W$, where $h_k(a)$
rounds $\lambda_k(a)$ up to a power of two, and put
$X_t=\sum_{i\le k}\log\lambda_i(t)$. At fixed $t$ the prefix
determines $W$. For that prefix the sum over suffixes is bounded by
$$
 \exp(O(r\log r))\,2^{-t}e^{-X_t}\prod_{v>t}l_v .              \tag{2}
$$
Indeed IW charges weight one if the column annihilates
$\mathcal L_{v-1}\cap W$ modulo $N_v$, and $1/q_v$ otherwise.
The branch sum divided by two is at most $l_v$. If weight one is
impossible at a given position, this bound improves to $w/q_v$.

The prefix sum of $2^{-t}e^{-X_t}$ is at most
$\exp(O(L^2)-c_0t)\prod_{v\le t}l_v$ for some $c_0>0$.
For $X_t<t\log w$ this is IW (VII)–(IX) with the recorded lengths
costing $\exp(O(L\log(2+tL)))$. For $X_t\ge t\log w$ the trivial
count gives at most one, and $\min_v l_v=1+w/p_m\to1+d_*>1$.
This proves the required saving for $t\ge m/32$. Also
$X_t\ge t\log w+m$ costs at most $e^{-m}$ by the trivial count.

It remains to take $t<m/32$ and $X_t<t\log w+m$. A primitive
integral normal $n$ to $W$ satisfies
$$
 \log\|n\|_\infty\le X_t+O(r\log r),
$$
by the maximal minors of independent rows realizing the first
$k$ minima at time $t$. If the normal line contains no sign vector,
choose two indices $a,b$ with $\Delta=n_a^2-n_b^2\ne0$.
At any weight-one step $v>t$, the column annihilates
$\mathbb Z^r\cap W$ modulo $N_v$ since multiplication by
$\prod_{i<v}N_i$ takes that lattice into $\mathcal L_{v-1}\cap W$
and is invertible modulo $N_v$. In particular
$n_b(c_v)_a\equiv n_a(c_v)_b\bmod N_v$, by testing
$n_b e_a-n_a e_b$. Squaring gives $N_v\mid\Delta$.

On $m/4\le v\le m/2$ we have $\log N_v\ge\log q_v\ge(1-o(1))L$.
Pairwise coprimality and $\log|\Delta|\le 2X_t+O(r\log r)
\le(1/16+o(1))mL$ allow at most $(1/16+o(1))m$ such divisors.
Thus on at least $m/8$ positions in this interval, fixed by the
prefix alone, the factor in (2) improves by the ratio
$w/(w+q_v)<1/2$ for large $m$, since $d_*<1/2$.
This pays for all subexponential losses, including the sum over $t$,
and proves (1).

## 3. Frequency and shape bounds

Set $s'=\max(s,\rho)$,
$K_1=\max(1,\lfloor s'/(16\rho)\rfloor)$ and
$K_2=\lfloor1/(8\rho s')\rfloor$. Round $K_2$ up to a power of two
$H$, so $H<1/(4\rho s')$. Using
[the scalar kernels](poisson-multiscale.md#4-the-gain-from-the-successive-minima)
as in IW (III), the probability of all hits given the shape is at most
$$
  \exp(O(L\log L))M^{-j} e^{-X}
         \prod_{i\le k}\min(K_1,\lambda_i(m))^{-1}.
$$
The larger cutoff radius costs only $(C r^2)^r=\exp(O(L\log L))$
because $K_1K_2\asymp\rho^{-2}$.

IW (IVa) still gives $\mathcal W(X\le4\log H)\le\exp(o(m))$.
Indeed [its proof](poisson-inner-window.md#3-proof-of-iva-for-small-x)
uses $X\le2\log H$ only through $X=O(m)$, both in replacing $L$
by $r\log2$ and in bounding the number of late marks.
Hence these matrices cost exponentially little after multiplication
by the cusp probability $O(M^{-1/4})$. The normalization change
$2^{jm}M^{-j}=2^j$ is subexponential.

Otherwise the product of the minima factors before inversion is
at least $K_1^{X/\log H}\ge K_1^4$. On a dyadic bin
$J\le K_1<2J$ the shape mass is $O(\rho^2 J^2)$ since
$s\ll \rho K_1$. Thus for fixed $H,k,J$ the integrated count is at most
$$
    \exp(O(L\log L)) M^{-1} J^{-2}\mathcal W .
$$
By IW (IVb) and (1), all cases except a sign normal with $j=1$
are exponentially small. For all cases combined IW (IVb,c) gives
$\mathcal W\le\exp(m\log2+o(m))$. If $s/u>e^{\epsilon m}$ then
$J\gg e^{\epsilon m}/r$, so the same conclusion holds there from
$J^{-2}$. There are only polynomially many triples $H,k,J$.

## 4. The remaining hits

For each row let $y_a$ be the signed representative of the second
coordinate of its hit, so $|y_a|\le us$. For
$z\in\mathcal L_m\cap[-H,H]^r$, the defining congruences cancel
all inputs modulo one, leaving $z^ty\in\tfrac12\mathbb Z$ from the
common shift. But
$$
               |z^ty|\le rHus<1/4 .
$$
Hence $y\in W^\perp$. When $j=1$ and the normal line contains a
sign vector, all $|y_a|$ are equal. This proves the proposition.
The conclusion concerns vertical coordinates only. It places no
restriction on how the hits are arranged along the short circle.
