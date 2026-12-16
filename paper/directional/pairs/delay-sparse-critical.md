# The critical scale among primes close to one sixth

Use $Z_p=B(p)/p$ and $\Delta(p)=Cp^{3/4}-U(p)$ as in
[the local amplification argument](delay-amplified.md).
For $L=\log P$, fixed $c>0$ and a positive cutoff $v$, put

$$
 \mathcal A_c(P)=\{P<p\le2P:\ p\text{ prime},\
                      (Z_p-1/6)\log p<c\},\qquad
 D_c(P,v)=\#\{p\in\mathcal A_c(P):\Delta(p)\le v\}.
$$

How much does the restriction to $\mathcal A_c(P)$ cost at and
below $P^{7/12}$? We can keep the leading logarithmic cost of
the restriction itself. At a fixed multiple of $P^{7/12}$ we
also get the order of the relative frequency.

## Results

Fix **sufficiently large** $c$, let
$n=\lceil\log(2P)/(6c)\rceil$, and let $N_n$ count the primes in
the [four cutoff families](../spectrum/rate.md#a-finite-size-implication)
with inclusive endpoints. Put $a_c=17\log 2/(24c)$. There are
arbitrarily large $X$ such that the following estimates hold
throughout $X\le P\le X^6$.

1. For every fixed $k>0$,

   $$
    D_c(P,kP^{7/12})
    \asymp_{c,k}\frac{P^{23/24}}{2^{N_n}L^2}
    \asymp_{c,k}\frac{P^{-1/24}}{L}\,|\mathcal A_c(P)|. \tag{1}
   $$

2. For some absolute $K>0$, set
   $v_*=K P^{7/12}/(\log L)^{1/6}$. Then

   $$
    D_c(P,v_*)=
    P^{23/24}\exp\!\left(-(a_c+o(1))\frac{L}{\log L}\right).
    \tag{2}
   $$

The upper bounds in terms of $N_n$ and $a_c$ hold for **all**
sufficiently large $P$. The two-sided comparison with $|\mathcal A_c(P)|$ in (1)
is asserted on the indicated stretches. [Section 4](#4-a-relative-upper-bound-on-every-block)
gives a one-sided relative estimate on every large block. Thus, interpreting
the logarithm as $+\infty$ when the count is zero,

$$
 \liminf_{P\to\infty}
 \log\!\left(\frac{P^{23/24}}{D_c(P,v_*)}\right)
                 \frac{\log L}{L}=a_c .
$$

The stretches can be chosen independently of $k$, with the
threshold for (1) allowed to depend on $k$. The
[relative asymptotic above the transition](joint-windows.md)
works for every fixed $c>0$ and all sufficiently large blocks.
Its hypothesis $w^3P^{1/8}\alpha/L^4\to\infty$ cannot cover
$w=P^{-1/24}$, where $\alpha=L|\mathcal A_c(P)|/P$.
Here (1) gives order of magnitude at that width. We do not obtain
a relative asymptotic there.

## 1. A common upper bound

Put $n'=\lfloor L/(6c)\rfloor$. Membership in $\mathcal A_c(P)$
implies $Z_p<1/6+1/(6n')$. Conversely
$Z_p<1/6+1/(6n)$ suffices. Both cutoffs satisfy the size condition
$p\ge(36n+1)^4$ eventually. The
[uniform residue criterion](../spectrum/windows.md#uniform-residue-criterion)
at $n'$ requires the common square conditions modulo

$$
 R_{n'}=24\prod_{\ell\in S_{n'}}\ell ,
$$

where $S_{n'}$ consists of the four cutoff families together with
$5,11,31,59,79$. By the [modulus calculation](../spectrum/all-primes.md#1-which-zeros-can-decrease-the-count)
their proportion among the units is $2^{-8-N_{n'}}$, and

$$
 R_{n'}=P^{17/(24c)+o(1)},\qquad
 N_{n'}=N_n+O_c(1),\qquad
 N_n\log2=(a_c+o(1))L/\log L .
$$

The middle estimate uses $n-n'=O_c(1)$ and the fixed slopes of
the four cutoffs. Since $c$ is large, $R_{n'}<P^{1/10}$.
Brun–Titchmarsh in the block gives
$|\mathcal A_c(P)|\ll_c P/(2^{N_n}L)$.

For $v=kP^{7/12}$ or $v=v_*$ the
[geometric lower bound on the deficit](delay-window.md#1-fixing-the-index-before-optimizing-the-shape)
puts any success within $O(vP^{1/4})$ of a center $(r/\lambda)^8$
with $r\asymp P^{1/8}$ prime. Indeed $\sqrt P=o(v)$ and the
distance in the variable $\lambda p^{1/8}$ is $O(v/P^{5/8})$.
There are $O(P^{1/8}/L)$ centers. On each interval of length
$\asymp vP^{1/4}=P^{5/6+o(1)}$ the
[Brun–Titchmarsh inequality, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
costs $O(vP^{1/4}/(\varphi(R_{n'})L))$ per reduced class.
Summing over the common square conditions and centers gives

$$
 D_c(P,v)\ll_c \frac{vP^{3/8}}{2^{N_n}L^2}. \tag{3}
$$

## 2. Which signs to prescribe

Now take $z=25n$, $W_z=\prod_{2<\ell\le z}\ell$ over primes with
no omissions, and $q_n=8W_z$. Since $\log q_n\sim z\sim25L/(6c)$,
choose $c$ large enough that $z\le L/200$, $W_z\le P^{1/20000}$
and $\log q_n\le\eta L$ for the absolute $\eta$ of
[the prime supply](delay-amplified.md#2-a-prime-supply-and-its-cost).
Use only blocks for which $q_n$ satisfies the zero condition (3)
there. By [the good stretches of indices](delay-amplified.md#3-requiring-the-other-maximum-to-be-small)
there are arbitrarily large integers $N$ with this property for
every $N<n\le7N$. Taking $X=\exp(6cN)$ gives precisely the needed
inclusion for $X\le P\le X^6$.

Use the sufficient first branch at $n$, so $p\equiv1\bmod24$,
$e_7=-1$, $e_5=e_{11}=e_{31}=e_{59}=e_{79}=1$, and
$e_\ell=-1$ on the four families, with $e_\ell=(-6p/\ell)$.
This picks a proportion $2^{-9-N_n}$ of the units modulo $q_n$.
The prime supply in each class also applies to the full block
by [Thorner–Zaman, Theorem 1.1 and Remark 1.3](https://arxiv.org/pdf/2108.10878#page=2)
with interval length $P$, decreasing the absolute $\eta$ if necessary.
Hence $|\mathcal A_c(P)|\asymp_c P/(2^{N_n}L)$ on these blocks.

Write $\chi_\ell=(-p/\ell)$,
$V=\prod_{\ell\mid W_z}(1+\chi_\ell/\ell)$.
The first branch fixes $\chi_3=-1$, and at $\ell\ge5$ it fixes
$\chi_\ell=(6/\ell)e_\ell$ whenever it fixes $e_\ell$.
On the four growing families in order $13,17,19,23\bmod24$
the signs of $\chi_\ell$ are $+,+,-,-$.
Consequently

$$
 \sum_{\ell\ {\rm forced}}\frac{\chi_\ell}{\ell}=O(1).
$$

Indeed each family contributes $\frac18\log\log n+O(1)$ before
signs, by Mertens' theorem in fixed progressions. At the remaining
odd primes through $z$ the signs are independent and equiprobable
under the uniform law on the allowed reduced classes, by CRT.

Choose $3\le z_0\le n$. Prescribe positive signs at the still
free primes through $z_0$, numbering $F_0$. Then

$$
 \sum_{\substack{\ell\le z_0\\\ell\ {\rm free\ originally}}}
                     \frac1\ell=\frac12\log\log z_0+O(1).
$$

This uses four remaining classes out of eight modulo 24, with
only finitely many extra exclusions. Among the remaining choices
of signs above $z_0$ at least half have nonnegative **free**
sum $\sum\chi_\ell/\ell$, by symmetry. Keep those choices.
Since $\log V=\sum_{\ell\mid W_z}\chi_\ell/\ell+O(1)$, the
retained classes have

$$
 V\ge c_0\sqrt{\log z_0},\qquad
 \text{proportion among all units modulo }q_n
 \ \ge 2^{-10-N_n-F_0}, \tag{4}
$$

with an absolute $c_0>0$. We will use just this uniform lower
bound for $V$ across different sign patterns.

## 3. Summing the surviving classes

Take the same width $h$ for every retained class. In each interval
of length $Y=hP$ around an eligible prime center, the prime supply
is $\ge Y/(3\varphi(q_n)L)$ per class. Each such class reduces
to a different class modulo $W_z$, because $p\equiv1\bmod8$ is
fixed. By [the local failure bound (2)](delay-amplified.md#1-local-gain-and-the-squared-error)
the number lost in each is at most

$$
 \left(\frac{C_1}{z\log z}
       +\frac{C_2}{h^3\sqrt P\,V}+o(1)\right)
 \frac{Y}{\varphi(W_z)L}.
$$

For $h=P^{-1/6+o(1)}$ we therefore retain
$\gg Y/(\varphi(q_n)L)$ primes per class whenever
$h^3\sqrt P\,c_0\sqrt{\log z_0}$ exceeds a sufficiently large
absolute constant. Here $\varphi(q_n)=4\varphi(W_z)$.
Each survivor has $\Delta(p)\le C_* hP^{3/4}$ by the local test.
The $\asymp P^{1/8}/L$ center intervals are disjoint.
Summing with (4) yields

$$
 D_c(P,C_*hP^{3/4})\gg
       \frac{hP^{9/8}}{2^{N_n+F_0} L^2}. \tag{5}
$$

For (1) take $h=(k/C_*)P^{-1/6}$ and then $z_0$ sufficiently
large but fixed in terms of $k$. The cost $2^{F_0}$ is bounded
in terms of $k$. For (2) take $z_0=\sqrt L$ and
$h=H_0 P^{-1/6}(\log L)^{-1/6}$ with $H_0$ a large absolute
constant. Now $K=C_*H_0$ and $F_0\ll\sqrt L/\log L=o(L/\log L)$.
Combining (5) with (3) gives both assertions.

## 4. A relative upper bound on every block

In fact, for **any fixed** $c>0$ we have, on all sufficiently large
blocks, whenever $\sqrt P=o(v)$ and $v=o(P^{5/8})$,

$$
 D_c(P,v)\le
 \left(\frac{104\lambda}{7C}+o(1)\right)
 \frac vL \sum_{p\in\mathcal A_c(P)}p^{-5/8}. \tag{6}
$$

In particular this proves the upper half of the comparison with
$|\mathcal A_c(P)|$ in (1) without restricting to the good blocks.

Use only the **outer** windows in [the joint count](joint-windows.md#2-windows-centered-at-prime-eighth-powers),
with $w=v/P^{5/8}$ and $g(y)=y^{-5/8}$. Then
$P^{-1/8}=o(w)$, so the $O(\sqrt p)$ term in the geometric estimate
is negligible. The relative width is $b=w/P^{1/8}=v/P^{3/4}$.
Writing $b=P^{-u}$, we can allow the whole closed interval
$1/8\le u\le1/4$ by the
[power-center extension](general-windows.md#2-which-powers-and-how-many-centers).
Indeed the centers have degree eight, the retained prime-index sets
have size $P^{1/8-o(1)}$, and one may take $\tau=1/3$, $k=3$, $\nu=6$ and $\sigma=0$
in the moment bound since $\max(1/3,3/8)-3/8=0$.
Both branch moduli and cosets have the
properties verified in [Section 1 of the joint count](joint-windows.md#1-holding-the-residue-conditions-fixed).
Use the same exceptional-zero convention in the long and short estimates.

For clarity, $|\mathcal A_c(P)|=P^{1-o(1)}$ by
[the all-interval theorem](../spectrum/all-primes.md).
Boundary windows cost $O_c(bP)$ integers since $w=o(1)$.
A mesh cell of length $H\le P^{1-\delta}$ for fixed $\delta>0$
costs at most $O((1+HP^{1/8}/P)bP)$ integers in its windows.
Both errors are $o(w|\mathcal A_c(P)|/L)$. One can thus pass
to subsequences and use the same finite mesh and branches as in
[the cell argument](joint-windows.md#3-counting-without-assuming-a-uniform-distribution-inside-the-block).
On cells of length $P^{1-o(1)}$ summing the smooth majorants over
all centers gives the factor $(104\lambda/(7C))wg(y)/L$, up to
a relative error tending to zero as the mesh and smoothing errors
go to zero. Overlaps only increase this upper bound. Summing over
cells and substituting $wg(p/P)=vp^{-5/8}$ gives (6).
The condition on $w^3P^{1/8}\alpha$ in the joint count enters the
inner-window argument only.

For completeness (3) also follows for **every** fixed $c>0$ in this
range of $v$. Apply the [long-interval coset estimate](broad-cosets.md)
to the necessary common conditions at $n'$. Its modulus has the required
form even when $17/(24c)>1$, and the exceptional factor is at most two.
Thus $|\mathcal A_c(P)|\ll_c P/(2^{N_n}L)$, as required by (6).
The two-sided conclusions above still require sufficiently large $c$.
