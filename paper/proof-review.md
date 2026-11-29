# Reconstructing the all-pairs bound

**Finding.** The argument gives both signs of the primitive representation-count difference by norm $1369p$ for every prime $p$ and every pair of nonconjugate maximal orders in $B_{p,\infty}$. The review below derives an alternative estimate for the nonzero dual frequencies and checks each case of the final deduction. This is a second, AI-assisted derivation of the [v1.1.0 manuscript](https://github.com/sugish/gross-lattice-crossings/tree/v1.1.0/paper). External peer review remains open.

## Which geometric facts hold for every pair?

Write $d$ for the minimum **squared** length of one Gross lattice $L$, and use the trace pairing divided by two as Euclidean inner product. A maximal order of reduced discriminant $p$ has Euclidean covolume $p/4$. Project an integral basis starting with $1$ to the trace-zero space and double its three projected basis vectors. This gives $\operatorname{covol}(L)=2p$. For independent $x=2\operatorname{Im}(a),y=2\operatorname{Im}(b)$ the volume spanned by $1,a,b,ab$ is $|x\times y|^2/16$. Its index in the order is therefore $|x\times y|^2/(4p)$, a positive integer.

Put $M=\sqrt p\,L^*$. A primitive dual vector is a cross product of a basis of its integral kernel divided by $2p$. This proves $|z|^2\in\mathbf Z_{>0}$ for every nonzero $z\in M$, hence unit separation. Duality in the opposite direction gives $2u\times z\in L$ for any $u,z\in M$. Choose one shortest $u\ne0$. If $z$ is off its line, then $|z|^2\ge |u|\,|z|\ge|u\times z|\ge\sqrt d/2$. This also covers ties for the shortest direction. Points on the chosen line are integer multiples of $u$ because it is primitive. The three squared successive minima satisfy $d=D_1$, $D_1D_2D_3\le 8p^2$ and $D_1D_2\ge4p$. In particular $d\le2p^{2/3}$ and $D_3\le2p$. [Manuscript geometry](geometry.tex) · [Chevyrev–Galbraith, §2, (2.1)](https://arxiv.org/html/1301.6875v4#S2)

## One test function for the two lattices

In common Euclidean coordinates choose one radius $\sqrt p/(2|u|)$ for each lattice's scaled dual and add sixteen radii $\sqrt p$. Their sum $S$ is at most $17\sqrt p$. Convolve the indicator of the ball of radius $\sqrt{7p}+S$ with the eighteen spherical probability measures. The multiset of radii uses both lattices. This constructs a **single** radial weight $f$, between zero and one and identically one through squared norm $7p$. Its outer radius is at most $(34+\sqrt7)\sqrt p$. Even its squared radius is strictly less than $1343p$, since $68^2\cdot7<180^2$. This checks the margin inside the stated $1369p$.

The coordinate of uniform surface measure in a fixed direction on a sphere of radius $r$ in three dimensions is uniform on $[-r,r]$. Its Fourier transform is consequently $\sin(2\pi r|\xi|)/(2\pi r|\xi|)$. For $\xi=mu/\sqrt p$ with a nonzero integer $m$, the factor selected for that lattice vanishes. This works on both lines even if their radii coincide. The other sixteen factors together have modulus at most $(2\pi|z|)^{-16}$ at $\xi=z/\sqrt p$. [Spherical kernel and Fourier convention](baseline.tex)

An independent way to sum the remaining points uses the **cumulative** count. Set $b=\max(1,d^{1/4}/\sqrt2)$. Disjoint open balls of radius $1/2$ show that the number of all $z\in M$ with $|z|\le t$ is at most $(1+2t)^3$. For $t\ge b$ this is at most $27t^3$. Integrating the indicator of $|z|\le t$ against $16t^{-17}\,dt$ gives

$$
\sum_{|z|\ge b}|z|^{-16}
\ \le\ 16\int_b^\infty (1+2t)^3t^{-17}\,dt
\ \le\ \frac{432}{13} b^{-13}.
$$

Here the sum is over $z\in M$. It includes the shell boundary and can overcount points on the canceled line. The ball in the convolution has radius less than $20\sqrt p$, so its volume divided by $2p$ is less than $22000\sqrt p$. Since $2\pi>6$ and $b^{-13}\le 2^{13/2}d^{-13/4}<128d^{-13/4}$, the error on **each** lattice is less than

$$
\frac{22000\cdot432\cdot128}{13\cdot6^{16}}\sqrt p\,d^{-13/4}
\ <\ \frac1{25000}\sqrt p\,d^{-13/4}.
$$

The estimates give absolute summability on each dual lattice. The Fourier transform is integrable on Euclidean space, giving a continuous representative of $f$. Its plateau extends to the boundary by continuity. The periodized function is continuous with absolutely summable Fourier coefficients, so its Fourier series evaluates the primal sum at zero. Both zero-frequency terms are the same ball volume divided by $2p$. Subtract and add the two absolute error bounds. This proves Lemma 5.1 with room in its stated coefficient $1/1000$. [Manuscript shell argument](linear.tex) · [Exact arithmetic for the constants](../examples/check_linear_bound.py)

## Is the first discrepancy available without restrictions?

The finite determination input concerns **ordinary** representation numbers $r_L(n)$. Chevyrev and Galbraith apply Schiemann's theorem with cutoff $3D_3\le6p$. Both lattices have Gram determinant $4p^2$. The same section of their paper discusses an algorithm with size and unit assumptions, so it matters that finite determination can also be checked by another route. [Chevyrev–Galbraith, §5.2](https://arxiv.org/html/1301.6875v4#S5.SS2)

For odd $p$, the difference of the two ordinary theta series is nonzero for nonconjugate types and is a holomorphic form of weight $3/2$ at level $4p$. If $n_0$ is its first nonzero coefficient, the half-integral-weight vanishing bound with $k=3$ gives

$$
n_0\le \left\lfloor \frac{3}{24}
[\mathrm{SL}_2(\mathbf Z):\Gamma_0(4p)]\right\rfloor
=\left\lfloor \frac{3(p+1)}4\right\rfloor\le 6p.
$$

The index is $6(p+1)$ for every odd prime. At $p=2$ there is only one maximal-order type, so there is no pair to compare. The modular check uses the qualitative identification of types by their theta series and does not require Schiemann's numerical cutoff. Its conclusion gives one difference of unspecified sign. [Fung–Kane, Lemmas 4.1 and 4.6](https://arxiv.org/html/1511.02082#S4) · [Kumar–Purkait, Lemma 3.1](https://arxiv.org/html/1304.6586#S3) · [Voight, Proposition 11.3.7](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_11)

## From one difference to both primitive signs

Assume $a_L(n)\ge a_{L'}(n)$ at every positive integer $n\le1369p$, where $a$ counts signed primitive vectors. The identity $r_L(n)=\sum_{h^2\mid n}a_L(n/h^2)$ transfers that weak inequality to ordinary counts throughout the same range. It is strict at the index $n_0\le6p$ just obtained. The common nonnegative weight gives no adverse terms, its value there is one, and the contributions of the zero vectors cancel. Thus the weighted difference is at least one. The following cases use the manuscript's weaker coefficient $1/1000$.

| Case | Contradiction or witnesses |
|---|---|
| $p\le100$ | Both minima are positive integers. The sum of the two errors is less than $2\sqrt p/1000\le1/50$. |
| $p>100$ and both minima are at least $p^{1/4}$ | The error is less than $2p^{-5/16}/1000<1$. Equality at the cutoff belongs to this case. |
| $p>100$, the smaller minimum $d_s<p^{1/4}$, and $d_s<d_t$ | $d_s d_t<2p^{11/12}<4p$. Any vector of norm $d_t$ in the shorter lattice must lie on a shortest line by the area bound. Its primitive vectors on this line have norm $d_s$ only. The longer lattice has positive primitive count at $d_t$ and none at $d_s$. The two minima themselves witness opposite signs, with $d_t\le 2p^{2/3}$. |
| $p>100$ and the two minima equal $d<p^{1/4}$ | Lemma 5.2 gives strictly more than $\tfrac12\sqrt{p/d}$ distinct positive ordinary differences on the plateau. Each contributes at least one. The ratio of the error bound to that lower bound is $d^{-11/4}/250\le1/250$. |

For the last row, the common absolute inner product across both lattices is essential. On a shell $n\le7p$, any admissible integer inner product satisfies $a^2\equiv dn\bmod p$ and $|a|<p/2$. Its absolute value and the quotient $(dn-a^2)/(4p)$ are fixed. Each relevant coset supplies one representative with the chosen signed inner product. At zero the two signs coincide. Translating along the shortest-vector line then produces distinct norms with the same strict discrepancy. The formal version of this step counts ordinary vectors. [Lemma 5.2 and its use](linear.tex) · [Lean theorem](../lean/GrossCrossings/OrderSubring.lean)

All four cases exclude weak primitive dominance on the stated interval. Interchanging the lattices excludes the opposite weak dominance. This proves Theorem 5.3 for each ordered pair. The universal conclusion comes from the inequalities for arbitrary lattices. The four [complete small-prime enumerations](../examples/README.md) illustrate different ways a pair can attain its last first crossing.

### What the new Lean check takes as input

The formal deduction uses actual ordinary Gross-vector counts for two subrings. Its inputs are trace bases, a candidate primitive count with its square-multiple identity, the minimum and area properties from geometry, a nonzero ordinary discrepancy by $6p$, and the common nonnegative shell weight with the error of Lemma 5.1. From those inputs Lean proves the existence of both primitive signs by $1369p$, calling the previously established amplification theorem in the equal-minimum case. The analytic construction of the weight and the finite determination theorem here have written proofs. [Formal statement and all input fields](../lean/GrossCrossings/AllPairsReduction.lean) · [Build and axiom audit](../lean/README.md)
