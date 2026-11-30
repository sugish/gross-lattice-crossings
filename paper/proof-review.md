# Reconstructing the all-pairs bound

**Finding.** The argument gives both signs of the primitive representation-count difference by norm $400p$ for every prime $p$ and every pair of nonconjugate maximal orders in $B_{p,\infty}$. The review below derives an alternative estimate for the nonzero dual frequencies and checks each case of the final deduction. The revised estimate is a paper proof with an exact rational check of its constants. The [v1.1.0 manuscript](https://github.com/sugish/gross-lattice-crossings/tree/v1.1.0/paper) and [its AI-assisted proof review](https://github.com/sugish/gross-lattice-crossings/blob/a96d56fded2f1bbb7b0202ab2dd95ebd38d40feb/paper/proof-review.md) give the earlier bound $1369p$. External peer review remains open.

## Which geometric facts hold for every pair?

Write $d$ for the minimum **squared** length of one Gross lattice $L$, and use the trace pairing divided by two as Euclidean inner product. A maximal order of reduced discriminant $p$ has Euclidean covolume $p/4$. Project an integral basis starting with $1$ to the trace-zero space and double its three projected basis vectors. This gives $\operatorname{covol}(L)=2p$. For independent $x=2\operatorname{Im}(a),y=2\operatorname{Im}(b)$ the volume spanned by $1,a,b,ab$ is $|x\times y|^2/16$. Its index in the order is therefore $|x\times y|^2/(4p)$, a positive integer.

For $x=2a-\operatorname{trd}(a)$, the norm is $4\operatorname{nrd}(a)-\operatorname{trd}(a)^2$. The trace and norm of an order element are integers. Thus every positive squared length is $0$ or $3$ modulo $4$, and $d\ge3$.

Put $M=\sqrt p\,L^*$. A primitive dual vector is a cross product of a basis of its integral kernel divided by $2p$. This proves $|z|^2\in\mathbf Z_{>0}$ for every nonzero $z\in M$, hence unit separation. Duality in the opposite direction gives $2u\times z\in L$ for any $u,z\in M$. Choose one shortest $u\ne0$. If $z$ is off its line, then $|z|^2\ge |u|\,|z|\ge|u\times z|\ge\sqrt d/2$. This also covers ties for the shortest direction. Points on the chosen line are integer multiples of $u$ because it is primitive. The three squared successive minima satisfy $d=D_1$, $D_1D_2D_3\le 8p^2$ and $D_1D_2\ge4p$. In particular $d\le2p^{2/3}$ and $D_3\le2p$. [Manuscript geometry](geometry.tex) · [Chevyrev–Galbraith, §2, (2.1)](https://arxiv.org/html/1301.6875v4#S2)

## One test function for the two lattices

Choose one radius $\sqrt p/(2|u|)$ for each scaled dual lattice and eleven further radii $2\sqrt p/3$. Their sum satisfies $S\le25\sqrt p/3$. Convolve the indicator of the ball of radius $\sqrt{7p}+S$ with the thirteen spherical probability measures. This gives a **single** radial function $f$ that takes values in $[0,1]$ and equals one on the ball of squared radius $7p$. Its outer radius is at most $(\sqrt7+50/3)\sqrt p<20\sqrt p$.

The Fourier transform of spherical probability measure of radius $r$ in three dimensions is $\sin(2\pi r|\xi|)/(2\pi r|\xi|)$. For each lattice the radius chosen from its shortest dual vector kills all frequencies on that line as well as every frequency of the same length as one of them. At $\xi=z/\sqrt p$ the eleven equal radii give a product bounded by $(4|z|)^{-11}$ since $\pi>3$. [Spherical kernel and Fourier convention](baseline.tex)

Set $b=\max(1,d^{1/4}/\sqrt2)$. Every surviving nonzero dual point has $|z|\ge b$. Disjoint balls of radius $1/2$ give the upper bound $(1+2t)^3$ for the number of all $z\in M$ with $|z|\le t$. Retaining its four terms gives an independent check of the constant in Lemma 5.1. Integrate the count over $b\le|z|\le t$ against $11t^{-12}\,dt$. Summing the contribution from each point gives $|z|^{-11}$, including points on the boundary $|z|=b$. Since $b\ge1$,

$$
\begin{aligned}
\sum_{|z|\ge b}|z|^{-11}
&\le 11\int_b^\infty (1+6t+12t^2+8t^3)t^{-12}\,dt\\
&= b^{-11}+\frac{33}{5}b^{-10}+\frac{44}{3}b^{-9}+11b^{-8}
\le\frac{499}{15}b^{-8}<\frac{297}{8}b^{-8}.
\end{aligned}
$$

The last coefficient is the one in the manuscript. As $b^{-8}\le16d^{-2}$, it bounds the sum by $594d^{-2}$. The ball in the convolution has radius less than $11\sqrt p$, so its volume divided by the common covolume $2p$ is less than $(44/21)11^3\sqrt p<2800\sqrt p$, using $\pi<22/7$. The remaining dual frequencies contribute less than

$$
\frac{2800\cdot594}{4^{11}}\sqrt p\,d^{-2}
=\frac{51975}{131072}\sqrt p\,d^{-2}
<\frac25\sqrt p\,d^{-2}
$$

on each lattice. The bounds give absolute summability on each dual lattice. Periodizing the continuous, compactly supported weight gives the Poisson formula at the origin. The zero-frequency terms agree because the same ball and the same covolume occur on both sides. Summing the two absolute errors proves the stated bound. [Manuscript estimate](linear.tex) · [Exact arithmetic for the constants](../examples/check_linear_bound.py)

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

Assume $a_L(n)\ge a_{L'}(n)$ at every positive integer $n\le400p$, where $a$ counts signed primitive vectors. The identity $r_L(n)=\sum_{h^2\mid n}a_L(n/h^2)$ transfers that weak inequality to ordinary counts throughout the same range. It is strict at the index $n_0\le6p$ just obtained. The common nonnegative weight gives no adverse terms, its value there is one, and the contributions of the zero vectors cancel. Thus the weighted difference is at least one. The following cases use the coefficient $2/5$ for each lattice.

| Case | Contradiction or witnesses |
|---|---|
| $p\le100$ | Both minima are at least three. The sum of the two errors is less than $(4/5)\sqrt p/9\le8/9<1$. |
| $p>100$ and both minima are at least $p^{1/4}$ | The error is less than $(4/5)\sqrt p\,p^{-1/2}=4/5<1$. Equality at the cutoff belongs to this case. |
| $p>100$, the smaller minimum $d_s<p^{1/4}$, and $d_s<d_t$ | $d_s d_t<2p^{11/12}<4p$. Any vector of norm $d_t$ in the shorter lattice must lie on a shortest line by the area bound. Its primitive vectors on this line have norm $d_s$ only. The longer lattice has positive primitive count at $d_t$ and none at $d_s$. The two minima themselves witness opposite signs, with $d_t\le 2p^{2/3}$. |
| $p>100$ and the two minima equal $d<p^{1/4}$ | Lemma 5.2 gives strictly more than $\tfrac12\sqrt{p/d}$ distinct positive ordinary differences on the plateau. Each contributes at least one. The ratio of the error bound to that lower bound is less than $8/(5d^{3/2})<1$ since $d\ge3$. |

For the last row, the common absolute inner product across both lattices is essential. On a shell $n\le7p$, any admissible integer inner product satisfies $a^2\equiv dn\bmod p$ and $|a|<p/2$. Its absolute value and the quotient $(dn-a^2)/(4p)$ are fixed. Each relevant coset supplies one representative with the chosen signed inner product. At zero the two signs coincide. Translating along the shortest-vector line then produces distinct norms with the same strict discrepancy. The formal version of this step counts ordinary vectors. [Lemma 5.2 and its use](linear.tex) · [Lean theorem](../lean/GrossCrossings/OrderSubring.lean)

All four cases exclude weak primitive dominance on the stated interval. Interchanging the lattices excludes the opposite weak dominance. This proves Theorem 5.3 for each ordered pair. The universal conclusion comes from the inequalities for arbitrary lattices. The four [complete small-prime enumerations](../examples/README.md) illustrate different ways a pair can attain its last first crossing.

### Scope of the Lean deduction

The Lean reduction for $400p$ takes trace bases, the primitive counting identity, minimum and area properties, a discrepancy by $6p$, and the common shell-weight estimate as inputs. It checks the numerical comparisons in the four cases above and applies the formal amplification theorem when the minima coincide. A separate Lean lemma combines the two per-lattice errors about a common center. Constructing the weight and obtaining those errors from the two dual lattices are the analytic steps to review on paper. [Revised Lean hypotheses](../lean/GrossCrossings/AllPairsReduction.lean) · [Fixed earlier $1369p$ reduction](https://github.com/sugish/gross-lattice-crossings/blob/a96d56fded2f1bbb7b0202ab2dd95ebd38d40feb/lean/GrossCrossings/AllPairsReduction.lean) · [Build and axiom audit](../lean/README.md)
