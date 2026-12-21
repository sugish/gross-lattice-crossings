# A moving ramified level in the Gross plane model

The level contains primes ramified in the quadratic field. It also
records the allowable **generators** of a cyclic group. A theorem for
a fixed modular surface, or a theorem for varying split level on
$Y_0(N)$, would leave both points to check.

## 1. Result and external input

Let $p$ be prime, $p\nmid 2k$, and write $k=\kappa s^2$ with $\kappa$
squarefree. Use either available content $g$ in
[the plane correspondence](layer-atoms.md#1-plane-classes-and-the-two-delays).
The second row, $g=4$, applies only for odd $k$ with $kp\equiv3\bmod4$.
Put $d=\kappa p$, $E=\mathbb Q(\sqrt{-d})$ and
$X=\mathrm{PGL}_2(\mathbb Q)\backslash\mathrm{PGL}_2(\mathbb A)$.
Use Haar **probabilities** $\mu$ on $X$ and $\nu_{p,k,g}$ on
[the translated torus](layer-atoms.md#3-checking-the-orbit-against-the-arithmetic-labels),
before imposing any square test or height restriction.

Let $K(n)$ denote the image of the principal subgroup of
$\mathrm{GL}_2(\widehat{\mathbb Z})$ modulo $n$. For a fixed basis of
the real Lie algebra, let $\mathcal D_j(\Phi)$ be the sum of sup norms
of derivatives under right translation through order $j$, including
the function itself.

**Proposition (using Venkatesh's Theorem 7.1 as stated).**
There are absolute $\delta,\beta>0$ and an integer $j$ such that,
for every smooth, compactly supported, right $K(4k)$-invariant test,
$$
 \left|\nu_{p,k,g}(\Phi)-\mu(\Phi)\right|
 \ll (\kappa p)^{-\delta}(8ks)^{4\beta}\mathcal D_j(\Phi).
 \tag{1}
$$
This gives the estimate (U) in
[the simultaneous limit argument](poisson-planes.md) with
$A=6\beta$, or $4\beta$ for squarefree $k$. Thus it covers
$k=p^{o(1)}$ and also $k\le p^\eta$ for some absolute $\eta>0$.
In the latter statement take $\eta<1/3$ and $\eta A<\delta$.
Convergence to a Poisson process also requires the many-mark limit
on the geometric side and $\omega(k)\to\infty$.

**Scope of this citation.** The source is
[Venkatesh, *Sparse equidistribution problems, period bounds and subconvexity*,
§7.1, equations (7.1)–(7.2) and Theorem 7.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=55).
It states a power saving with a level-sensitive norm and explicitly
omits the proof. The argument below verifies the reduction to that
statement. It uses no GRH and extracts no numerical exponent from it.
[ELMV, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
suffices for a fixed $k$ but supplies no such estimate for changing
tests.

## 2. The change of frame

The ground field $\mathbb Q$ is totally real of narrow class number
one. The parameter $d$ is positive and squarefree even when $k$ has
square factors. In [Venkatesh's notation](https://arxiv.org/pdf/math/0506224#page=47)
the matrix for $\sqrt{-d}$ is $-J$ where
$$
 J=\begin{pmatrix}0&-1\\d&0\end{pmatrix},\qquad
 D_\infty=\operatorname{diag}(1,\sqrt d).
$$
We use $J$ instead. This precomposes the embedding with conjugation
of $E$ and preserves the full torus probability. Write $\lambda_d$
for the resulting probability translated on the right by $D_\infty$
at the real place only.

In the plane construction the order basis is $1,\alpha$ with
$\alpha=a+b\sqrt{-d}$, where
$$
 (a,b)=(0,2s)\quad(g=1),\qquad
 (a,b)=(1/2,s/2)\quad(g=4).
$$
Its real column matrix and its change of basis into the $J$ model are
$$
 B_\infty=\begin{pmatrix}1&a\\0&b\sqrt d\end{pmatrix},
 \qquad P=\begin{pmatrix}0&-b\\1&a\end{pmatrix}.
$$
Indeed the columns of $P$ are $e_2$ and $(aI+bJ)e_2$. Hence the
multiplication embedding in the order basis is $P^{-1}\iota_J P$.
The plane packet uses $B_\infty^{-1}$ as its real right translate.
Removing $P^{-1}$ on the left of the adelic frame and using
$$
 P B_\infty^{-1}
 =\frac{1}{\sqrt d}D_\infty R,\qquad
 R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
$$
gives the exact identity
$$
 \nu_{p,k,g}(\Phi)=\lambda_d(\Psi),\qquad
 \Psi(x)=\Phi\bigl(x(P_f,R)\bigr),\qquad \mu(\Psi)=\mu(\Phi).
 \tag{2}
$$
Here $P_f$ uses the same rational matrix at all finite places.
Thus square factors and the nonmaximal order occur in a finite
translation. The real change costs only a fixed rotation.

## 3. Cost of the translation

Use $C=P$ for $g=1$ and $C=2P$ for $g=4$. Both choices are integral
with determinant $2s$. For $u\equiv I\bmod 8ks$,
$$
 C^{-1}(u-I)C=\frac{\operatorname{adj}(C)(u-I)C}{2s}
             \equiv 0\bmod 4k.
$$
The statement is entrywise over $\widehat{\mathbb Z}$, including the
primes above $2$ and those dividing both $d$ and the test level. Thus
$\Psi$ is right $K(8ks)$-invariant. Its support is compact for each
$k$. We need no uniform bound on the size of this support.
Conjugation by $R$ gives $\mathcal D_j(\Psi)\ll_j\mathcal D_j(\Phi)$.

Apply [Venkatesh, §2.10](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=25)
to the lift with trivial central character. The starred seminorm is
bounded by the pre-Sobolev expression built from the largest **local
principal** subgroups fixing the test. Their product contains the
principal subgroup modulo $Q=8ks$. The full general linear group
index is at most $Q^4$. Consequently
$$
 S^*_{\infty,j,\beta}(\Psi)
 \ll_j Q^{4\beta}\mathcal D_j(\Phi).
$$
The level is allowed to vary in Theorem 7.1. Substitution in that
theorem and (2) proves (1), since $N_{\mathbb Q}(d)=\kappa p$.

## 4. Conditioning and the population

The square condition $E_g$ of
[the projective marking](layer-atoms.md#2-a-projectively-well-defined-marking)
is clopen of level dividing $4k$. Its probability is $1/c_g$ under
both measures, with $c_1=2^{\omega(k)+1}$ and $c_4=2^{\omega(k)}$.
For $\mu$ this follows from the unit determinant square classes under
finite right translation. For $\nu_{p,k,g}$ it follows from the
[proper-class count](fixed-planes.md#2-counting-proper-classes).
The full adelic main term in (1) matters. In spectral language the
only nontrivial quadratic determinant character trivial on the
torus is the field character, by quadratic reciprocity for ideles
(the norm subgroup theorem). Its conductor is divisible by $p$.
At $p$ the test has full compact invariance, so that character cannot
contribute. In particular no component depending on the ramification
at the primes of $k$ has to be added.

Multiplication by $1_{E_g}$ costs no real derivatives. Passing to the
conditional means multiplies the error by $c_g=k^{o(1)}$. The
empirical sample is uniform on proper classes before the cusp cut.
After the cut each unoriented plane occurs with two orientations,
by [strict reduction](fixed-planes.md#3-from-labels-to-pairs)
since $4e<4p/k<p$ for $k>4$. All its completions are retained
together. There is no extra weighting by a choice of generator or
by the number of short representatives.

For clarity, the fixed-$k$ estimate on discarded classes in the plane
correspondence is unnecessary here. On each fixed compact set of
unmarked shapes the second squared minimum is $O(\sqrt{kp})$,
hence below $p/k$ once $k^3=o(p)$. Apply (1) to smooth compact
cutoffs of unmarked shape times $1_{E_g}$ and then exhaust the
modular surface. The discarded conditional probability tends to zero,
and the retained population is nonempty eventually. This argument
does not require an effective lower bound on class numbers.
The determinant identity forces $4k^3<p$ for any retained plane, so
there is no unrestricted extension past this scale.

The [process argument](poisson-planes.md) applies the same estimate
to real smoothings of bounded functions of all the marks. The
normalization there is $\pi 2^{\omega(k)-1}(h_\sigma-p/k)/(2\sqrt{kp})$.
The denominator $2\sqrt{kp}$ is the covolume of the actual plane,
also when its content is four. The estimate here does not assume
independence between the marks.
