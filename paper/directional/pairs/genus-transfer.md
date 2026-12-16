# From a ternary genus to the shortest Gross norm

The input to [Typical pairs](typical-pairs.md) is the weak convergence
of one normalized minimum. It is a special case of
[Pham, Theorem B(1), (1.9)–(1.10)](https://arxiv.org/pdf/2611.18167v1#page=4).
Here is a second way to obtain just this input, directly from
Einsiedler, Margulis, Mohammadi and Venkatesh (EMMV),
[*Effective equidistribution and property (τ)*](https://doi.org/10.1090/jams/930),
JAMS **33** (2020), 223–289, [Theorem 3.1 and its proof](https://arxiv.org/pdf/1503.05884#page=9).
We make the weights explicit using their adelic description. We need
no estimate for Sobolev norms of functions of the shortest vector and
do not attempt to recover Pham's effective bound.

## 1. One genus, all types

Fix $p>3$, $B=B_{p,\infty}$, a maximal order $R$, and its Gross lattice
$X=\{2a-\operatorname{trd}(a):a\in R\}$ in the space of pure quaternions
$V=B^0$ with norm $\operatorname{nrd}$. Use the Gram matrix $G$ for
the half-trace pairing, so the norm polynomial is $x^tGx$. Recall the
[adjugate parametrization](../short.tex) and
[isometry criterion](../limits/README.md) from the directional argument.
Here $\det G=4p^2$ and $M=2pG^{-1}$ is even integral with determinant
$2p$. These are matrices of different forms. We apply EMMV to **$G$**.

All maximal orders are locally conjugate. Taking the Gross lattice
commutes with localization and conjugation, so all these ternary
lattices belong to the same genus. Conversely, let $G'$ represent a
class in the genus of $G$. The determinants have the same valuation
at every prime and are positive, so $\det G'=4p^2$. In particular
$G'$ is integral for the half-trace convention, including at 2, by
local isometry. For every finite prime $\ell$, the matrix
$2p(G')^{-1}$ is congruent to $M$ by an integral invertible change
of basis over $\mathbb Z_\ell$. Hence it is globally integral with
even diagonal. Its determinant is $2p$ and its adjugate is $G'$.
By the even Clifford correspondence this gives an order of reduced
discriminant $p$ in a definite rational quaternion algebra. The
algebra must ramify at a finite prime, which can only be $p$, and
the equality of the order and algebra discriminants gives maximality.
See [Voight, Chapter 22, especially (22.3.18) and Lemma 22.3.19](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_22)
and the discriminant criterion in Chapter 15.

Two Gross lattices are isometric exactly when the orders are conjugate.
Indeed one may change the sign of the isometry to preserve orientation.
On pure quaternions the dot product and the alternating volume form
determine multiplication. The extension fixing 1 is inner, and the parity
rule $(v+\epsilon)/2\in R$ for $\epsilon\equiv\operatorname{nrd}(v)\bmod2$
recovers the order. Thus the full genus has exactly $T_p\sim p/24$
classes. Proper and ordinary isometry give the same classes in odd rank.

## 2. The space and hypotheses in EMMV

EMMV, Section 3, uses positive definite integral forms in $n\ge3$
variables up to real rescaling and integral change of basis. Here $n=3$.
Within this genus equal determinants rule out any rescaling besides 1.
Across distinct primes $p,p'$ a similarity would give
$G'=cA^tGA$, $A\in\mathrm{GL}_3(\mathbb Z)$, $c>0$. Comparing a positive
diagonal entry gives $c\in\mathbb Q$, whereas $c^3=(p'/p)^2$, impossible
by valuations. This checks inequivalence **even in the space of shapes**.

In their notation the ambient group is $\mathrm{PGL}_3$ and the
acting group is $\operatorname{Spin}(V)=\mathrm{SL}_1(B)$, a simply
connected semisimple group. Its algebraic image is $\mathrm{SO}(V)$ acting on
$V$ by conjugation, with kernel $\mu_2$. The maximality used in
[EMMV, Theorem 1.5](https://arxiv.org/pdf/1503.05884#page=4) is over
the algebraic closure. In these dimensions the Lie algebra complement
of $\mathfrak{so}_3$ in $\mathfrak{sl}_3$ is the irreducible
five-dimensional representation of traceless symmetric matrices
($\mathrm{Sym}^4$ for the double cover $\mathrm{SL}_2$). Thus a proper
overgroup must normalize $\mathrm{SO}_3$. A normalizer preserves the
unique invariant quadratic form up to scale and is projectively in
$\mathrm{SO}_3$, since the dimension is odd. This is the setting of
EMMV, Sections 3.2–3.4. In particular their Lemma 3.3 makes the volume
tend to infinity as $T_p\to\infty$. No auxiliary splitting progression
is imposed. Their equation (3.2) evaluates the projected main term
as Haar measure for the finite-level invariant test functions.

## 3. The orbit measure and its weights

Here are the details when using the spin orbit in the proof of EMMV,
Theorem 3.1. Write $S=\mathrm{SL}_1(B)$ and
$K^1=\widehat R^\times\cap S(\mathbb A_f)$.
Let $s$ act on trace-zero quaternions by conjugation.
The natural map

$$
 S(\mathbb Q)\backslash S(\mathbb A_f)/K^1
 \ \longrightarrow\
 B^\times\backslash (B\otimes\mathbb A_f)^\times/\widehat R^\times
$$

is bijective. For surjectivity take a finite idele $b$ of $B$ and
choose $c>0$ rational with the same finite valuations as
$\operatorname{nrd}(b)$. By
[Hasse–Schilling, Voight, Main Theorem 14.7.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_14)
there is $\beta\in B^\times$ of norm $c$. Choose $u\in\widehat R^\times$
with norm $\operatorname{nrd}(b)/c$. At split places this uses the
determinant on $\mathrm{GL}_2(\mathbb Z_\ell)$. At $p$ lift a unit
with the required residue norm from the unramified quadratic extension,
then correct by a scalar since $1+p\mathbb Z_p$ consists of squares.
Now $\beta^{-1}bu^{-1}\in S(\mathbb A_f)$. For injectivity, if two norm-one
representatives differ by rational and integral unit factors, the norm
of the rational factor is a positive rational unit at all finite places,
hence 1. The integral factor then has norm 1 as well.

By [Deuring's correspondence, Voight, Corollary 42.3.7 and §42.3.8](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_42),
using right ideals, the right-hand side parametrizes **geometric
supersingular curves**. The left order of $B\cap s\widehat R$ is
$R_s=B\cap s\widehat R s^{-1}$ and its Gross lattice is
$V\cap s\widehat Xs^{-1}$. Thus the spin orbit projects onto all types,
as well as being contained in the genus. In the shape projection of
EMMV, one may take $g_G$ at infinity to be
$(G/(\det G)^{1/3})^{-1/2}$. The real metric on the finite-adelic lattice
is then $v\mapsto\|g_G^{-1}v\|^2$, exactly the original norm divided by
$(\det G)^{1/3}$.

In $S(\mathbb Q)\backslash S(\mathbb A)$ the fiber over $[s]$ is a
translate of $S(\mathbb R)\times K^1$ modulo a finite group of order
$|S(\mathbb Q)\cap sK^1s^{-1}|=|R_s^\times|$, since all units of
a definite rational quaternion order have norm 1. Its probability is
therefore proportional to $1/|\operatorname{Aut}(E_s)|$. This calculation
is made before projecting to the orthogonal group, so there is no
extra sign factor. Multiple geometric classes of the same type have
their weights **added**. This recovers the mass-weighted shape law,
independently of a choice of convention for counting classes in a genus.

By EMMV's orbit equidistribution the pushforwards converge to the
normalized Haar law on shapes. It suffices to use each fixed smooth
compactly supported test function pulled back to the adelic quotient,
so its Sobolev norm is independent of $p$. Smooth compact tests suffice
for weak convergence here by compact approximation and the fact that
the limit is a probability. As explained in [Typical pairs, Section 1](typical-pairs.md),
passing to uniform geometric sampling or to uniform sampling of types
changes the one-point law by $o(1)$ in total variation.

## 4. Normalization

A Gram determinant $4p^2$ gives covolume $2p$. Scaling lengths by
$(2p)^{-1/3}$ gives a unimodular lattice and scales squared norms by
$(2p)^{-2/3}$. The shortest length is a continuous function of shape
by the operator-norm bounds for a change of basis close to the identity.
Consequently $d_X/(2p)^{2/3}$ converges in law to the square of the
shortest length of a Haar-random unimodular ternary lattice. This step
uses neither a rate nor any regularity assumption on the boundary of
a set of minima. Moment bounds for first excesses require the separate
counting argument in [Typical pairs](typical-pairs.md).
