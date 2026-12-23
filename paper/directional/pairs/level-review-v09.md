# What the moving-level comparison needs

The [short proof](poisson-level.md#1-result-and-external-input) correctly uses
a **stated external estimate**. The following check separates the citation,
a way of weakening the required support uniformity, and a conditional shortcut
through the [spectral audit](poisson-spectrum.md). None supplies a Lean proof
of equidistribution.

## 1. Which measure and which norm?

[Venkatesh, §7.1, (7.1)–(7.2), Theorem 7.1](https://arxiv.org/pdf/math/0506224#page=47)
takes a totally real base of narrow class number one, a totally positive
squarefree parameter, and the full torus probability translated at infinity.
Here the base is $\mathbb Q$, the parameter is $d=\kappa p$ for
$k=\kappa s^2$ and $p\nmid 2k$, and the field is $\mathbb Q(\sqrt{-d})$.
The square test, class selection and height cut must come later. No splitting
hypothesis from §7.2 enters.

Under the [change of frame](poisson-level.md#2-the-change-of-frame),
the order, possibly nonmaximal, changes the **test** by a finite translation
and a fixed real rotation. Applying the theorem to $kp$ as a squarefree
parameter would fail when $s>1$. Principal level $Q=8ks$ suffices after
translation for general tests of original level $4k$. For the
[marked tests](poisson-mark-level.md#2-what-the-finite-translation-fixes)
one can use $Q=4k$ in content one and $2k$ in admissible content four.
[Venkatesh, §2.10, pp. 1012–1013](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=25)
uses principal stabilizers in the starred norm. For the central-trivial lift
the pre-norm costs at most $Q^{4\beta}\mathcal D_j$, up to a fixed rotation
constant. Its sup norms carry no support factor. No coprimality of $Q$ and
$d$ is required.

The [published theorem, p. 1042](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=55)
omits the proof. [Clozel–Ullmo, §§6.6, 7.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F368B019114E7D9BC723997F6A4979E8/S0010437X0500148Xa.pdf/div-class-title-equidistribution-de-mesures-algebriques-div.pdf#page=43)
fix the level and later the ramification in the continuous spectrum.
Their estimates as printed leave the dependence on the varying level to prove.

| Other result checked | Obstruction to direct substitution |
| --- | --- |
| [ELMV, Theorem 4.6, pp. 833–834](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19) | The quantitative remark has a test-dependent constant for an irreducible infinite-dimensional constituent. Determinant characters require separate treatment. |
| [Liu–Masri–Young, §§1, 7](https://arxiv.org/pdf/1206.3208#page=2) | Varying split prime level on $Y_0(q)$ does not retain the generator data at ramified principal level. |
| [Humphries, Theorem 1.17 and footnote 1](https://arxiv.org/pdf/2512.15664#page=5) | The extension to $\Gamma_0(q)$ fixes $q$. |
| [Di–Wang–Yang, Theorem 1.1](https://arxiv.org/pdf/2612.11052#page=3) | Weak convergence for growing torsion requires two fixed split places with bounded conductor and torsion valuations there. It gives no such power bound for moving tests. |

## 2. A polynomial height loss would suffice

**Lemma.** Write $\lambda_d$ for the translated torus probability of
Theorem 7.1 and $\mu$ for Haar probability on the ambient quotient.
Let $Y$ denote inverse squared shortest length at unit area.
Suppose for every $H\ge4$ and all smooth
level-$Q$ tests supported on $Y\le H$ that
$|(\lambda_d-\mu)f|\le C E H^b\mathcal D_j(f)$, where $b\ge0$,
$E=E(d,Q)>0$ and $C$ is independent of $H,d,Q,f$. Then for arbitrary smooth
bounded level-$Q$ tests with bounded derivatives through order $j$,
$$
 |(\lambda_d-\mu)f|\ll_{C,b,j} E^{1/(1+b)}\mathcal D_j(f).
$$

**Proof.** Use the [fixed-radius smoothing](poisson-level.md#population-and-truncation)
of $1_{Y\le H/2}$ to obtain $1_{Y\le H/4}\le u_H\le 1_{Y\le H}$
with $\mathcal D_j(u_H)\ll_j 1$ at level one. Hyperbolic area gives
$\mu(1-u_H)\ll H^{-1}$. Both measures are probabilities, so applying
the hypothesis to $u_H$ gives $\lambda_d(1-u_H)\ll H^{-1}+EH^b$.
Apply it also to $u_H f$, using $\mathcal D_j(u_Hf)\ll_j\mathcal D_j(f)$
by the product rule, and bound both tails by positivity.
Take $H=\max(4,E^{-1/(1+b)})$ for $E\le1$ and use the trivial bound otherwise.

Thus $E=d^{-a}Q^c$ still gives a power saving for $Q=d^{o(1)}$ when
$a>0$ and $c$ is fixed. Apply the lemma before translating the test back
or conditioning. For growing moments one must use the **reduced**
exponents in the [additional size constraint](poisson-fiber-law.md#6-moving-gross-planes).
For $Q\le4k$, $c\ge0$ and $k\le p^\eta$ with $0<\eta<1/3$, the
cost including $k^{1+o(1)}$ from the moment comparison is at most
$k^{1+(c-a/\eta)/(1+b)+o(1)}$ up to a constant. Thus $\eta(c+1+b)<a$
suffices here.

## 3. A single subconvexity input for both spectra

Assume the probability-normalized bounds (P), the character calculation,
and spectral summation of [the audit, §§2–4 and 6](poisson-spectrum.md)
for smooth compactly supported tests.
Write $D=|\operatorname{disc}\mathbb Q(\sqrt{-d})|$, $q=4k$ and $T=2+|t|$.
Use a common saving $0<\sigma<1/4$ in
[Michel–Venkatesh, Theorem 1.1](https://arxiv.org/pdf/0903.3591#page=2)
over $\mathbb Q$. For a cusp representation $\pi$ with principal invariants
at $q$, the same vector works at level $\operatorname{lcm}(q,D)$ in
the twist by the quadratic field character $\chi$. Indeed the determinant
of every principal lift at that level lies in the local kernel of $\chi$
at every finite prime. Here principal lifts are integral invertible
matrices congruent to the identity modulo the local part of the level.
An extra scalar unit contributes a square to the determinant and has
no effect on the quadratic character. By
[Miyauchi–Yamauchi, Theorems 1.1–1.2](https://arxiv.org/pdf/2107.08130#page=2),
the analytic conductors of $\pi,\pi\otimes\chi$ are
$\ll(qT)^2,(qDT)^2$ respectively. For $\xi,\xi\chi$ at height $t$ the
corresponding bounds are $O(qT),O(qDT)$. These are upper bounds even with
common ramification.

In (P) the cusp product is therefore bounded by
$(qT)^{1-4\sigma}D^{1/2-2\sigma}$ up to a constant. The *squared*
character product has the same bound. The factor $D^{-1/2}$ in (P) gives
$$
 |W|\ll_\epsilon(qDT)^\epsilon(qT)^{1/2-2\sigma}D^{-\sigma}
$$
in both cases. For $V$ the index of the original finite stabilizer used
in the audit, its §6 summation now gives
$$
 |(\nu_{p,k,g}-\mu)\Phi|
 \ll_\epsilon(qD)^\epsilon(V^{1/2}+q)q^{1/2-2\sigma}D^{-\sigma}
 \mathcal D_j(\Phi)
$$
for a fixed sufficiently large $j$. Real rotation averaging is harmless
since both measures are invariant under these rotations. The result costs
$q^{2-2\sigma}$ before epsilon losses at principal level, or
$q^{3/2-2\sigma}$ with the marking stabilizer of §7. This bypasses the
specific numerical subconvexity exponents in §§5 and 9. It still needs
the local period estimates and spectral summation.

**Formalization boundary.** The [compact Haar calculation](../../../lean/GrossCrossings/Directional/SignFiberHaarPair.lean)
concerns horizontal variables. A complete transfer still needs the identification
of the Gross population with the conditional torus packet and a uniform
smooth-test estimate on the adelic quotient, followed by smoothing and
retention for the actual statistics. The [finite replay](check_poisson_mark_level.py)
checks congruences only.

## 4. Checking the two period denominators

For individual decomposable cusp vectors use
[Wu, Theorem 2.2 and (2.2)–(2.3)](https://arxiv.org/pdf/1604.01902#page=7)
when the local toric functionals exist. Otherwise the period vanishes.
Divide the squared period by the **square** of the torus mass in (2.2).
The adjoint denominator depends on the underlying representation, so
[Hoffstein–Lockhart, Theorem 0.2 and the sentence following it](https://www.math.columbia.edu/~goldfeld/CoeffMaassForms.pdf#page=5)
applies to the primitive Maaß form even for an old vector. Allow an
ineffective constant.

For the continuous spectrum use [Wu, Proposition 2.23](https://arxiv.org/pdf/1604.01902#page=23)
on a decomposable flat section through the translated vector at each
parameter. Use inverse inducing characters, as explained in
[Blomer–Brumley–Khayutin, Lemma 10.5, footnote 5](https://arxiv.org/pdf/2212.06280#page=47).
Their Lemmas 10.3 and 10.5 treat $K_0(N)$ vectors, so they cannot
directly supply (P) for arbitrary principal invariants. For an independent
check of the unfolding and volume in different conventions see
[ELMV, Lemmas 10.4–10.5](https://arxiv.org/pdf/0708.1113#page=41).

**Reciprocal estimate.** For any Dirichlet character $\rho$ modulo $q$
and real $v$,
$$
 |1/L(1+iv,\rho)|\ll_\epsilon (q(2+|v|))^\epsilon ,
$$
with the reciprocal interpreted as zero at a pole. This treats the
denominator with $\rho=\xi^2$, $v=2t$. For primitive characters compare
also [Thorner, Theorem 1.1 and its remark, preprint](https://arxiv.org/pdf/2608.12257#page=2)
in degree one. Here is a direct proof using only the classical
[Siegel lower bound for quadratic characters, Theorem 1](https://arxiv.org/pdf/2202.00635#page=1)
as the deep input.

First take $\rho$ primitive, $X=q(2+|v|)$, $0<\epsilon<1$ and
$h=X^{-\epsilon}$. For nonprincipal $\rho$, on $1\le a\le 2$,
$L(a+iv,\rho)\ll\log X$ and $L'(a+iv,\rho)\ll\log^2 X$.
Indeed truncate at $\lceil X\rceil$ and use partial sums bounded by $q$
in the tail, also with a logarithmic weight. This works for
nonprincipal imprimitive characters as well. For $\zeta$ the same
estimates hold with additional terms $O(1/|v|)$ and
$O(\log X/|v|+1/|v|^2)$ for $v\ne0$, by subtracting the integral
tail $A^{1-a-iv}/(a+iv-1)$ at $A=\lceil X\rceil$.

At $a=1+h$, expanding Euler logarithms and using
$3+4\cos y+\cos(2y)\ge0$ gives
$$
 1\le\zeta(a)^3 |L(a+iv,\rho)|^4 |L(a+2iv,\rho^2)|.
$$
If $\rho^2$ is nonprincipal or $|v|\ge X^{-\epsilon/2}$, the last
factor is $O(X^{\epsilon/2}\log^2 X)$. Indeed a principal character
adds at most $\prod_{\ell\mid q}(1+1/\ell)\le 1+\log q$ to the zeta
bound as a multiplier. Hence
$|L(a+iv,\rho)|\gg X^{-7\epsilon/8}(\log X)^{-1/2}$.
For nonprincipal $\rho$, moving to $1+iv$ costs
$O(X^{-\epsilon}\log^2 X)$, smaller for large $X$.
In the remaining quadratic case use $L(1,\rho)\gg_\epsilon q^{-\epsilon/4}$
and move vertically at cost $O(X^{-\epsilon/2}\log^2 X)$.
For the primitive principal character use the same horizontal argument
at $|v|\ge1$. Bounded $X$ follows by compactness. In fact a zero at
$1+iv$ would contradict the Euler inequality as $h\downarrow0$ whenever
the last factor stays bounded, and at $v=0$ in the remaining cases
one has Siegel's bound or the zeta pole.

Finally passing from the primitive inducer to modulus $q$ costs at most
$\prod_{\ell\mid q}(1-1/\ell)^{-1}\le\zeta(2)(1+\log q)$.
Apply the primitive estimate with $\epsilon/2$ to absorb this cost.

**What remains.** This proves the reciprocal estimate on paper. To
deduce (P) from the period identities one must still control the local
product on the translated vectors, including the split primes dividing
the principal level. See [the local argument and the separate Eisenstein
unfolding in §§4 and 8](poisson-spectrum.md). The spectral expansion
([Wu, Theorem 1.3 and Lemma 3.24](https://arxiv.org/pdf/1609.08742#page=3))
allows compactly supported smooth tests. The uniform count and weighted
summation in §6 of that audit remain separate steps.
