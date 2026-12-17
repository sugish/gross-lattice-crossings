# Which rounding widths give the geometric limit?

Keep the [prime rows](cross-quartic.md) with $\kappa=.24$,
$X=2P$, $R=P^{1/8}$, $H=R^{1.999}$ and the two fixed input profiles.
Replace only the rounding condition by
$$
 \|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le\omega,\qquad
 R^{-.001}\le\omega\le 1/10.
$$
Use this same width in each row and recompute $M_r,\mathcal M$
and all normalized weights. A single positive-weight prime input
on each of an unbounded sequence of blocks with $\omega\to0$ implies
$$
       \liminf_{p\ {\rm prime}}\frac{Cp^{3/4}-U(p)}{\sqrt p}=D_0.
$$
One may also first fix each of a sequence of widths tending to zero
and obtain arbitrarily large successful blocks for each fixed width.
Choose one success at each width with $P$ increasing to infinity.

## 1. The geometric step

Use the [two-plane criterion, §§1–2](unequal-secondary-sieve.md#1-a-criterion-using-two-varying-parameters)
at the **prime input** $p=N=3q^2+4q(j-l)-4j^2$.
Set $k=r^2$, $W=k-1$, $b=(4k-1)/3$, $d=4q=4kb-W^2$,
$m=4j$, $D=4l$, $u=d/2-m$, $e=d-D$. Then $m,D=O(H)=o(k)$
and $\operatorname{dist}(m/r,D-1+2\mathbb Z)\le2\omega$.
The plane entries $(d,u,e)$ in $Y$ have completion label $(0,0)$.
Those in $X$ are $(d,ru,ke)$ with label $(rA,W)$, choosing $A$ even
and $A\equiv(r+1)/2+m\bmod r$. Indeed $4\mid d,e$, $2\mid u$,
$W^2+d=4kb$, and $AW\equiv u\bmod 2r$ by parity and reduction
modulo $r$. These give the same rational algebra and maximal orders
as in the criterion, with distinct minima $d>e$.

The exterior threshold $L$ there satisfies
$$
 L=kd+b(m-D)-bm^2/d-d\epsilon(1-\epsilon),\qquad
 \epsilon=\tfrac12\operatorname{dist}((m-mW/d)/r,D-1+2\mathbb Z)
                   \le\omega+O(1/r).
$$
The proof for the [narrower box](strip-balanced.md#3-transfer-to-primes-and-to-lattices)
uses $L\ge ke$, which need not follow for wider arcs. Here
$h_X\ge\min(ke,L)$ suffices. Below both thresholds every primitive
vector in $X$ is in the plane with basis $v,rw$ and stays primitive
in the plane of $Y$ with basis $v,w$. Loss of primitivity would
force divisibility by the prime $r$ in $Y$, costing at least $ke$.
Hence no exclusions at the shell $ke$ are needed. By the expansion
$Cp^{3/4}-D_0\sqrt p=kd+k(m-D)+O(k)$ and $\sqrt p\asymp k^2$,
$$
        \frac{Cp^{3/4}-U(p)}{\sqrt p}
             \le D_0+O(\omega+R^{-.001}).
$$
The reverse liminf inequality is the [geometric bound](unequal-sharp.md).

## 2. Uniformity of the prime test

The period mean is $2\omega+O(1/r)$ and
$M_r=2\omega H^2+O(H^2/r+rH)$. In
[maximal Type I](strip-typei-nonzero.md#2-smoothing-only-the-rounding-test)
retain the original smoothing radius $\zeta=R^{-.001-\varepsilon/2}$.
The two moving endpoints cost $O(H^2(\zeta+1/r)+rH)$, still saving
a power relative to $M_r$. The constant Fourier coefficient is
$2\omega$. The nonconstant coefficients retain the same
$O(\log R)$ absolute sum and negligible tail beyond
$R^{.001+\varepsilon}$, so all required harmonic bounds and the
level $X^{.376}$ are unchanged. The same argument applies to the
[two smooth envelopes](cross-bdh.md#1-keeping-the-square-before-the-last-cauchy-inequality).

Thus the [direct lower sieve](cross-cm-rough.md) holds uniformly.
Its repeated-factor estimates use only the lower bounds for
$M_r,\mathcal M$, disjoint windows and the individual modulus
error. In [that error](high-count.md) the interval Fourier norm
and boundedness are uniform in $\omega$. In the
[positive pair test](cross-rough-sieve.md#a-test-with-four-pairwise-coprime-integers)
keep the labels $n=p_{\rm lab}v$, $p_{\rm lab}$ prime,
$1<v\le X^{.924}$ with least prime factor at least $X^{.075}$,
and $(n,q(r))=1$. Then $p_{\rm lab}>X^{.076}/2>X^{.075}$ eventually.
The bad-pair deletion still costs $P^{-.001+o(1)}$ since all rows
have comparable masses and every prime factor of a row modulus
exceeds $P^{.03}$. These labels refer to composite inputs. Only
the excluded column $v=1$ gives the primes used in Section 1.

For example, an upper bound $14.93^2+o(1)$ for the normalized
good-pair sum would suffice, because the [rational lower sum](cross-cm-rough.md#2-verifying-the-constant)
is above $14.9305$. Cauchy would give $d_1\ge .0005-o(1)$.
This upper bound is open. An estimate $O(1/\omega)$ alone does
not supply a strict margin below the squared sieve constant.

## 3. An explicit conditional implication

Here is a version using finite tolerances. Let $G$ denote the
normalized good-pair sum in [the fixed-width estimate](cross-limit-sift.md#4-coprime-selections-in-many-bins-simultaneously).
For each fixed $0<\omega\le.1$, eventually
$$
 d_1+\sum_i x_i\ge14.93045,\qquad
 N\sum_i x_i^2-G\le.00005 .
$$
Consequently, at any such block,
$$
       G\le222.905\quad\Longrightarrow\quad
       d_1\ge14.93045-\sqrt{222.90505}>.0004 .
$$
In particular $14.93^2=222.9049$ leaves room for an $o(1)$
error in the proposed upper bound. The known bound $G\le K/\omega$
does not imply the required inequality for arbitrarily small widths.

[CrossWidth.lean](../../../lean/GrossCrossings/Directional/CrossWidth.lean)
checks the finite margins, the lower bound in (3) of the fixed-width
estimate and the number of heavy bins. Its `prime_liminf` uses the
filter of natural primes tending to infinity. In this application
$f(p)=(Cp^{3/4}-U(p))/\sqrt p$. The geometric lower bound also
gives eventual boundedness below. For each fixed width enlarge the
scale cutoff so that $R^{-.001}\le\omega$ and absorb that error
into a fixed multiple of $\omega$. These geometric and analytic
inputs are hypotheses in Lean. The open hypothesis `remaining`
requires arbitrarily small fixed widths each admitting arbitrarily
large blocks with $G\le222.905$. It does not require a common
starting scale for all widths.
