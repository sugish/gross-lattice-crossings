# The principal level needed for the Gross marking

The factor $s$ in the general principal level $8ks$ drops out for
statistics of the marked shape. The key is to follow one column
through the change of basis.

## 1. Statement

Let $k=\kappa s^2$ with $\kappa$ squarefree, $p$ prime, $p\nmid 2k$
and $\omega(k)\ge2$. Use the Haar probability $\mu$ on
$X=\mathrm{PGL}_2(\mathbb Q)\backslash\mathrm{PGL}_2(\mathbb A)$
and the probability $\nu_{p,k,g}$ on the
[translated torus of the order](layer-atoms.md#3-checking-the-orbit-against-the-arithmetic-labels).
The parameters of the [marking](layer-atoms.md#2-a-projectively-well-defined-marking)
and the principal level $Q$ used below are

| Content $g$ | Availability | Order $N$ | Square modulus $L$ | Column $v_g$ | $Q$ |
|---|---|---:|---:|---|---:|
| $1$ | always | $2k$ | $4k$ | $(0,1)^t$ | $4k$ |
| $4$ | $k$ odd, $kp\equiv3\bmod4$ | $k$ | $k$ | $(-1/2,1)^t$ | $2k$ |

**Proposition.** Let $\Phi$ be a smooth compactly supported function
of the marked frame, extended by zero outside the square condition
$E_g$. With the derivative norm and exponents of the
[moving-level estimate](poisson-level.md#1-result-and-external-input),
$$
  |\nu_{p,k,g}(\Phi)-\mu(\Phi)|
     \ll (\kappa p)^{-\delta}Q^{4\beta}\mathcal D_j(\Phi).       \tag{1}
$$
The constant is independent of the support. Thus $4k$ suffices
uniformly in both rows, including nonsquarefree $k$. This replaces
$8ks$ for these tests only. The general bound for an arbitrary
function of principal level $4k$ remains unchanged.

## 2. What the finite translation fixes

Represent an adelic frame by $(A_\infty,A_f)$, and choose an oriented
rational basis $\gamma$ of $\mathbb Q^2\cap A_f\widehat{\mathbb Z}^2$
so $F=\gamma^{-1}A_\infty$ has positive determinant. Put
$B=\gamma^{-1}A_f\in\mathrm{GL}_2(\widehat{\mathbb Z})$. The condition
$E_g$ is that $b^2\equiv-(\det B)^{-1}\bmod L$ has a unit solution.
The marked frame is
$$
  (F,[q]),\qquad [q]=U b Bv_g \pmod N,\qquad
  U=\{a\in(\mathbb Z/N)^\times:a^2\equiv1\bmod L\}.
$$
For $L=2N$, $N$ is even, so the square modulo $L$ is independent
of the lift modulo $N$. The orbit removes the root ambiguity.
A finite central unit rescales
$B$ and the inverse rescaling of $b$ cancels it. A basis change by
$V\in\mathrm{SL}_2(\mathbb Z)$ takes the frame to
$(V^{-1}F,V^{-1}[q])$. Indeed $T=(\det F)^{1/2}F^{-1}$ then changes
to $TV$, preserving the area-one lattice $T\mathbb Z^2$ and the marked
points $Tq/N$ modulo it. A real right translate by $r\in\mathrm{SL}_2(\mathbb R)$
changes $T$ to $r^{-1}T$. Signs of projective lifts are immaterial.

For the [change of frame](poisson-level.md#2-the-change-of-frame)
use the integral representative $C=P$ or $2P$ at finite places.
Explicitly
$$
 C_1=\begin{pmatrix}0&-2s\\1&0\end{pmatrix},\qquad
 C_4=\begin{pmatrix}0&-s\\2&1\end{pmatrix},\qquad
 \det C_g=2s,\qquad C_gv_g=-a_g e_1
$$
with $a_1=2s$, $a_4=s$. Write $C=C_g$. Take
$u\in\mathrm{GL}_2(\widehat{\mathbb Z})$ with $u\equiv I\bmod Q$.
Then $h=C^{-1}uC$ belongs to $\mathrm{GL}_2(\widehat{\mathbb Z})$,
since $2s\mid Q$ and $\det h=\det u$ is a unit. Furthermore
$$
 \det h\equiv1\bmod L,\qquad
 (h-I)v_g=-\frac{a_g}{2s}\operatorname{adj}(C)(u-I)e_1
              \equiv0\bmod N.                               \tag{2}
$$
In the first row the fraction is one. In the second it is $1/2$
and $Q=2k$. The marking in that row uses only the odd primes of
$k$, and integrality of $h$ at two still holds.

Under $A_f\mapsto A_fh$ the same $\gamma$ works, so $F$ is unchanged
and $B$ becomes $Bh$. By (2) the square test is unchanged, the same
$b$ works, and even the column for that choice is unchanged modulo
$N$. This proves invariance under $h$ on all of $X$. In particular
the argument preserves the allowed generators, including their
relative labels. For statistics with named labels, first average
over a uniform choice of origin in $[q]/\{\pm1\}$.

## 3. Minimality for this family of tests

In the translated coordinates, if the principal subgroup modulo $n\ge1$
fixes **every** such test, then $Q\mid n$. It suffices to separate
two marked shapes by a smooth compactly supported test. Start with
$A_f=B=\operatorname{diag}(-1,1)$, $\gamma=I$, $b=1$. Choose $T$
with the three entries of its symmetric Gram matrix linearly
independent over $\mathbb Q$ (normalize the area after choosing
them). Its only rational linear isometries in lattice coordinates
are $\pm I$, by comparing coefficients in the Gram identity.

If $\ell\mid L$ and $v_\ell(n)<v_\ell(L)$, choose a local unit $z$
equal to one modulo $\ell^{v_\ell(n)}$ but not modulo
$\ell^{v_\ell(L)}$. This works also at two since then $4\mid L$.
Use $u_\ell=\operatorname{diag}(1,z)$ and identity elsewhere.
Locally $h$ is $\operatorname{diag}(z,1)$ or
$\left(\begin{smallmatrix}z&(z-1)/2\\0&1\end{smallmatrix}\right)$
respectively. It fixes $v_g$, but either the square test fails or
the new root has square $z^{-1}\ne1$ at the required precision.
Its orbit differs since $Bv_g$ is primitive and membership in $U$
is determined modulo $N$. Thus $L\mid n$ is necessary.

For $g=4$, if $n$ is odd take $u_2=I+E_{12}$ and identity elsewhere.
Then $h_{12}=1/(2s)$ at two and $\det h=1$. The rational lattice
cut out by $Bh$ has covolume one but differs from $\mathbb Z^2$
by its completion at two. No rational isometry of the chosen form
can carry it back. This forces $2\mid n$ and proves minimality.

The restriction to marked tests matters. For $g=1$, $k=12$, $s=2$,
even $u=I+96E_{12}$ gives $h=I-24E_{21}$, which is not scalar
modulo $48$. Hence some general principal-level $48$ test changes
under $h$. The two points are distinct modulo that subgroup because
a rational projective left multiplier fixing the real frame is trivial.

## 4. Uniform estimate and growing moments

Set $d=\kappa p$, $D_\infty=\operatorname{diag}(1,\sqrt d)$ and
$R=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
By [the frame identity (2)](poisson-level.md#2-the-change-of-frame),
$\nu_{p,k,g}(\Phi)=\lambda_d(\Psi)$ where
$\Psi(x)=\Phi(x(C_f,R))$ and $\lambda_d$ is the standard torus
probability translated by $D_\infty$. The two choices of sign for
the image of $\sqrt{-d}$ differ by field conjugation and give the
same probability. Here $u C=C h$, so Section 2 proves principal
invariance of $\Psi$ modulo $Q$. Haar invariance gives
$\mu(\Psi)=\mu(\Phi)$ and the fixed rotation costs only
$\mathcal D_j(\Psi)\ll_j\mathcal D_j(\Phi)$.

Apply [Venkatesh, equations (7.1)–(7.2) and Theorem 7.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=55)
over $\mathbb Q$, of narrow class number one, with $d$ positive
squarefree. In [Section 2.10](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p05-p.pdf#page=25)
the starred seminorm is bounded by the pre-Sobolev expression for
the lift of trivial central character. The product of the largest
local principal subgroups fixing $\Psi$ contains the principal
subgroup modulo $Q$, of index at most $Q^4$ in
$\mathrm{GL}_2(\widehat{\mathbb Z})$. This proves (1) using that
theorem as stated. Its source omits the proof. No numerical value
of $\delta$ or GRH is used.

For example, consider the [second logarithmic term](poisson-subcritical.md#6-arithmetic-transfer).
Put $m=\omega(k)\to\infty$, $M=2^{m-1}$, and fix $\xi<1$.
Use the interval and weight hypotheses there, with
$1\le r\le(\log m+\xi\log\log m)/\log 2$. A height cutoff and
real convolution preserve the finite invariance just proved.
Smoothing the truncated factorial statistic at radius $M^{-1}$
costs $O_j(M^{r+j})$ in $\mathcal D_j$, independently of the cutoff,
by the [kernel bound](poisson-level.md#population-and-truncation).
After conditioning on $E_g$ the additional factor is $c_g\le4M$.
Since $k\ge m!$, the resulting comparison error for $k\le p^\eta$
is at most
$$
       k^{4\beta+1-\delta/\eta+o(1)} .
$$
Thus the [upper and lower comparisons](poisson-critical.md#8-gross-populations)
apply for $0<\eta<1/3$ and $\eta(4\beta+1)<\delta$. The first inequality
keeps the lower height cutoff $M^2$ inside the retained population.
The second saves a power of $k$, smaller than $e^{-Cm}$ for any fixed
$C>0$. One may take $\beta\ge1/2$ by increasing the exponent in the
pre-Sobolev bound. Then the general-level condition $\eta(6\beta)<\delta$
already suffices. This last observation uses the general exponent
$6\beta$ and makes no such deduction from $\eta(4\beta)<\delta$ alone.

The [finite replay](check_poisson_mark_level.py) checks 16,929 instances
at the stated levels and 578 witnesses at lower levels. It does not
test the equidistribution theorem.
