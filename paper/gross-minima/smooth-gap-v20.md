# Cancellation in the off-diagonal entry at factorable gaps

The [paired phase](reciprocal-v20.md) has a short period in the two
determinants. The determinant interval can be shorter than that period.
There is still cancellation if we vary the **entry** $u$ of one block
and the gap admits two suitable divisors. This is a paper estimate for
a portion of the [distinct-minor sum (8)](diagonal-v20.md#6-what-remains).

## Statement

Fix $1/2<\beta<1$ and put
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad
 N=R^3h,\quad K=R/h.
$$
Use the local radius $R$ of the diagonal note. Fix the positive diagonal
halves $A,B$ with $2A,2B=R+O(H)$. In this note $B$ is a diagonal half.
For $u$ in an interval $J\subset[-cU,cU]$ with $c$ fixed let
$$
 C(u)=\begin{pmatrix}2A&u\\u&2B\end{pmatrix},\quad
 D(u)=4AB-u^2,\quad M(u)=Bx^2-uxy+Ay^2.
$$
The integers $x,y$ are fixed while $u$ varies. Fix $E\asymp R^2$ odd
and positive, and $L\in\mathbb Z$. Write $e(t)=\exp(2\pi i t)$,
$e_k(t)=e(t/k)$ and $\chi_k$ for the Jacobi symbol at odd modulus $k$.

Let $k\asymp K$ be odd with $(k,ABE)=1$. Suppose
$$
 k=rsq,\quad r,s,q\ \text{pairwise coprime},\quad q\ \text{squarefree},
 \qquad r,s\le U\le q.
$$
For every integer $\lambda$ set
$$
 F(u)=\chi_k(D(u))\,e_k\!\left(\lambda
   (E M(u)\overline{D(u)}+L D(u)\overline E)\right)
$$
on $(D(u),k)=1$ and set $F(u)=0$ otherwise. Bars inside modular phases
are inverses. Write $\|W\|_{\rm BV}=\sup_J|W|+\operatorname{Var}_J W$.
Then, also on any specified odd residue class modulo four,
$$
 \left|\sum_{\substack{u\in J\cap\mathbb Z,\ u\ {\rm odd}\\
             (A,u)=1,\ (D(u),E)=1}} W(u)F(u)\right|
 \ \lesssim\ U\|W\|_{\rm BV}\,\mathcal B,\qquad
 \mathcal B=\left(\frac rU\right)^{1/2}
       +\left(\frac{s+\sqrt q}{U}\right)^{1/4}.
 \tag{1}
$$
Here $\lesssim$ permits $R^{o(1)}$. Neither $D(u)$ nor $E$ needs to
be squarefree. In particular, when $r,s\asymp K^{1/4}$ and
$q\asymp K^{1/2}$ we have
$\mathcal B\ll R^{-3(1-\beta)/16}$. Indeed
$K^{1/4}/U\asymp R^{-3(1-\beta)/4}$ and $U/K^{1/2}\to0$.

For example, fix $0<2\delta<\min(\beta-1/2,1-\beta)$. Every odd
squarefree $k\asymp K$ with $(k,ABE)=1$ and all prime factors at most
$R^\delta$ has such a splitting up to a controlled loss. Multiply
unused primes until reaching $K^{1/4}$, twice. This gives
$K^{1/4}\le r,s\le R^\delta K^{1/4}$ and
$K^{1/2}R^{-2\delta}\ll q\ll K^{1/2}$, so (1) saves at least
$R^{3(1-\beta)/16-\delta/4-o(1)}$ over the length bound. The estimate
is uniform in $k$ and can be summed absolutely over this family.

## Two differences

By partial summation it suffices to take $W=1$ on arbitrary subintervals.
Expand the two coprimality conditions by Möbius inversion with divisors
$a\mid A$ and $b\mid E$. Only squarefree $b$ occur, so
$u^2\equiv4AB\bmod b$ has at most $2^{\omega(b)}$ solutions by the
Chinese remainder theorem. Intersect each class with $a\mid u$ and
the parity condition. This gives at most $R^{o(1)}$ progressions in
total, each of step $P$ prime to $k$. Write $u=u_0+Pn$, with $n$
in an interval $I$ of at most $O(U)$ integers. We use $U$ as an upper
bound even for the shortest progressions.

By the Chinese remainder theorem $F(u_0+Pn)=f_r(n)f_s(n)f_q(n)$,
where each $f_d$ is periodic modulo $d$ and bounded by one. The additive
coefficient at $d$ is multiplied by the inverse of $k/d$ modulo $d$.
Put $\Delta_a f(n)=f(n+a)\overline{f(n)}$. For the sum $S$ over $I$,
group by $n\bmod r$ and use Cauchy–Schwarz to remove $f_r$. Expand the
remaining squares. Do the same modulo $s$ on each correlation, removing
$\Delta_{\ell r} f_s$. This gives
$$
 |S|^2\ll r\left(U+\sum_{1\le\ell\ll U/r}|S_\ell|\right),\qquad
 |S_\ell|^2\ll s\left(U+\sum_{1\le m\ll U/s}|T_{\ell,m}|\right),
$$
where $S_\ell$ sums $\Delta_{\ell r}(f_s f_q)$ and $T_{\ell,m}$ sums
$\Delta_{ms}\Delta_{\ell r} f_q$. The intervals are intersections of
$I$ with the necessary translates. This is the residue-class form of the
[arithmetic A-process of Wu and Xi, Lemma 3.1](https://arxiv.org/pdf/1603.07060v5#page=16).

We claim, uniformly in these intervals,
$$
 |T_{\ell,m}|\lesssim \sqrt q\,\sqrt{(q,\ell m)}. \tag{2}
$$
At each $p\mid q$ with $p\nmid\ell m$, use the change of variable
$X=u_0+Pn\bmod p$. The two shifts $a=P\ell r$, $b=Pms$ are nonzero
modulo $p$. In every complete Fourier coefficient the quadratic character
has argument
$$
 f(X)=\prod_{t\in(0,a,b,a+b)}(4AB-(X+t)^2),
$$
with repetitions retained. This polynomial is not a square even over
$\overline{\mathbb F}_p$. Indeed the shifts of odd multiplicity form a
nonempty set $V$ of even size. If $a+b\ne0$ then zero occurs just once,
and if $a+b=0$ then $a$ and $b$ are distinct and occur once each.
For $\rho^2=4AB$, the roots of odd multiplicity are the symmetric
difference of $\rho-V$ and $-\rho-V$. Equality of those sets would
make $V$ invariant under translation by $2\rho\ne0$. This is impossible
if $2\rho\notin\mathbb F_p$, and otherwise would force $V=\mathbb F_p$,
of odd size.

The additive phase is a rational function obtained from a signed second
difference of $EM/D+LD/E$ times a scalar and a linear Fourier twist.
Its finite poles are at most simple, since each shifted $D$ has simple
roots. Its polynomial part has degree at most one since the second
difference of $D$ is constant. Hence if nonconstant it has a pole of
order one, so cannot equal $v^p-v$ over the algebraic closure.
[Fu and Wan, Theorem 4.6](https://arxiv.org/pdf/1303.3650v3#page=16),
with extension degree one and bounded degrees, gives $O(\sqrt p)$.
For a constant additive phase the same bound follows from
[their Theorem 4.5](https://arxiv.org/pdf/1303.3650v3#page=15) applied
to $f$. The zeros of $f$ are excluded in both applications, exactly
as required by the zero extension of the summand.

At $p\mid(q,\ell m)$ use the trivial bound $p$. The complete Fourier
coefficients modulo $q$ therefore have size at most
$O(1)^{\omega(q)}\sqrt{q(q,\ell m)}$. Completing an interval of length
$O(U)=O(q)$ costs $O(\log(2q))$ by the geometric-series bound on the
normalized Fourier coefficients of its indicator, which proves (2).
For $X,Y\ge1$,
$$
 \sum_{\ell\le X,\,m\le Y}\sqrt{(q,\ell m)}
 \le\left(\sum_{\ell\le X}\sqrt{(q,\ell)}\right)
      \left(\sum_{m\le Y}\sqrt{(q,m)}\right)
 \le XY\left(\sum_{d\mid q}d^{-1/2}\right)^2.
$$
Consequently $\sum_\ell |S_\ell|^2\lesssim (U/r)U(s+\sqrt q)$.
One final Cauchy–Schwarz inequality in $\ell$ proves (1).

## The actual full-denominator weights

Take a second block $C'$ of the same shape with entries $2A',2B',u'$,
$u'$ odd, $(A',u')=1$, determinant $E$, and half norm $L$ at the
second dual index $w'$. Put $w=(x,y)^t$. In the
[spacing identity (5)](diagonal-v20.md#4-an-exact-spacing-identity)
take the signed gap $g=\pm k$ with $k\asymp K$, so
$jE-j'D\equiv g\bmod DE$ for the two frequencies. For coprime $D,E$
and $(g,DE)=1$ this specifies one pair of units. The integer centre
$n_0=O(R^3)$ gives the phase $e(n_0g/(DE))$. The triangular weight
is $(1-8Nk/(DE))_+$.

There are two conventions. Use $b=1$ for the unrestricted vector sum
of the [paired phase](reciprocal-v20.md), and $b=2$ for the parity class
$v\equiv\epsilon\bmod 2$ of the [Haar box](return-haar-v19.md#1-a-box-count).
In the first convention take $\epsilon=0$. With $a=2A$ and
$s_C(v)=av_2-uv_1$, the linear Poisson step at residue $t\bmod D$
produces frequencies
$$
 Dm+bt(-u,a)^t=(\operatorname{adj}C)w,\qquad m\in\mathbb Z^2.
$$
Indeed the left side lies in the adjugate lattice, and conversely
each $w$ determines a unique $t\bmod D$ by $s_C(w)\equiv bat\bmod D$.
The second coordinate suffices since $a$ is a unit modulo $D$ and
$a(\operatorname{adj}C\,w)_1+u(\operatorname{adj}C\,w)_2=Dx$.
The Poisson factor is
$$
 \frac{U^2}{b^2 D} e(m\cdot\epsilon/b)
 \widehat\phi\left(\frac{U(\operatorname{adj}C)w}{bD}\right).
$$
For $b=2$, $m\equiv(\operatorname{adj}C)w\bmod2$ is constant for odd
$u$. Completing the square in the full Gauss sum at $j$ gives
$$
 D^{-1/2}\epsilon_D\,\chi_D(2ja)
    e_D(-M\overline{b^2j}),
 \qquad \epsilon_D=i.
$$
Here $a(2M)=s_C(w)^2+Dx^2$ and $D\equiv3\bmod4$.
The ordinary odd-modulus quadratic Gauss formula includes repeated
prime factors. At $p^\nu$ with $\nu\ge2$ the unnormalized quadratic
sum at a unit is $p$ times the one at $p^{\nu-2}$, by first summing
the last digit. Together with the prime Gauss formula, the Chinese
remainder theorem and quadratic reciprocity this gives the stated phase.

In the product with the conjugated second factor the Gauss roots cancel
and the symbols give $\chi_{DE}(g)=\chi_k(DE)$, as in the paired phase.
In detail $\chi_D(A)=1$ since each odd prime $\ell\mid A$ has
$(D/\ell)=(-1/\ell)$ and $D\equiv3\bmod4$, and $D\equiv7\bmod8$
if $A$ is even. Apply the same argument to the other block and use
$\chi_D(E)\chi_E(-D)=1$. Combining the additive factors gives
$e_{DE}(-(ME^2+LD^2)\overline{b^2g})$. By additive reciprocity it equals
$$
 e_{b^2k}\left(\operatorname{sgn}(g)
       (EM\overline D+LD\overline E)\right)
 e\left(-\frac{ME/D+LD/E}{b^2g}\right).
$$
Splitting off the modulus $b^2$ leaves exactly $F(u)$ up to a constant
on $u\bmod4$, with $\lambda=\operatorname{sgn}(g)\overline{b^2}\bmod k$.
This explains why the parity choice does not change (1).

For clarity the full real phase has argument
$$
 \Theta(u)=\frac{n_0g}{DE}-\frac{ME/D+LD/E}{b^2g}.
$$
Write $X=\sqrt h\,|w|$ and $X'=\sqrt h\,|w'|$. On $J$ we have
$U|\partial_u D|/D\ll h$, $|M|\ll K X^2$,
$U|\partial_u M|\ll K\sqrt h\,X^2$ and $|L|\ll K(X')^2$.
Since $|n_0g/(DE)|\ll h^{-1}$, these imply
$$
 U|\partial_u\Theta|\ll 1+\sqrt h\, X^2+h(X')^2.
$$
The triangular weight has bounded variation, including at its cutoff.
The first Fourier argument has length comparable to $X$ and its
derivative times $U$ is $O(\sqrt h\,X)$, using the eigenvalue bounds
for $C$. The same Schwartz decay applies at $X'$ for the fixed block.
Allow also a fixed smooth factor of $u/U$. Thus all factors outside
$F(u)$, including both Poisson and Gauss normalizations, together have
BV norm
$$
 \ll_{J_0,\phi} \frac{h^2}{R^2}
           (1+X)^{-J_0}(1+X')^{-J_0}
$$
for every fixed $J_0>0$, with a constant depending on $J_0$ and the
fixed tests. Polynomial losses from differentiating the phase are
absorbed by taking higher Schwartz seminorms.

Summing (1) over $w,w'$ costs $O(h^{-2})$ for $J_0>2$. For fixed
$A,B,C'$ and one admissible signed gap, the resulting sum over $u$
is therefore $\lesssim U\mathcal B/R^2$.

## Scope

This gain is relative to summing the absolute values of the individual
dual terms. For example with $T=H^2U$, summing over all choices of
diagonal entries and second block and using $O(K)$ gaps gives at best
$\lesssim T^2 K\max\mathcal B/R^2$ by this argument. After division
by $(Th)^2$ this is $\lesssim R^{-1+3\beta}\max\mathcal B$, which
does not give the required saving in the stated range. There is no
claim of a stronger return exponent. The argument also leaves aside
unfactorable or much smaller gaps, shared determinant factors, proper
divisors as denominators, and primitive blocks outside the specified
coprimality conditions. No extra roughness or squarefree sieve on the
moving determinant is included.
