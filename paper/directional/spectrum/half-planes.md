# Moving prime counts from a fixed zero-free half-plane

The [moving windows](windows.md) have two scales. A common bound on
the real parts of zeros gives the first asymptotic for all large $X$
and determines how far the second asymptotic follows from this method.

## Hypothesis and conclusions

Fix $1/2\le\theta<1$. Assume that $\zeta(s)$ and every primitive
quadratic Dirichlet $L(s,\chi)$ have no zeros in $\Re s>\theta$.
Zeros on the boundary are allowed. In fact, for the quadratic characters
it suffices to impose this condition on conductors dividing one of the
moduli $q_j$ in [the first window](windows.md#long-intervals-with-a-uniform-prime-number-theorem).
No complex characters are needed.

Write $Z_p=B(p)/p$, and take the [open formula](windows.md#moving-the-cutoff-between-integers)
$F(u)=2^{-9-N_u}(1+2^{-M_u})$ with inclusive prime cutoffs.
For fixed $C>0$ put

$$
 L=\log X,\qquad \ell=\log L,\qquad Y=X^{1-1/\sqrt\ell},
 \qquad u(y)=\frac{\log y}{6C},\qquad v(y)=u(y)\log\log y,
 \qquad \kappa=\frac{17\log2}{24C}.

$$

**First scale.** For $A_C(X)$ counting primes $p\le X$ with
$(Z_p-1/6)\log p<C$, equation (1) of [the window proof](windows.md)
holds as $X\to\infty$ without restricting to a subsequence. In particular,

$$
 A_C(X)\sim\int_Y^X F(u(y))\frac{dy}{\log y},
 \qquad
 \lim_{X\to\infty}\frac{\log(X/A_C(X))\log\log X}{\log X}=\kappa .

$$

**Second scale.** For $D_C(X)$ counting primes $X<p\le 2X$ with
$(Z_p-1/6)\log p\log\log p<C$, the analogue of equation (3) is

$$
 D_C(X)=J_C(X)+O_{C,\theta}(X^\theta\log^4 X),
 \qquad
 J_C(X)=\int_X^{2X} F(v(y))\frac{dy}{\log y}.
 \tag{H}

$$

This is a relative asymptotic for

$$
 C\ge C_*(\theta)=\frac{17\log2}{24(1-\theta)}.

$$

For $C>C_*(\theta)$ it gives $D_C(X)=X^{1-\kappa+o(1)}$.
At equality it gives

$$
 D_C(X)=X^\theta
 \exp\left[(1-\theta+o(1))\frac{L\log\ell}{\ell}\right].

$$

For $C<C_*(\theta)$ the absolute error in (H) can exceed the main
term. The threshold describes the strength of this estimate.

## Uniform character estimate

For a real character $\chi$ modulo $Q$ satisfying the hypothesis on its
primitive inducer and $x\ge 3$, we claim

$$
 \psi(x,\chi)=\sum_{n\le x}\Lambda(n)\chi(n)
 =\delta_\chi x+O_\theta\bigl(x^\theta\log^2(xQ)\bigr),
 \tag{P}

$$

where $\delta_\chi$ detects the principal character. The modulus may
exceed $x$. We give the contour argument to make this uniformity explicit.

First take the primitive character of conductor $q$, using $\zeta$ for
$q=1$. Put $z=\lfloor x\rfloor+1/2$, $c=1+1/\log z$,
$H=\log(qz)$ and take $T\in[z,z+1]$. Apply
[Granville, MAT6684, Proposition 7.6](https://dms.umontreal.ca/~andrew/Courses/Chapter7.pdf#page=11)
to the Dirichlet series of $-L'/L$, with kernel $z^s/s$ on the
vertical segment from $c-iT$ to $c+iT$. The truncation error is
$O(\log^2 z)$. For $z/2<n<2z$ sum
$O(\log z/(1+|n-z|))$, and outside that range use
$O((z^c/T)\sum_{n\ge2}(\log n)n^{-c})$. The half-integer does not
change the sum.

The functional equation puts the nontrivial zeros in
$1-\theta\le\Re\rho\le\theta$. Set $a=(1-\theta)/2$.
Use [Granville, §11.6, (11.6.1)–(11.6.2)](https://dms.umontreal.ca/~andrew/Courses/Chapter11.pdf#page=4)
and [§9.7, (9.7.2)–(9.7.3)](https://dms.umontreal.ca/~andrew/Courses/Chapter9.pdf#page=6)
for the zeta case. There are $O(\log(q(|t|+2)))$ zeros with
$|\Im\rho-t|\le2$, counted with multiplicity. On $a\le\Re s\le c$
the logarithmic derivative, after separating the pole at $1$ in the
zeta case, is the sum of $1/(s-\rho)$ over these nearby zeros plus
$O_\theta(\log(q(|t|+2)))$, with $t=\Im s$. At bounded height the
gamma factors are regular on this strip since $a>0$.

Choose $T$ in the indicated interval so that both $T$ and $-T$ stay
at distance $\gg 1/H$ from every zero ordinate. The unit-interval
bound allows this by deleting intervals of sufficiently small total
length. Moving the contour to $\Re s=a$ now costs $O_\theta(H^2)$ on
the horizontal sides since $z^c/T=O(1)$. On the left side each
nontrivial zero is at distance at least $a$, so the logarithmic
derivative is $O_\theta(H)$ and the integral is $O_\theta(z^a H^2)$.
The residues contribute

$$
 \delta_\chi z-\sum_{|\Im\rho|<T}\frac{z^\rho}{\rho}.

$$

The sum of $1/|\rho|$ here is $O_\theta(H^2)$ by the same unit-interval
bound and $|\rho|\ge 1-\theta$. This proves (P) for the primitive
character. Inducing to $Q$ omits prime powers contributing at most
$\omega(Q)\log x$, absorbed in (P).

For a coset of index $h$ defined by the sign conditions, character
orthogonality gives $h$ real characters, each with coefficient of
absolute value $1/h$. After removing higher prime powers, at cost
$O(\sqrt x\log x)$, and applying partial summation, the count on
$(b,d]\subseteq[3,U]$ is

$$
 \frac1h\int_b^d\frac{dy}{\log y}
 +O_\theta\bigl(U^\theta\log^2(UQ)\bigr).
 \tag{E}

$$

In particular there is no factor $h$ in the error, and no minimum
length restriction on the interval.

## Applying the estimates

Use [the moving comparison](windows.md#moving-the-cutoff-between-integers)
on each range $[P,U]$, with $f=u$ on $[Y,X]$ and $f=v$ on $[X,2X]$.
Take $n=\lceil f(U)\rceil+1$ and $Q=q_n$. Then
$P\ge(36n+1)^4$ eventually, $\log Q=O(n)$, and all prime factors of
$Q$ are below $P$. The comparison sandwiches the event between the
sign tests at $f(p)+\eta$ and $f(p)$, with $\eta\ll n^4/P$.
The two branches have indices $2^{9+N_{f(y)}}$ and
$2^{9+N_{f(y)}+M_{f(y)}}$ between changes. The [five families](tail.md)
give $O_C(L)$ possible jumps at the first scale and $O_C(\ell)$ at
the second, by $v(2X)-v(X)=O_C(\ell)$ and the fixed spacing within
each family.

At the first scale the shift can affect at most
$O_C(L(1+X\eta))=X^{o(1)}$ integers, since $u'(y)\gg_C 1/X$.
Summing (E) on the intervals of constancy and allowing for endpoints
and primes up to $Y$ gives total error $O_{C,\theta}(Y+X^\theta L^3)$.
By [the fixed-modulus prime number theorem, §2](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
at modulus 24,

$$
 N_t=\frac{17t}{4\log t}+O\left(\frac{t}{\log^2 t}\right).

$$

Hence $\log F(u(y))=-(\kappa+o(1))L/\ell$ uniformly on $[Y,X]$.
The integral is $X\exp[-(\kappa+o(1))L/\ell]$, dominating both errors.
This proves the two first-scale claims.

At the second scale $v'(y)\gg_C\ell/X$. The shift therefore affects
$O_C(\ell+X\eta)=O_C((L\ell)^4)$ integers. Summing (E) now costs
$O_{C,\theta}(X^\theta L^2\ell^3)$ since $\log Q=O_C(L\ell)$.
This proves (H), including any changes of endpoint convention.
For $X\le y\le2X$, $\log v(y)=\ell+\log\ell-\log(6C)+O(1/L)$.
Thus uniformly

$$
 N_{v(y)}\log2=\kappa L-\kappa\frac{L\log\ell}{\ell}+O_C(L/\ell),
 \qquad
 \log J_C(X)=(1-\kappa)L+\kappa\frac{L\log\ell}{\ell}+O_C(L/\ell).

$$

When $\kappa=1-\theta$, the positive second term still dominates the
logarithm of every fixed power of $L$. This proves the critical case.

## Endpoint ratios

For $C\ge C_*(\theta)$ and integer $X\to\infty$, write
$I(X)=\int_X^{2X}dy/\log y$. Then the finite subsequential limits of

$$
 \frac{D_C(X)}{I(X)F(v(X))},\qquad
 \frac{D_C(X)}{I(X)F(v(2X))}

$$

are respectively $[0,1]$ and $[1,\infty)$, with $+\infty$ also an
extended limit of the second ratio. For every fixed $\epsilon>0$ the
integers where both ratios differ from one by less than $\epsilon$
have lower logarithmic density at least $1-\kappa\ge\theta$.

Indeed the two denominators have the same logarithmic expansion as
$J_C(X)$ by the uniform estimate above. Both diverge, and (H)
gives $D_C(X)\sim J_C(X)$. These are precisely the two analytic inputs
to the [endpoint proof](dyadic.md#proof). Its harmonic count of jumps,
prime clusters in residue 23 modulo 24 and downward crossings then
apply unchanged, including at equality.

## Relative conclusions with finitely many exceptions

For the relative conclusions one can omit $\zeta$ and any fixed finite
set of primitive quadratic characters from the zero hypothesis.
For each such character there is at most one induced character modulo
$Q$ in a given coset expansion. All primes in our intervals are coprime
to $Q$. By the [fixed-modulus prime number theorem, §2](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
at the exceptional conductors, the extra error on an interval
$(b,d]$ of index $h$ is $O(d\exp(-c\sqrt{\log P})/h)$, where $c>0$
can depend on the finite set. The principal main term is retained.

On the first scale the index at least doubles at each change of a
given branch. Thus, writing $(b_i,d_i]$ for its successive intervals,
$\sum_i d_i/h_i\le 2(\sum_i(d_i-b_i)/h_i+Y/h_0)$ by the
[doubling argument](windows.md#summing-the-moving-residue-classes).
On the second scale the largest and smallest indices of a branch have
ratio at most $2^{O_C(\ell)}$, since only $O_C(\ell)$ sign conditions
can be added. In both cases the extra error is smaller than the
corresponding integral by a factor $O(\exp(-c'\sqrt L))$ for some
$c'>0$. This proves the relative claims with these exceptions.
The absolute estimate (H) as stated uses the full hypothesis above.

## External results and verification boundary

The estimates above are implications with a visible parameter. In particular,

* The [quasi-Riemann theorem, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/build/paper.tex#L98-L109)
  would give $\theta=7/8$ and $C_*=17\log2/3$.
  See the [independent review](https://mathcommunity.github.io/oai-math-revised/papers/The-Quasi-Riemann-Hypothesis-September-30-2026/).
* The [short Dirichlet GRH formalization, statements at 72fead10](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/Statements.lean)
  would give $\theta=1/2$ and $C_*=17\log2/12$.
  See [Sutherland's verification files](https://math.mit.edu/~drew/shortgrh/)
  for the separate kernel and comparator checks and
  [Liu's written account](https://arxiv.org/abs/2611.38136) for a paper treatment.

We are referring to these as external 2026 inputs. The zero-free
statements include more characters than needed here.
[GapTransfer](../../../lean/GrossCrossings/Directional/GapTransfer.lean)
states those inputs explicitly and checks their consequences for the
[real-zero term](all-primes.md). It does not import those projects,
replay their proofs or formalize the contour argument.
