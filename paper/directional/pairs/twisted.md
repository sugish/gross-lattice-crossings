# Twisted character sums and repulsion at polynomial heights

The [dyadic repulsion estimate](../spectrum/repulsion.md) controls
zeros up to a small power of the modulus. Here we prove the same
repulsion bound up to any fixed power. The extra ingredient is a
short character sum with a multiplicative twist at large frequency.
Both estimates are uniform at fixed exponents. They are paper proofs.

**Setting.** Let $Q$ tend to infinity through eight times odd
squarefree integers with $P^+(Q)\ll\log Q$, where $P^+$ denotes
the largest prime factor. For any fixed $A,\nu>0$ the conclusion
of Section 2 is

$$
 (1-\beta_1)\log Q\gg_{A,\nu} Q^{-\nu(1-\Re\rho)}                 \tag{1}
$$

whenever the exceptional real zero $\beta_1$ specified there exists
and $\rho$ is any other nontrivial zero of a primitive inducer of a
real character modulo $Q$, including the principal character, with
$|\Im\rho|\le Q^A$ and $1-\Re\rho\le d_0(A,\nu)$ for some fixed
$d_0(A,\nu)>0$. The bound includes other zeros of the same function.
Constants may also depend on the fixed smoothness constant.

## 1. Twisted sums at polynomial heights

Let $Q$ tend to infinity through eight times odd squarefree integers,
with $P^+(Q)\ll\log Q$. Fix $0<\kappa<1$, $0<\eta<A$. For any
primitive character $\chi$ of conductor dividing $Q$, including the
trivial character of conductor one, and any subinterval $I$ of
$[N,2N]$, we have

$$
 \sum_{n\in I}\chi(n)n^{i\tau}\ll NQ^{-c},
 \qquad N\ge Q^\kappa,\quad Q^\eta\le|\tau|\le Q^A,                \tag{2}
$$

for some fixed $c>0$. Sums over real intervals run over integers.

We give the differencing details. Set $e(t)=\exp(2\pi i t)$.
We first record a derivative test with power margins. Suppose that
$f$ is real on an interval of length at most $N$ and for some fixed
integer $j\ge2$ its continuous $j$th derivative satisfies
$|f^{(j)}|\asymp \Lambda$ there, with
$\Lambda\le Q^{-b}$ and $N^j\Lambda\ge Q^b$ for fixed $b>0$.
Then $\sum e(f(n))\ll NQ^{-c'}$ there for some $c'>0$.
For $j=2$ the bound is $O(N\sqrt\Lambda+1/\sqrt\Lambda)$.
Indeed the consecutive phase increments are monotone, with absolute
step comparable to $\Lambda$. There are $O(1+N\Lambda)$ unit
ranges. In each, $O(1/\sqrt\Lambda)$ increments are within
$\sqrt\Lambda$ of an integer, and the remaining block has the same
bound for its sum by telescoping against
$1/(e(f(n+1)-f(n))-1)$, of size and total variation
$O(1/\sqrt\Lambda)$ on that block. A terminal point costs at most one.

For the induction and the character factors we use the same shift
inequality. If $a(n)$ has period $d$ and $|a|,|b_1|\le1$, with $b_1$
supported in an interval of length at most $N$, then for integers
$H\ge1$, $Hd\le N$,

$$
 \left|\frac1N\sum_n a(n)b_1(n)\right|^2
 \ll\frac1H+\frac1H\sum_{1\le h<H}
 \left|\frac1N\sum_n b_1(n+hd)\overline{b_1(n)}\right|.           \tag{3}
$$

Average the translates by $d,2d,\ldots,Hd$, use periodicity and
Cauchy–Schwarz to remove $a$, then expand the square. The union of
supports has length at most $2N$. For $j>2$ take $a=1$, $d=1$ and
$H=\lfloor\Lambda^{-1/j}\rfloor$. This tends to infinity by a
power and $H\le N$. Shifts $h<H Q^{-b/(2j)}$ cost a power saving
trivially. For all others the new derivative of order $j-1$ has
size comparable to $h\Lambda$ by integration with constant sign.
Here $h\Lambda\le Q^{-b(1-1/j)}$ and
$N^{j-1}h\Lambda\gg Q^{b(1-1/j)-b/(2j)}$. Induction proves the test.

Factor the conductor into $s=O_\kappa(1)$ pairwise coprime factors
$d_i\le Q^{\kappa/4}$. Indeed group whole prime powers, all at most
$Q^{\kappa/8}$ eventually, until each group except possibly the last
reaches $Q^{\kappa/8}$. The character is a product of corresponding
periodic functions. Apply (3) successively with $d=d_i$,
$H_i=\lfloor N/d_i\rfloor$. The factor removed at each step includes
**all translates and conjugates** of that periodic function.
The other factors retain their own periods. The interval is replaced
by an intersection of translates, possibly empty.

Fix $v>0$ so small that $sv\le\eta/2$ for every possible $s$.
At any step the shifts $h_i<H_i Q^{-v}$ contribute $O(Q^{-v})$
in the average. For every remaining choice put $u_i=h_i d_i$.
The final phase is, up to sign, the successive forward differences
of $(\tau/(2\pi))\log n$ with steps $u_i$. Its $j$th derivative
has absolute value comparable to

$$
 N^{-j}|\tau|\prod_{i=1}^s (u_i/N).
$$

Indeed integrate the derivative of order $j+s$ over the box of
steps, with all arguments still between $N$ and $2N$.
The factor multiplying $N^{-j}$ is between a constant times
$Q^{\eta/2}$ and $Q^A$. Take a fixed $j\ge2$ with $j\kappa>A+1$.
The derivative test applies, also for the empty product when the
conductor is one. Iterating (3) a bounded number of times proves (2).

## 2. Repulsion at polynomial heights

Put $L=\log Q$ and fix $A>0$. Among the primitive inducers of the
real characters modulo $Q$, including $\zeta$, the region
$\Re s\ge1-w_0$, $|\Im s|\le Q^A$ with
$w_0\asymp_A(\log L)/L$ contains at most one nontrivial zero,
necessarily simple and real. Indeed apply
[Klurman, Mangerel and Teräväinen, Lemma 12.3](https://arxiv.org/pdf/1909.12280#page=58)
to $Q^j$ with a fixed positive integer $j\ge A$ and parameter twice
their large constant divided by $\log\log(10Q^j)$. The prime factors
are unchanged and induction adds no zeros in this region. An
exception belonging only to a character outside our family can be
ignored. We may shrink $w_0$ to lie in the original dyadic region
at low heights. If present in our family the zero belongs to a nonprincipal
character since $\zeta$ has a pole at one. Write it as $1-\delta_1$.

For each $\nu>0$ there is a fixed $d_0>0$ such that in the exceptional
case every other nontrivial zero $1-\delta_2+i\gamma$ of the family
with $\delta_2\le d_0$, $|\gamma|\le Q^A$ satisfies

$$
 \delta_1 L\gg_{\nu,A}\exp(-\nu\delta_2 L).                         \tag{4}
$$

For $|\gamma|\le Q^{\eta_0}$ this is
[the dyadic repulsion proof, Section 1](../spectrum/repulsion.md#1-repulsion-with-an-arbitrarily-small-exponent).
One may shrink $\eta_0$ so that $0<\eta_0<A$.
We describe the changes for $Q^{\eta_0}\le|\gamma|\le Q^A$.
The power-sum and positivity steps of that proof require only the
following bound at the two ordinates $\tau=0,\gamma$, for the same
choice of $\alpha$:

$$
 \sum_{F(\rho)=0}\frac{\alpha^2}{|1+\alpha+i\tau-\rho|^2}
 \le\epsilon\alpha L.                                             \tag{5}
$$

Here $F(s)=(s-1)G(s)$, with $G$ a product of $\zeta$ and at most
three nonprincipal primitive real Dirichlet functions of conductors
dividing $Q$. We can choose $\epsilon>0$ arbitrarily small before
fixing $\alpha>0$. We check both ordinates together.

Take a large fixed $R$, a small fixed $\kappa>0$, and then
$r_0=R\alpha$ sufficiently small. On the disk of radius $2r_0$
about $1+\alpha+i\gamma$ each factor of $G$ is $O(Q^{2\kappa r_0})$,
with constants allowed to depend on these choices. To see this, fix
$B>A+4$ and split at $Q^\kappa,Q^B$. The initial segment has this
bound by absolute values. On the middle segment use (2) with
$\eta_0/2,A+1$ in place of $\eta,A$, then partial summation on
dyadic intervals. This costs $O(LQ^{-c+2Br_0})$. Beyond $Q^B$ the
period bound for nonprincipal characters gives
$O(Q^{1+A-B+2Br_0})$. For $\zeta$ the integral formula at
$Y=\lfloor Q^B\rfloor$ has tail
$Y^{1-s}/(s-1)+O((1+|s|)Y^{-\Re s})$, of size
$O(Q^{2Br_0-\eta_0}+Q^{A-B+2Br_0})$.
Choose $2Br_0<\min(c,\eta_0,1)/2$.
At ordinate zero the original proof works for all sufficiently
small $r_0$, by its untwisted character sum and the local bound for
$(s-1)\zeta(s)$.

For the high disk the extra factor $s-1$ has bounded ratio in
absolute value to its central value. Euler products at the center
are bounded below in terms of $\alpha$. Thus on either disk
Jensen's formula counts $O(\kappa r_0 L)+O_{\kappa,r_0,\alpha}(1)$
zeros within radius $r_0$, with an absolute first constant.
The remaining zeros in (5) contribute
$O_A(\alpha^2 L/r_0)+O_{r_0}(1)$ by the same real-part identity
at $1+r_0+i\tau$ as in the original proof, since
$\log(Q(2+|\tau|))\ll_A L$. Taking $R$ large in terms of $A,\epsilon$,
then $\kappa$ small in terms of $R,\epsilon$, proves (5).
The cited power-sum proof gives (4) with $656\epsilon\le\nu$,
taking the smaller of the two admissible widths for $d_0$.

[ShiftCore](../../../lean/GrossCrossings/Directional/ShiftCore.lean)
checks the periodic shift and finite Cauchy–Schwarz identities,
counts pairs with small differences and propagates power savings
through finitely many levels given the terminal bound. The
derivative test and the repulsion theorem are on paper.
