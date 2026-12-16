# Prime rows with a rough quartic modulus

Let $R=P^{1/8}$, $\eta=.001$, $H=R^{2-\eta}$, and write

$$
G(u)=13u^4+2u^2-3,\qquad q(u)=G(u)/12,\qquad Z_u=3q(u)^2 .
$$

**Proposition.** For every sufficiently small fixed $\kappa>0$ and
all sufficiently large $P$, the number of primes $r$ with

$$
r\equiv1\pmod{36},\quad 1.2P\le Z_r\le1.8P,\quad
P^-(q(r))>R^\kappa
$$

is $\gg_\kappa R/(\log R)^5$. Here $P^-$ denotes the least prime
factor. The width $H$ plays no role in selecting these rows.

**Proof.** Put $L=\log R$, $A=(1.3\cdot48/169)^{1/8}$ and
$B=(1.7\cdot48/169)^{1/8}$. Restrict to $AR<u\le BR$, which
suffices since $Z_u=169u^8/48+O(u^6)$. On $u\equiv1\bmod36$
the value $q(u)$ is an integer congruent to $1\bmod6$ by expansion
at $u=1$. At a prime $\ell\ge5$ let $\rho(\ell)$ count the unit
roots of $G$ modulo $\ell$. The polynomial is never identically
zero, including at $13$, and zero is not a root. Also $G(1)=12$,
so

$$
0\le\rho(\ell)\le\min(4,\ell-2),\qquad
g(\ell)=\frac{\rho(\ell)}{\ell-1}<1 .
$$

Extend $\rho,g$ multiplicatively on squarefree integers prime to 6.
The Chinese remainder theorem gives, with $\Lambda$ the von Mangoldt
function and $X=(B-A)R/\varphi(36)$,

$$
\sum_{\substack{AR<u\le BR,\ u\equiv1\bmod36\\d\mid q(u)}}\Lambda(u)
=Xg(d)+E_d,\qquad |E_d|\le 4^{\omega(d)}e_d .
$$

Here $e_d$ is the sum for $y=AR,BR$ of the maxima over reduced
$b\bmod 36d$ of $|\psi(y;36d,b)-y/\varphi(36d)|$.

Take $D=R^{1/3}$. By the Bombieri–Vinogradov theorem
([Bombieri, 1965](https://doi.org/10.1112/S0025579300005313),
in the precise form of
[Aivazidis–Sofos, Theorem 3.1](https://arxiv.org/pdf/1308.5701#page=6)
with parameter 50), $\sum_{d\le D}e_d\ll R L^{-45}$, since
$36D\le\sqrt y/(\log y)^{50}$ at both endpoints eventually.
All sums over $d$ below are restricted to squarefree integers
prime to 6. Trivially $e_d\ll RL/\varphi(d)$ by counting integers.
Hence Cauchy–Schwarz and Mertens' theorem give

$$
\begin{aligned}
\sum_{d\le D}16^{\omega(d)} e_d
&\ll RL\prod_{5\le\ell\le D}\left(1+\frac{16}{\ell-1}\right)
\ll R L^{17},\\
\sum_{d\le D}|E_d|
&\le\left(\sum_{d\le D} e_d
          \sum_{d\le D}16^{\omega(d)}e_d\right)^{1/2}
\ll R L^{-14}.
\end{aligned}
$$

Products indexed by $\ell$ run over primes. For $z=R^\kappa$ let
$V(z)=\prod_{5\le\ell\le z}(1-g(\ell))$. We have $V(z)\gg(\log z)^{-4}$
and, for $2\le w\le z$,

$$
\prod_{\max(5,w)\le\ell\le z}(1-g(\ell))^{-1}
\le\left(\frac{\log z}{\log w}\right)^4
   \left(1+O(1/\log w)\right).
$$

Indeed $g(\ell)\le4/(\ell-1)$, so the factors for $\ell\ge7$
are bounded by $(1-1/\ell)^{-4}(1+O(\ell^{-2}))$, and the
factor at 5 is finite. This is the upper dimension-four condition
of the fundamental lemma of the combinatorial sieve
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 6.9, see also
[Lagarias, Math 675, Estimate 5, p. 1, (C1)–(C2)](https://websites.umich.edu/lagarias/675notes/Estimate5-2015.pdf#page=1)).
Taking $\log D/\log z=1/(3\kappa)$ sufficiently large gives
a sifted weight $\gg X V(z)$ by the preceding remainder estimate.

Here is a direct lower-sieve check for these nonnegative weights.
Group the primes $5\le\ell\le z$ in blocks
$(z^{2^{-i-1}},z^{2^{-i}}]$, $i\ge0$. Each has $\sum g(\ell)\ll1$
and $\prod(1-g(\ell))\gg1$. Let $U_i$ be the even Bonferroni
polynomial through degree $2(b+i)$ for avoiding the events
$\ell\mid q(u)$ in block $i$, and $T_i$ the unsigned next term.
A pointwise minorant for avoiding all the events is

$$
 \prod_i U_i-\sum_i T_i\prod_{j\ne i}U_j.
$$

This follows by telescoping, since each $U_i$ majorizes its
avoidance indicator by at most $T_i$. Under independent events
of probabilities $g(\ell)$, $\mathbb E U_i\gg1$ and
$\mathbb E T_i\le K^{2(b+i)+1}/(2(b+i)+1)!$ for a fixed $K$.
Thus a sufficiently large fixed $b$ makes the expectation at least
$V(z)/2$. The monomials have distinct squarefree indices even
across the subtracted terms, because those have exactly one block
above the truncation. All indices are at most
$z^{\sum_i(2(b+i)+1)2^{-i}}=z^{4b+6}\le D$ if
$\kappa(4b+6)\le1/3$. The total error is therefore at most
$\sum_{d\le D}|E_d|$, proving the weighted lower bound directly.

Finally prime powers of exponent at least two contribute
$O(\sqrt R\,L^2)$ to this weight. Removing them and dividing by
the upper bound $O(L)$ for the prime weights proves the proposition.
