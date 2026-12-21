# A natural boundary for the atom masses of the first-excess law

Research note, 21 December 2026. This is a paper argument developed with
OpenAI Codex. We use the [limiting law](README.md) and its
[exact lower tail](tail.md) as inputs. The analytic conclusions below do
not require any Riemann hypothesis. The limits here concern the fixed
limiting measure, after the limit over primes has been taken.

Let $\mu$ be the limiting distribution of $B(p)/p$, where $B(p)$ is the
largest first strict excess in primitive representation counts over ordered
pairs of distinct Gross lattice types. For each atom $y$ let $m_y=\mu(\{y\})$.
Consider the power sum

$$
Z(s)=\sum_{y:m_y>0} m_y^s,\qquad m_y^s=\exp(s\log m_y).
$$

For integer $s\ge2$ this is the probability that $s$ independent draws
agree. Each location contributes once, even when another location has
the same mass.

**Theorem 1.** $Z$ is holomorphic for $\Re s>0$. For every bounded open
interval $I$ of positive length,

$$
\lim_{\sigma\downarrow0}\int_I |Z(\sigma+it)|\,dt=+\infty.
$$

In particular the imaginary axis is a natural boundary. The same holds
if the two positive coefficients in the tail formula below are changed
to any fixed positive weights, with a normalization if necessary. Either
component taken alone has a meromorphic power sum on the whole plane.

**Theorem 2.** Let $K(\epsilon)$ be the fewest atoms carrying total mass
at least $1-\epsilon$. For $L=\log_2(1/\epsilon)$,

$$
K(\epsilon)=\frac{281}{256}L+\kappa\frac{L}{\log L}
 +O\left(\frac{L\log\log L}{\log^2 L}\right),
\qquad \kappa=0.13299918\ldots
$$

By contrast, keeping the atoms in decreasing order of their **location**
until their mass reaches $1-\epsilon$ takes $(263/238+o(1))L$ atoms.
Both results come from counting exactly when the two geometric series
assign mass to the same point. Section 5 gives a different behavior
after subtraction of the leading terms. The remainders have natural
boundaries at $-9j/119$ in real part even though all their derivatives
are continuous up to the boundary.

## 1. A criterion for two overlapping geometric sequences

Consider an ordered sequence of distinct locations. At each location one
or both of two counters advance by one, and both counters tend to infinity.
Denote their nonnegative integer values just before an event by $A,B$.
For constants $b>1$ and $v,w>0$, an advance of the first contributes
$v b^{-A}$ and an advance of the second contributes $w b^{-B}$. At shared
locations we **add** the two contributions before raising to the power $s$.
Assume $\liminf (B-A)/A\ge\delta>0$ along shared events (no condition
is needed if there are only finitely many). Let $c_j$ be one if the second
counter advances alone from $j$ to $j+1$, zero otherwise. Fill missing
initial indices with zeros.

**Criterion.** If $(c_j)$ is eventually periodic, the power sum extends
meromorphically to $\Re s>-\delta$. Otherwise it has the divergence in
Theorem 1. Finite additions or removals of positive masses are harmless.

Indeed, let $z=b^{-s}$ and let $a$ be the initial first counter. Group
terms by which counter advances. In $\Re s>0$ the sum converges normally
by geometric comparison, and equals

$$
v^s\frac{z^a}{1-z}+w^s f(z)+H(s),\qquad
f(z)=\sum_{j\ge0} c_j z^j,
$$

$$
H(s)=v^s\sum_{\rm shared} z^A
 \left[\left(1+(w/v)b^{-(B-A)}\right)^s-1\right].
$$

For any compact subset of $\Re s>-\delta$, let $\sigma_0$ be the
minimum real part on it and choose $\max(0,-\sigma_0)<d<\delta$.
The bracket is $O(b^{-dA})$ uniformly there, by integration in the
positive real base. Each $A$ occurs at most once among shared events.
Thus $H$ is holomorphic throughout this larger half-plane. A periodic
tail makes $f$ rational, proving the first assertion.

For a nonperiodic tail, [Breuer and Simon, Theorem 5.1 and (1.8)](https://arxiv.org/pdf/1002.0823#page=13)
give $\sup_{0<r<1}\int_J |f(re^{it})|\,dt=\infty$ on every open arc $J$
because the coefficients take only finitely many values. Here we need
the limit as $r\uparrow1$. Suppose that on an arc $U$ these integrals
stay bounded along $r_i\uparrow1$. Take a smaller arc $J$ with closure
inside $U$ and a smooth cutoff $0\le\phi\le1$ supported in $U$ and
equal to one on a neighborhood of the closure of $J$. Write
$f_r(t)=f(re^{it})$. Given $0<r<1$, choose $r_i>r$. Convolve $f_{r_i}$
with the normalized Poisson kernel $P_{r/r_i}$ to get $f_r$.

* The contribution from $\phi f_{r_i}$ has bounded circle $L^1$ norm
  since the kernel is positive with integral one.
* For $t\in J$, the kernel $(1-\phi(u))P_{r/r_i}(t-u)$ has uniformly
  bounded $C^2$ norm in $u$ by separation from the diagonal. Its Fourier
  coefficients are $O((1+n^2)^{-1})$. Pairing with $f_{r_i}$, whose
  coefficients are bounded by one, gives a uniform pointwise bound on $J$.

This contradicts the supremum assertion on $J$. Finally choose inside
$I$ a closed subinterval of positive length shorter than $2\pi/\log b$
and avoiding $2\pi\mathbb Z/\log b$. There $t\mapsto-t\log b$ traces
an arc, $|w^s|$ stays bounded below and the geometric term and $H$ are
bounded for small $\sigma>0$. This proves the criterion. A meromorphic
continuation across any point would give a smaller interval free of
poles and with bounded integrals.

## 2. The two sequences for the Gross lattice law

Let $t_x=(x+1)/(6x)$ and let $\pi_a(y)$ count primes **strictly below**
$y$ congruent to $a$ modulo 24. For $x>20$ set $u=25/7$ and

$$
J(x)=\pi_{13}(3x)+\pi_{19}(5x)+\pi_{23}(25x),\qquad
A(x)=J(x)+\pi_{17}(x),\qquad B_2(x)=J(x)+\pi_{17}(ux).
$$

Here $B_2$ is a counter, unrelated to the maximum $B(p)$.
The [tail formula](tail.md) reads
$\mu([1/6,t_x])=2^{-9}(2^{-A(x)}+2^{-B_2(x)})$.
The atom at $t_x$ is the drop from this value to its right limit.
Outside this range only finitely many atoms remain, and $1/6$ has mass zero.

| Location parameter $x$ | Prime $q$ modulo 24 | Advancing counters |
|---|---|---|
| $q/3,q/5,q/25$ | $13,19,23$ respectively | Both |
| $q$ | $17$ | First only |
| $7q/25$ | $17$ | Second only |

No two rows or separate prime events coincide, by unique factorization
as all these primes exceed 7. Thus the criterion applies with $B=B_2$,
$b=2$ and $v=w=2^{-10}$. By the prime number theorem for fixed progressions,
$A(x)\sim 34x/(8\log x)$ and $B_2(x)\sim(256/7)x/(8\log x)$.
Consequently $(B_2-A)/A\to 9/119$. In particular the correction $H$
is holomorphic for $\Re s>-9/119$.

## 3. A secondary term forbids periodicity

Let $D=\{3,5,25,u\}$, $S=\sum_{d\in D}d=256/7$ and put

$$
r=\frac{u}{S}=\frac{25}{256},\qquad
\kappa=r\left(\frac{\sum_{d\in D}d\log d}{S}-\log u\right)>0 .
$$

Positivity follows from $3\log(21/25)+5\log(7/5)+25\log 7>0$.
For $K=B_2(x)$, the count $C(K)=\sum_{j<K}c_j$ is
$\pi_{17}(ux)+O(1)$, the constant allowing for the initial cutoff.
Every sufficiently large integer $K$ occurs. The leading density $r$
is rational, so by itself it cannot exclude periodicity.

By [Montgomery and Vaughan, Corollary 11.21, (11.37)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=25),
expanding the logarithmic integral for each fixed scale $d$ gives

$$
\pi_a(dx)=\frac{dx}{8\log x}\left(1+\frac{1-\log d}{\log x}
 +O\left(\frac{1}{\log^2 x}\right)\right).
$$

Divide the expansion for $\pi_{17}(ux)$ by the sum for $B_2(x)$.
Since $\log x=\log K+O(\log\log K)$,

$$
C(K)=rK+\kappa\frac K{\log K}
 +O\left(\frac{K\log\log K}{\log^2 K}\right).
$$

An eventually periodic word of density $r$ would give $C(K)=rK+O(1)$.
This proves Theorem 1. The argument uses just one fixed modulus.

## 4. How many atoms account for nearly all the probability?

There are $L+O(1)$ first-counter events with mass above $2^{-L}$,
since at such events the mass lies between $2^{-10-A}$ and $2^{-9-A}$.
The second-only events add $C(\lfloor L\rfloor)+O(1)$. The same estimate
holds with a weak inequality. All masses greater than $\epsilon$ must
be kept. Conversely, the total of all masses at most $\epsilon/4$ is
at most $\epsilon$ for small $\epsilon$. Indeed each of their two
constituents, if present, is at most $\epsilon/4$, and the sum of either
geometric sequence below that cutoff is at most $\epsilon/2$. The
finitely many initial masses all exceed this cutoff eventually. Replacing
$L$ by $L+2$ changes the count by $O(1)$. This proves the formula for
$K(\epsilon)$.

In location order, the needed cutoff has $A(x)=L+O(1)$ by the tail
formula and unit steps. There are $A(x)+\pi_{17}(ux)+O(1)$ events
through this point, so the cost ratio to $L$ tends to $1+u/34=263/238$.
The two leading coefficients differ by $225/30464$.

## 5. Smooth natural boundaries of the remainders

The previous decomposition leaves a function $H$ holomorphic past the
imaginary axis. How far can it go? In our law the answer is exact. For
shared events let $n=A(x)$, $M_n=B_2(x)-A(x)$ and let $\mathcal J$ be
the set of these $n$. Write $\delta=9/119$, $h_n=(w/v)2^{-M_n}$. Define
for each integer $j\ge1$

$
R_j(s)=v^s\sum_{n\in\mathcal J}2^{-ns}
 \left[(1+h_n)^s-\sum_{0\le l<j}\binom{s}{l} h_n^l\right].
$

**Theorem 3.** $R_1=H$. Each $R_j$ is holomorphic for $\Re s>-j\delta$.
All of its derivatives extend continuously from the right to the boundary,
yet this whole line is a natural boundary for $R_j$. Each assertion is
about the indicated remainder defined by its own series. They do not
continue $Z$ through its first boundary.

**Proof.** For a finite set $D'$ of positive numbers put
$W(D')=\sum_{d\in D'}d\log d/\sum_{d\in D'}d$.
Write $D_0=\{3,5,25,1\}$ and use $D$ from Section 3. Taking the quotient
of the two prime-count expansions there gives, along $\mathcal J$,

$
M_n-\delta n\sim \gamma n/\log n,\qquad
\gamma=(1+\delta)(W(D_0)-W(D))>0 .
$

Indeed, put $P=3\log3+5\log5+25\log25$. Positivity is equivalent to
$(u-1)P>34u\log u$. This follows already from $P>25\log25$,
$u=25/7$ and $u^2<25$. Also $\mathcal J$ has density $33/34$ in the
first counter, since the common count is $J(x)$.

Set $a_n=2^{\delta n-M_n}$ on $\mathcal J$ and zero elsewhere,
and $F_j(z)=\sum_{n\ge0}a_n^j z^n$. Its radius is one because
$\log a_n=o(n)$ along $\mathcal J$. All derivatives converge absolutely
on the closed disk by the positive secondary term. Nevertheless the
circle is a natural boundary. Here are the hypotheses of
[Bell, Gunn, Nguyen and Saunders, Theorem 1.2](https://arxiv.org/pdf/2206.00862#page=1)
with empty exceptional set.

* The coefficients lie in $\mathbb Q(2^{1/119})$, and every embedding
  preserves their absolute values.
* For all indices through $N$ a common integer denominator is $2^{d_N}$,
  with $d_N$ the maximum of zero and
  $\lceil j(M_n-\delta n)\rceil$ over $n\in\mathcal J$ through $N$.
  Indeed multiplication leaves a nonnegative integer power of the
  algebraic integer $2^{1/119}$. This denominator is $\exp(o(N))$
  for fixed $j$, so the least common multiple of the denominators is
  also subexponential.
* The rational alternative is impossible. A rational series of radius
  one has a pole on its circle of convergence, whereas $F_j$ is bounded
  there and throughout the disk.

Taylor's formula on compact $s$-sets bounds the bracket defining $R_j$
by $O(h_n^j)$, giving normal convergence in the stated half-plane. Now

$
R_j(s)=v^s(w/v)^j\binom{s}{j}
 F_j(2^{-(s+j\delta)})+R_{j+1}(s).
$

The last term is holomorphic across the line in question. The prefactor
has no zeros there and the exponential has a local inverse. Thus the
first term transfers both the smoothness and the natural boundary. This
proves Theorem 3, in particular the sharpness of the strip for $H$.

### Exact growth of the derivatives

The loss of analyticity can also be quantified. Put
$g_j(t)=F_j(e^{it})$ and $\lambda=j\gamma\log 2$. Then

$
\lim_{k\to\infty}
 \frac{1}{\log k}\left(\frac{\|g_j^{(k)}\|_\infty}{k!}\right)^{1/k}
 =\frac{1}{\lambda}.
$

Indeed the norm equals $\sum n^k a_n^j$ by evaluation at zero and the
triangle inequality. For the lower bound choose $n\in\mathcal J$ with
$n\sim k\log k/\lambda$, possible because the set has positive natural
density. Then $a_n^j=\exp(-k+o(k))$, giving the lower bound by Stirling.
For the upper bound fix $0<\eta<\min(1,\lambda)$ and use
$a_n^j\le\exp(-(\lambda-\eta)n/\log n)$ beyond a fixed index. Through
$k^{1+\eta}$ the contribution beyond that index is bounded by
$\sum_{n\ge1} n^k e^{-\alpha n}\le e^\alpha k!/\alpha^{k+1}$, by integrating
over $[n,n+1]$, where $\alpha=(\lambda-\eta)/((1+\eta)\log k)$.
Above $k^{1+\eta}$ we have $k\log n\le(\lambda-\eta)n/(2\log n)$
uniformly for large $k$, giving a vanishing tail by summability.
The finitely many small terms are negligible after normalization.
Letting $\eta$ decrease to zero proves the limit.

## 6. Consecutive atoms with opposite concentration behavior

Order the atoms by decreasing slope, equivalently by increasing $x$ in
the tail. Let $P_i$ be the mass of atom $i$ and let $T_i=\sum_{l\ge i}P_l$.

**Theorem 4.** For each fixed positive integer $m$,

$$
\liminf_{i\to\infty}\frac{P_i+\cdots+P_{i+m-1}}{T_i}=0,
\qquad
\limsup_{i\to\infty}\frac{P_i+\cdots+P_{i+m-1}}{T_i}=1-2^{-m}.
$$

Both extremes occur as limits of blocks in which successive masses
have ratio exactly $1/2$ and the span in $x$ is bounded in terms of $m$.
This concerns consecutive atoms of the limiting law. It asserts no
pattern of consecutive prime characteristics.

**Proof.** Each event at most halves the remaining probability, since
each of its two terms stays unchanged or halves. A block made entirely
of shared events gives the upper bound exactly. A block of second-only
events gives $(1-2^{-m})/(1+2^{B_2-A})$, which tends to zero.

In fact every one of the five families occurs alone in arbitrarily
long blocks. Write the families as $x=q/d$ with pairs
$(d,a)=(3,13),(1,17),(5,19),(25,23),(25/7,17)$, where $q$ is prime
in class $a$ modulo 24. In an interval $[168n,168n+H]$ the complete
list of possible primes is

$$
a_d n+t,\qquad a_d=168d,\quad 0\le t\le dH,\quad t\equiv a\pmod{24}.
$$

All $a_d$ are multiples of 24. For the desired family choose a sufficiently
large fixed $k=k(m)$ and $k$ distinct positive offsets in its class,
all coprime to $a_d$ and all equal modulo every prime up to $k$.
This is possible by CRT, using a nonzero residue also at each prime
dividing $a_d$. Now fix $H$ large enough to contain these offsets.
The chosen $k$ forms are admissible. At primes dividing the slope none
vanishes, at other primes up to $k$ at most one class is forbidden,
and larger primes have more classes than forms.

For each unchosen candidate not proportional to a chosen form, select
its own new large prime avoiding all slopes and the nonzero determinants
with the chosen forms. Force the candidate to vanish modulo that prime.
No chosen form vanishes there. A proportional unchosen candidate is an
integer multiple greater than one of a chosen form by primitivity,
so is already composite for large $n$. Combine the congruences by CRT,
writing $n=n_0+Dh$ with $n_0\ge0$. The selected forms remain admissible
in $h$, since away from primes dividing $D$ the substitution permutes
the residues.

Apply [Maynard, Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2)
to these fixed forms, all integers and all primes, with auxiliary
integer $1$, distribution parameter $1/3$ and density parameter $1/2$.
For clarity, the integer distribution and nonconcentration conditions
are immediate. For each primitive fixed form $a'h+b'$, the prime
distribution condition follows from Bombieri–Vinogradov at moduli
$a'q$ with $q\le X^{1/3}$, comparing the main term at modulus $a'$
by the progression prime number theorem. The same theorem gives the
required average since each normalized count is asymptotic to
$X/\log X$ for $X\le h<2X$. Thus for $k$ large enough infinitely many
intervals contain at least $m$ chosen primes. Every other candidate is
composite there for large $h$. These events form a consecutive block,
and repeating one family halves its mass each time. This proves the
claim. It also gives a second proof of nonperiodicity in Section 3,
since the second counter sees arbitrarily long runs of both digits.

### A growing block in every sufficiently large short window

There is even a constant $c>0$ with the following property. Fix any one
of the five families. For every sufficiently large $Y$ the interval

$$
[Y,Y+Y\exp(-c\sqrt{\log Y})]
$$

in the parameter $x$ contains at least $Y^{1-o(1)}$ disjoint blocks
of $\gg\log\log Y$ consecutive atoms from that family. Each block fits
in a span $O((\log Y)^{1/8})$ with no other atoms within
$\gg(\log Y)^{1/3}$ on either side. In particular their masses halve
exactly. The fixed-length result above still has the advantage of
bounded span.

Use [Radomskii, Theorem 1.2](https://arxiv.org/pdf/2302.06551#page=1)
with its constant $c_0$. Set $\lambda=c_0/4$,
$X=Y\exp(-\lambda\sqrt{\log Y})$,
$k=\lfloor(\log X)^{1/8}\rfloor$ and $H=\lfloor(\log X)^{1/3}\rfloor$.
The theorem permits this $k$ and supplies the excluded prime $p_0$
before the forms are chosen. We use its version for distinct primitive
linear forms, which does not require admissibility of the full tuple.

As before use $a_d=168d$. In $[168n,168n+C_1 k]$ choose $k$ offsets
$t$ in the required residue class with $\gcd(t,a_d)=1$ for the chosen
family. This is possible for a fixed large $C_1$ by periodicity.
List **all** candidates in $[168n-H,168n+C_1 k+H]$, allowing negative
offsets as well. There are $O(H)$ candidates and every determinant
with a chosen form is $O(H)$. For each unchosen nonproportional form
force compositeness as above using a different prime in $(H^2,2H^2)$
other than $p_0$. The prime number theorem gives enough such primes.
The proportional cases are automatically composite for large $n$.
If necessary add one more such prime and a residue avoiding the chosen
roots. Thus the product $W$ exceeds $H^2$ and
$\log W=O(H\log H)=o(\sqrt{\log Y})$.

Take the least integer $n_0\ge Y/168$ in the resulting progression,
so $0\le168n_0-Y<168W$. Set $n=n_0+Wh$. The selected forms in $h$
have positive coprime coefficients $a_d W$ and $a_d n_0+t$.
The slopes avoid $p_0$ since $p_0>0.9\log\log X$ and $p_0\nmid W$.
They are below $\exp(c_0\sqrt{\log X})$. The constant terms are
asymptotic to $dY$, hence below $X\exp(c_0\sqrt{\log X})$.
Radomskii's theorem gives at least
$X/((\log X)^k\exp(O(k)))=Y^{1-o(1)}$ integers $X\le h<2X$ with
$\gg\log k$ prime values. Their padded intervals are disjoint since
$168W>2H+C_1 k$. They fit inside the stated window for $c=\lambda/2$
since $WX=o(Y\exp(-c\sqrt{\log Y}))$ and $WX\gg H$.
Taking all actual events in each central interval proves the claim.

## Scope and checks

For the oscillation of the logarithm of the tail itself, see the
[separate error theorem](tail-oscillation.md). Run from this repository's root

```sh
python -B -O paper/directional/spectrum/check_law.py
python -B -O paper/directional/spectrum/check_mass_boundary.py
cd lean
lake build GrossCrossings.Directional.TailJumps
lake env lean -DwarningAsError=true GrossCrossings/Directional/TailBlocks.lean
```

The first check rebuilds the existing 221 masses through $x=300$.
The second checks 4,425 jumps for $20<x\le10000$ (3,801 shared,
151 first only and 473 second only), the character table and the
isolating twist in the error theorem. It uses the standard library.
The [standalone Lean file](../../../lean/GrossCrossings/Directional/TailBlocks.lean)
connects a single jump to the two counters, proves the block bound
and repeated-row identities, and excludes eventual periodicity of
the increments of any integer sequence with sublinear positive
divergence. For Section 3 use $256C(K)-25K$. It also checks the
four integer samples in the error theorem. Run it explicitly as above.

[The exact replay](check_mass_boundary.py) compares the drops of the
prime-counting tail with the two-component construction using integer
arithmetic. It also checks the ordering and covering assertions on finite
prefixes. The prime distribution results, boundary theorems, limiting
measure and analytic arguments are paper inputs or proofs. No priority
or external peer review is claimed.
