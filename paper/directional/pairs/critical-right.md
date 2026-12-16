# A single square class governs the right tail

Large positive values of the [common shift](critical-law.md) are
determined, to additive precision, by one Euler product and the sum of
the **other** square classes evaluated at the signs that maximize it.
Even that bounded sum affects the leading constant in the logarithm
of the tail probability. In each reduced class modulo 24 the large
product comes from the planes indexed by **all** $k=6r^2$.

The results below are unconditional paper arguments using the
[fixed-plane expansion](fixed-planes.md). The large-deviation input
for one random product is due to Lamzouri. Section 5 gives a separate
comparison for growing thresholds at actual primes.

For comparison, [Lamzouri, Theorem 1.10, (1.8)–(1.9)](https://arxiv.org/pdf/2212.03227#page=7)
studies one Legendre $L$-value over primes in a class modulo 4, also
allowing a fixed twist by $\chi_{-3}$. His logarithmic asymptotic runs
to $\tfrac12\log\log X-2\log\log\log X$, with two-sided estimates
further out. Here we need joint control of infinitely many dependent
terms, including the factors omitted at primes of an imprimitive
modulus. We make no claim of priority for the single-product estimate.

## 1. Statements

Fix $s\ge9/2$, $\delta=s-9/2$, $\gamma_0=2^{-2/3}$, and a reduced
class $c\bmod m$, allowing $m=1$. Write $\gamma$ for Euler's constant.
With the observables and any of the sampling laws in the
[critical law, Sections 1 and 5](critical-law.md), put

$$
 T_{p,s}=p^{3/2-s/3}A_p(\Phi)-\mathbf 1_{s=9/2}\mu_\Phi,\qquad
 Y_s=\mathcal S_s(u).
$$

Here $u$ has Haar law on the specified class of profinite units.
Write $\Pr_X$ for uniform primes $X<p\le 2X$ in the same class. Let

$$
 A=1+\int_0^1\frac{\log\cosh t}{t^2}\,dt
     +\int_1^\infty\frac{\log\cosh t-t}{t^2}\,dt .
$$

**Theorem.** There are explicit constants $B>0$ and $C$ given in
Section 2. Write $\tau=(x-C)/B$. As $x\to\infty$,

$$
 -\log\Pr(Y_s>x)\sim\frac{e^{\tau-A}}{\tau}.                 \tag{1}
$$

The same equivalence holds for $-\log\Pr_X(T_{p,s}>x)$ along every
sequence with $\tau\to\infty$ and
$\tfrac12\log\log X-\tau\to\infty$. Also,

$$
 \limsup_{\substack{p\to\infty\\ p\equiv c\bmod m}}
 \frac{T_{p,s}}{\log\log p}\ \ge B.                         \tag{2}
$$

The last assertion uses an independent large-value theorem. We do
not deduce a matching upper bound on individual primes.

**Explicit case.** For $m=24$ the constant $B=B_s$ is independent of $c$,

$$
 B_s=\frac{e^\gamma}{108\pi}\left(\frac{\gamma_0}{6}\right)^\delta
 \sum_{r\ge1}\frac{2^{\omega(6r)-1}-1}{r^{8+2\delta}}
              \prod_{\substack{q\mid r\\q>3}}(1-1/q).       \tag{3}
$$

At the critical degree the multiplier of $e^\gamma/(108\pi)$ exceeds
$1+2^{-8}$. Thus (2) strictly improves the [single-plane
bound](critical-max.md#large-critical-moments). For each such $c$,

$$
 C=C_{c,s}=\sum_{k\notin 6\mathbb N^2}
 \frac{a_{k,s}(c)}{1-\frac13(\frac{-kc}{3})}
 L(1,\chi_{24k}), \qquad \chi_D(n)=\left(\frac Dn\right).     \tag{4}
$$

Here and below all $k$ are positive. The coefficients $a_{k,s}$ are
defined just below. For unrestricted primes use (3) and the largest
of the eight values (4), by finite mixing.

There is also a joint conclusion in a fixed class modulo 24. Given
$Y_s>x$, for every fixed finite list of degrees $t\ge9/2$,

$$
 Y_t-\frac{B_t}{B_s}(x-C_{c,s})
     \ \longrightarrow\ C_{c,t}
 \quad\text{in conditional probability}.                   \tag{5}
$$

The same holds with the $T_{p,t}$ conditioned on $T_{p,s}>x$ in the
range of (1) for primes. In particular the conditional overshoot
tends to zero. These statements do not assert a relative asymptotic
for the probabilities themselves.

## 2. The constants and the competition between square classes

Refine $c$ to a unit $v$ modulo $M=\operatorname{lcm}(8,m)$.
With $c_1=0$ and $c_k(v)$ from [scalar smoothness,
Section 1](critical-smooth.md), put
$a_{k,s}(v)=c_k(v)(\gamma_0/k)^\delta$, suppressing $s,v$ when fixed.
Set $Z_q=(u/q)$ and $\sigma_{kq}=(-k/q)$ at odd primes. Then

$$
 Y_s=\sum_k a_k P_k,\qquad
 P_k=\prod_{q>2}(1-\sigma_{kq}Z_q/q)^{-1}.
$$

For primes the [expansion](critical-law.md#1-expansion-and-the-random-model)
is $T_{p,s}=\sum_k a_{k,s}(p)L_{16k}(p)+o(1)$ with
$L_{16k}(p)=L(1,\chi_{-16kp})$. In both identities $a_k$ already includes
the factor at 2. All nonzero terms have $k\ge6$ and $a_k\ll k^{-7/2}$.

For a squarefree $d\ge1$ put $E=\{q:q\mid Md\}$ and specify the signs
at all odd primes in $E$. The signs at primes dividing $M$ are already
fixed by $v$. Call the additional assignment $\nu$. For this choice set

$$
 f_k=\prod_{\substack{q\in E\\q>2}}(1-\sigma_{kq}Z_q/q)^{-1},
 \qquad V_d=\prod_{q\notin E}(1-\sigma_{dq}Z_q/q)^{-1},
$$

$$
 w=\sum_{r\ge1}a_{dr^2}f_{dr^2}
                 \prod_{\substack{q\mid r\\q\notin E}}(1-1/q),
 \qquad B_{v,d}=e^\gamma w\prod_{q\in E}(1-1/q).
$$

Neither $w$ nor $B_{v,d}$ depends on $\nu$ since every extra fixed
prime divides $d$. Finally let

$$
 C_{v,d,\nu}=\sum_{k\notin d\mathbb N^2}
     a_k f_k L^{(E)}(1,\chi_{4dk}),
$$

where the superscript omits all primes of $E$. The characters here
are nonprincipal. The convergence is justified below. Take

$$
 B=\max_{v,d} B_{v,d},\qquad
 C=\max_{\substack{v,d,\nu\\ B_{v,d}=B}} C_{v,d,\nu}.
$$

All $B_{v,d}$ are positive, and $B_{v,d}\ll d^{-7/2}$ since
$f_{dr^2}\prod_{q\in E}(1-1/q)\le1$. Thus the first maximum is attained
only finitely often and has a strict gap to the next value.

A subscript $y$ on a product restricts its primes to $q\le y$.
Write $Y_y=\sum_k a_kP_{k,y}$ for fixed $s$ and
$H_{d,y}=\sum_{r\ge1} a_{dr^2}P_{dr^2,y}$. We need the uniform bound

$$
 P_{d,y}P_{e,y}\ll(\log y)\log(2de)
 \quad (d\ne e\text{ squarefree},\ y\ge3).                 \tag{6}
$$

Indeed $(\sigma_{dq}+\sigma_{eq})Z_q\le1+\sigma_{dq}\sigma_{eq}$
even for zero symbols. Summing logarithms leaves $\sum_{q\le y}1/q$
plus $\sum_{q\le y}\chi_{4de}(q)/q+O(1)$. For any nonprincipal real
character $\chi$ of modulus $Q$ the latter character sum equals
$\log L(1+1/\log y,\chi)+O(1)$ with absolute error. This follows by
bounding the change up to $y$ by $\sum_{q\le y}(\log q)/(q\log y)$
and the tail by partial summation using $\pi(t)\ll t/\log t$.
Periodicity beyond $Q$ gives $L(1+1/\log y,\chi)\ll\log(2Q)$.
This proves (6). The same calculation bounds the partial products
defining $L^{(E)}(1,\chi_{4dk})$ by $O_{M,d}(\log(2k))$. They converge
for each fixed $k$ by the prime number theorem in fixed progressions
and partial summation, giving absolute convergence of the outer sum.

The omitted factors give $H_{d,y}\ll d^{-7/2}P_{d,y}$ since
$\prod_{q\mid r}(1+1/q)\le r$. Summing (6) over distinct classes yields

$$
 Y_y^2\le Y_y\max_d H_{d,y}+O(\log y).                     \tag{7}
$$

Thus when $Y_y\gg\log y$ all but one class contribute only $O(1)$
in total. For each fixed $d$, once $y$ contains $E$, every term of
$H_{d,y}$ is maximized by $Z_q=\sigma_{dq}$ at $q\le y$ outside $E$.
The maximum is $B_{v,d}\log y+O(1)$ by Mertens' product estimate.
Indeed the finite version of $w$ differs from $w$ only for $r>y$
and the difference is $O_{M,d}(y^{-5})$. Also
$H_{d,y}\ll d^{-7/2}\log y$ uniformly. Consequently
$Y_y\ge B\log y-O(\log\log y)$ forces the large class in (7) to have
$B_{v,d}=B$ for all sufficiently large $y$.

For $m=24$, $d=6$ gives (3) by the coefficient formula, and $E=\{2,3\}$
gives (4). To verify strict dominance, bound
$a_k\le (72/\pi) k^{-7/2}(\gamma_0/6)^\delta$, halving this for even
$k$, by $2^{\omega(k)}\le 2\sqrt k$. Since $2\in E$, the ratio of
$B_{v,d}$ to the $r=1$ term in (3) is bounded by

$$
 3888\, d^{-7/2}\,2^{-\mathbf1_{2\mid d}}
       \sum_{r\ge r_0} r^{-7}.
$$

For $d=1,2,3,5,7,10$ one can take respectively $r_0=6,3,2,2,2,1$,
since $dr^2$ needs two distinct prime factors. For $d\ge11$ take
$r_0=1$. In every case the bound is below $0.90$, as follows by
summing through 5 and bounding the rest by $6^{-7}+\int_6^\infty t^{-7}dt$.
This exhausts the squarefree alternatives to 6.

## 3. Additive precision near the maximum

Put $y=e^{x/B}x^8$. Whenever $Y_y\ge x-O(1)$, take the maximizing
index $d$ in (7). Its loss from its own maximum is $O(\log x)$.
For $q\notin E$ call $Z_q\ne\sigma_{dq}$ an error, and put

$$
 \rho=\sum_{\substack{q\le y,\ q\notin E\\\text{error at }q}}1/q.
$$

Pick two coprime $r$ with $a_{dr^2}>0$, for instance products of two
disjoint pairs of primes. Each selected term at its maximum is
$\gg_{M,d}\log y$. Its ratio to that maximum is at most
$\exp(-2\sum_{q\nmid r,\ \mathrm{error}}1/q)$ with the sum restricted
as in $\rho$. Every error occurs in at least one such loss, giving
$\rho=O(\log x/x)$. The same bound follows immediately if instead
$wV_{d,y}\ge x-O(1)$ for any $d$ with $B_{v,d}=B$.

For any such configuration,

$$
 Y_y=w V_{d,y}+C_{v,d,\nu}+o(1).                           \tag{8}
$$

Indeed, outside $d\mathbb N^2$ the partial products differ from their
fully aligned values by factors $\exp(O(\rho))$. Those values are
exactly $f_k L_y^{(E)}(1,\chi_{4dk})$, with $L_y^{(E)}$ denoting the
partial Euler product. The domination after (6) gives their sum.
Inside the class, $H_{d,y}/V_{d,y}$ differs from $w$ only through
indices $r$ divisible by an erroneous prime or a prime above $y$.
Such $r$ are $\gg x/\log x$, so the total error is
$O_{M,d}(\sum_{r\gg x/\log x}r^{-6})=o(1/x)$ before multiplication
by $V_{d,y}\ll\log y$. This argument works simultaneously at any
finite list of degrees, evaluating the corresponding $w,C$ at the
same $v,d,\nu$.

## 4. The random tail

For any fixed $E$ as above the signs in $V_d$ are independent and
uniform conditional on $v,\nu$. For the product $V$ with independent
uniform signs at **all** primes,
[Lamzouri, Section 1, Theorem 1](https://arxiv.org/pdf/0810.2292#page=3)
gives

$$
 -\log\Pr(V>e^\gamma t)=(1+O(t^{-1/2}))e^{t-A}/t .
$$

His degree is one and the angles are $0,\pi$ with equal probability.
They have centered exponentials, independent identical laws across
primes and mass $1/2$ at angle zero. In Conditions 1–4 the small-ball
bound in Condition 4 holds for $0<\epsilon\le1$, the range used in
[the proof](https://arxiv.org/pdf/0810.2292#page=9).
The exponential moment of a sign is $\cosh t$. Adding independent
factors at $E$ to $V_d$ multiplies it by at most
$J=\prod_{q\in E}(1-1/q)^{-1}$, with equality of probability $2^{-|E|}$.
Hence $\Pr(V>Jz)\le\Pr(V_d>z)\le2^{|E|}\Pr(V>Jz)$.

For clarity, the infinite products can be replaced by their cutoffs
to sufficient accuracy. Conditional on the initial signs, for each
product the remaining factors have moments of orders $\pm j$ bounded
by $\exp(O(j^2/(y\log y)))$ for $1\le j\le y/2$, by the log expansion,
$\cosh t\le e^{t^2/2}$ and $\sum_{q>y}q^{-2}\ll1/(y\log y)$.
The same holds for $Y_s/Y_y$ by Jensen's inequality with weights
$a_k P_{k,y}/Y_y$. Use $j=\lfloor y/x^2\rfloor$ in Markov's inequality.
Since every cutoff in question is $O(x)$, absolute errors exceeding
$1/x$ have probability $O(\exp(-c_1 y/x^4))$ for some $c_1>0$.
This covers a fixed list of degrees and all finitely many maximizing
choices.

By (8) the event $Y_s>x$ is therefore bounded above, apart from this
negligible exception, by a finite union of events
$wV_d+C_{v,d,\nu}>x-o(1)$ with $B_{v,d}=B$. Conversely for any one
such assignment $v,\nu$ the event $wV_d+C_{v,d,\nu}>x+o(1)$ suffices,
with the errors taken as positive uniform bounds. The assignment itself
has fixed positive probability. The largest $C_{v,d,\nu}$ minimizes
the logarithmic cost. Since shifting $x$ by $o(1)$ changes that cost
by a factor $1+o(1)$, this proves (1). For $m=24$ there is a single
choice, and the ratio of the probabilities at $x+\epsilon$ and $x$
tends to zero for each $\epsilon>0$. Applying (8) simultaneously gives
(5), since $w_t/w_s=B_t/B_s$.

## 5. A comparison at actual primes

**Coupling lemma.** For any fixed finite list of the observables,
put $R=\sqrt{\log X}$. For each fixed $0<\eta<1$ one can couple
the prime and Haar laws so that

$$
 \Pr\left(\max_s |T_{p,s}-Y_s|>\eta\right)
 \le \exp(-c_2\eta^2 R/\log R)                              \tag{9}
$$

for all sufficiently large $X$. Here $c_2>0$ can depend on the fixed
list and progression. The cutoff in $X$ need not be effective.

**Small primes.** Fix $y=\alpha R$ for a sufficiently small constant
$\alpha>0$. Put $N=\operatorname{lcm}(M,\prod_{q\le y}q)$.
We compare the residues of $p$ and $u$ modulo $N$. By the prime number
theorem $\log N\sim\alpha R$. Use [Montgomery and Vaughan, Section 11.3,
Corollary 11.20, (11.33) and (11.35)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24).
For units $a$ the count up to $z=X,2X$ equals

$$
 \frac{\operatorname{li}(z)-\chi_1(a)\operatorname{li}(z^{\beta_1})}
 {\varphi(N)}+O(z e^{-c_3 R}),
$$

with the second term in the numerator present only for an exceptional
real character modulo $N$ with zero $\beta_1$. Choose $\alpha<c_3/4$.
If $1-\beta_1\ge1/R$ the secondary contribution is already negligible
after summation and normalization.

Otherwise the conductor $D\mid N$ of this character exceeds
$(\log X)^F$ for every fixed $F$ once $X$ is sufficiently large.
Indeed [Siegel's bound, Section 11.2, Corollary 11.15](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=16)
gives $1-\beta_1\gg_\epsilon D^{-\epsilon}$, applied to the primitive
character since the missing factors have no zeros in $\Re s>0$.
Consequently its largest prime factor $\ell$ satisfies
$\ell/\log R\to\infty$, by $\log D\le\log M+\sum_{q\le\ell}\log q$.
In particular $\ell\nmid M$. Sum the count over all lifts of each
residue modulo $N/\ell$. The secondary term cancels exactly, since the
local component of $\chi_1$ modulo $\ell$ is nontrivial. No new
exceptional-character estimate at the smaller modulus is required.

In both cases the errors summed over at most $N$ residues and divided
by the number $\asymp_m X/\log X$ of primes in the prescribed class
are $O(e^{-c_4R})$ for some $c_4>0$. Thus a coupling matches all the
small residues, with at most this one omitted prime, outside probability
$O(e^{-c_4 R})$. Each product through $y$ is $O(\log y)$, so the effect
of mismatching the omitted factor on the entire weighted sum is
$O(\log y/\ell)=o(1)$. This also matches the coefficients at 2.

**Approximation by the small products.** We prove the requisite
probability bound for the prime side, using all integers for a high
moment. For $1\le k\le\log X$ put $Z=e^R$. Uniformly in these $k$,

$$
 L_{16k}(p)=
 \sum_{n\le Z}\frac{(-16kp/n)}{n}+O(1/R)                    \tag{10}
$$

outside a set of prime probability $O(e^{-R/2})$. In this formula
$(-16kp/n)$ denotes the Kronecker symbol. Indeed truncate first at
$D_0=\sqrt X(\log X)^5$ by Pólya–Vinogradov, with pointwise error
$O((\log X)^{-7/2})$. The [all-integer square estimate in the prime
average proof](critical-max.md#prime-average), with endpoints $Z,D_0$,
bounds the mean square of the discarded interval at primes by

$$
 \ll_m(\log X)\left(\frac{\log(2Z)}Z+
                  \frac{D_0\log(2D_0)}X\right).
$$

This gives (10) by Markov's inequality. All even denominators vanish.
The terms with every prime factor at most $y$ can be extended to the
full product $P_{k,y}(p)$ at cost

$$
 \le Z^{-1/\log y}\prod_{q\le y}(1-q^{-1+1/\log y})^{-1}
 \ll (\log y)e^{-R/\log y}.
$$

For the last bound the logarithm of the product differs from the
ordinary Mertens sum by $O(1)$, using
$\sum_{q\le y}(\log q)/q\ll\log y$.

Let $U_k(b)$ consist of the remaining terms in the short sum (10)
with $p$ replaced by an integer $b$ and with at least one prime
factor of the odd denominator greater than $y$. Use independent
uniform signs $\epsilon_q$ at odd primes and put
$V_{a,b}=\prod_{a<q\le b,\ q>2}(1-\epsilon_q/q)^{-1}$.
For integers $1\le j\le y/\log y$,

$$
 \frac1X\sum_{X<b\le2X}|U_k(b)|^{2j}
 \le (1+1/X)\mathbb E\left[
 V_{1,y}^{2j}(V_{y,Z}-1)^{2j}\right]
 +O\left(\frac{Z^{2j}(1+\log Z)^{2j}}{X}\right).           \tag{11}
$$

To see this, expand the left side. When the product $n$ of the $2j$
denominators is nonsquare, $(b/n)$ is nonprincipal modulo $n$, so the
absolute sum over $b$ is at most $n\le Z^{2j}$ by complete periods.
For a square product bound the symbols by 1. The square tuples are
exactly those surviving sign expectation. Dropping the upper bound
on each denominator while retaining the condition of a prime factor
in $(y,Z]$ and no larger prime gives the displayed expectation.
The expansion is absolutely convergent for this finite set of primes.

We have $V_{1,y}\ll\log y$ and

$$
 \|V_{y,Z}-1\|_{2j}\ll \sqrt{j/(y\log y)}.
$$

Indeed $\log V_{y,Z}=\sum_{y<q\le Z}\epsilon_q/q+O(1/(y\log y))$.
The sum has moment generating function at $t$ bounded by
$\exp(O(t^2/(y\log y)))$. Integrating the resulting Gaussian tail
gives the stated square-root bound for the $4j$ norm of the logarithm.
The $4j$ norm of $\exp(|\log V_{y,Z}|)$ is bounded by the same
exponential-moment estimate. Apply Hölder to $|e^z-1|\le |z|e^{|z|}$.

For fixed $0<\eta'<1$, take
$j=\lfloor c_5(\eta')^2 y/\log y\rfloor$ with $c_5>0$ small enough
that the $2j$ norm in (11) on the random side is at most $\eta'/2$.
The last error in (11) is $X^{-1+o(1)}$ since $jR=o(\log X)$.
Markov's inequality, restriction to primes at a cost $O_m(\log X)$,
and a union bound over $k\le\log X$ show that all $|U_k(p)|\le\eta'$
except with probability $\le\exp(-c_6(\eta')^2 R/\log R)$.
This absorbs the exceptions in (10) as well. For $k>\log X$ the
prime sum is $o(1)$ pointwise by $L_{16k}(p)\ll\log(2kp)$ and the
corresponding cutoff sum is $o(1)$ too.

On the random side apply the norm argument for $V_{y,Z}-1$ with
$Z\to\infty$ and any primes dividing $k$ omitted. All fixed signs lie
below $y$. Since $P_{k,y}\ll\log y$, Minkowski's inequality gives

$$
 \|Y_s-Y_y\|_{2j}\ll
 \sum_{k\ge1}k^{-7/2}(\log y)\sqrt{j/(y\log y)}
 \ll\sqrt{j\log y/y}.
$$

This controls the entire infinite sum. Reducing $c_5$ if necessary,
Markov's inequality gives the same exceptional probability for the
random error exceeding $\eta'$. Choose $\eta'$ a small
fixed multiple of $\eta$ using $\sum_k a_k\ll1$. The small-prime
coupling, the preceding marginal error bounds and the deterministic
$o(1)$ in the fixed-plane expansion prove (9).

**Transfer.** In the asserted range $e^\tau/\tau=o(R/\log R)$.
Use (9) and (1) at $x\pm\eta$, then let $\eta\downarrow0$ after
$X\to\infty$. This proves the prime version of (1).

For the prime version of (5) the coupling error must also be compared
to the conditioning probability. Its exceptional set is negligible by
(9). On the coupled event $Y_s>x-\eta$, use the uniform identity (8)
at all the specified degrees outside the exceptional set of Section 4.
The latter also has probability negligible compared to
$\Pr_X(T_{p,s}>x)$. Hence
$T_{p,t}-C_{c,t}=(B_t/B_s)(T_{p,s}-C_{c,s})+O_t(\eta)+o(1)$ there,
with $s$ fixed. The prime tail formula itself implies vanishing
overshoot. Letting $\eta\downarrow0$ proves the claim.

## 6. A lower bound at individual primes

Choose a maximizing $v,d$ for $B$ and refine $v$ to any reduced
class $v'$ modulo $N'=\operatorname{lcm}(M,4d)$. Let
$\lambda=(-1)^{(v'-1)/2}$ and take $\Delta$ to be the fundamental
discriminant associated with the squarefree integer $-\lambda d$,
using $\Delta=1$ if $-\lambda d=1$. Thus $8$ and $\Delta$ divide
$N'$ and $\Delta\lambda p$ equals $-dp$ or $-4dp$.
Apply [Brink, Moree and Osburn, Section 3, Theorem 3.1](https://arxiv.org/pdf/1003.1094#page=6)
in this progression. Removing the factors at $E$, which are fixed,
cancels the local denominators in that theorem, giving

$$
 \limsup_{\substack{p\to\infty\\p\equiv v'\bmod N'}}
 \frac{L^{(E)}(1,\chi_{\Delta\lambda p})}{\log\log p}
 \ge e^\gamma\prod_{q\in E}(1-1/q).
$$

For every $r$ the product $L_{16dr^2}(p)$ is this same incomplete
$L$-value times $f_{dr^2}$ and
$\prod_{q\mid r,\ q\notin E}(1-(-dp/q)/q)$, with Kronecker symbols.
The last product is at least $\prod_{q\mid r,\ q\notin E}(1-1/q)$,
even when $p\mid r$. Keeping just this square class in the positive
expansion of $T_{p,s}$ therefore gives (2), with the same $w$ and
$B$ as in Section 2.
