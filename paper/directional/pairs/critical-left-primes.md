# A moving left threshold over the primes

Here is a stronger prime result than [the elementary progression
bound](critical-left.md#4-a-shrinking-threshold-at-actual-primes).
The extra ingredient is the short Euler product for almost all
primitive Dirichlet characters.

Use the notation and any one of the observables and sampling laws
in [fixed planes](fixed-planes.md). Fix $s\ge9/2$, put $a=s-3/2$,
and let

$$
 R_{p,s}=p^{3/2-s/3}\mathbb E_p\!\left[
 \Phi(h_X/D_p,h_Y/D_p)\,{\bf1}_{\max(h_X,h_Y)>2D_p}\right].
$$

For $s=9/2$ and $\Phi(x,y)=\max(x,y)^s$ this is $R_p$ of
[critical-min](critical-min.md). At higher degrees one may also
omit the indicator everywhere below, because its removal changes
the statistic by at most $2^s p^{3/2-s/3}$. At the critical degree
we keep it. No rate for the bounded Haar contribution is assumed.

**Theorem.** Write $\log_j$ for the $j$-fold iterated logarithm.
For any $\epsilon>0$, apart from at most $X^\epsilon$ primes in
$(X,2X]$, we have

$$
 R_{p,s}\gg_{s,\epsilon}
 (\log_3 X)^{-2a}(\log_4 X)^{\log 2}.                    \tag{1}
$$

Fix any reduced class modulo $m$, and let $\Pr_X$ denote the
uniform law of its primes in $(X,2X]$. For every fixed
$0<\epsilon<2a$ and every $x=x(X)\to0$ with
$x\ge(\log_3 X)^{-2a+\epsilon}$,

$$
 \log_3\frac1{\Pr_X(R_{p,s}\le x)}=x^{-1/(2a)+o(1)} .       \tag{2}
$$

For a fixed finite list of observables and sampling laws at this
degree, (1) holds outside a common exceptional set and (2) holds
with $\Pr_X(\max_j R_{p,s,j}\le x)$ for the whole list. In particular,
the scale where the critical contribution becomes small is
$(\log_3 X)^{-6+o(1)}$ if exceptions of size $X^\epsilon$ may be
discarded. This is not a bound on the minimum over every prime.

## 1. An effective reduction to Euler products

Use $K=\lfloor\log X\rfloor$. For an odd prime or a profinite unit $v$
write

$$
 P_{k,y}(v)=\prod_{2<q\le y}
       \left(1-\frac{(-kv/q)}q\right)^{-1},\qquad
 S_y(v)=\sum_{2\le k\le K} a_{k,s}(v)P_{k,y}(v),
$$

with the same coefficients $a_{k,s}$ as in
[the right tail](critical-right.md#2-the-constants-and-the-competition-between-square-classes).
The factor at 2 is already in $a_{k,s}$, which depends on $v$ only
modulo 8. The [growing cutoff proof](fixed-planes.md#6-a-growing-cutoff-for-the-moment-sum)
and its Section 7 give

$$
 R_{p,s}=\sum_{2\le k\le K}a_{k,s}(p)L(1,\chi_{-16kp})
            +O_s((\log X)^{-3/2}).                        \tag{3}
$$

Indeed after scaling, all errors above two in that proof are
$O_{s,\delta}(p^{-1/10+\delta})$. The term $\mu_\Phi+o(1)$ comes
entirely from the excluded bounded range. Replacing the type count
by its main term costs $O_{s,\delta}(p^{-1/2+\delta})$, and the part
$k>K$ costs $O_s(K^{-5/2}\log X)$ by $a_{k,s}\ll_s k^{-7/2}$
and the logarithmic bound on the $L$-values.

Choose any fixed $A>\max(8,8/\epsilon)$ and set
$Q=X^2,\ W=(\log Q)^A$. Apply the second assertion of
[Granville and Soundararajan, Proposition 2.2](https://arxiv.org/pdf/math/0206031#page=7).
Apart from $Q^{2/A+o(1)}$ primitive characters of conductor at most
$Q$, their values at one agree with the Euler product through $W$
up to a relative $O(1/\log_2 Q)$. This choice of $A$ lies in
$[1,\log_2 Q]$ eventually. Each discriminant $-16kp$ in (3) has
absolute value below $Q$, and its fundamental part is divisible
by $p$, since $p>K$. A conductor at most $Q$ cannot contain two
distinct primes above $X$. Thus the total number of exceptional
primes for **all** these $k$ is at most $X^\epsilon$ for large $X$.
The passage to induced characters is exact since all removed
primes divide $2k$ and lie below $W$.

Outside these exceptions the sum in (3) is comparable with $S_W(p)$.
Apply the geometric mean from [Section 1 of the random argument](critical-left.md#1-a-geometric-mean-over-many-twists)
with its integer parameter now $\lfloor(\log_2 W)^2\rfloor$.
Twice this parameter is below $K$. The estimate there on
$\sum_{2<q\le W}|A(q)|/q$ is deterministic and uniform in the
signs. Consequently
$S_W(p)\gg(\log_2 W)^{-2a}(\log_3 W)^{\log 2}$.
As $\log_2 W=\log_3 X+O_A(1)$, this proves (1).

## 2. Comparing the truncated laws

For (2) take $\epsilon=1/2$ in the exceptional-set argument only,
and let $y=(\log X)^{1/4}$. Mertens' estimate gives
$\sum_{y<q\le W}1/q=O_A(1)$, so $S_W$ and $S_y$ are comparable
uniformly. There is a useful comparison with the profinite law
$u$ of [critical-law](critical-law.md), in the same progression.
After discarding at most one free odd prime from all products in $S_y$,
the residue data at the remaining primes have total variation distance
$O_m(\exp(-c\sqrt{\log X}))$ between $\Pr_X$ and $u$.

To see this, take
$M_0=\operatorname{lcm}(8,m)$ and $M=\operatorname{lcm}(M_0,\prod_{q\le y}q)$.
Here $\log M=O_m(y)$. Use [Montgomery and Vaughan, Corollary 11.20,
(11.33) and (11.35)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24)
at $X,2X$ on the reduced classes modulo $M$. Dividing by the prime
count in the original fixed class and summing the errors over
at most $M$ classes gives the stated exponentially small error.
The possible extra term is proportional to one real character.
If its conductor divides $M_0$ then it comes from a finite set of
fixed characters and its relative contribution is $O_m(X^{-c_m})$
for some $c_m>0$. Otherwise omit an odd prime dividing its conductor
outside $M_0$. Such a prime occurs to the first power in $M$.
Summing over that coordinate cancels the extra term exactly.
This proves the comparison. If $S_y^\circ$ omits this factor, then
$S_y^\circ/2\le S_y\le 2 S_y^\circ$ under either law. Take
$S_y^\circ=S_y$ when no factor was omitted.

## 3. From truncated products to the infinite law

Let $Y_s$ denote the random shift. Conditional on the signs through
$y$ and the residue modulo $M_0$, its mean is at most

$$
 C_m S_y(u)+O_m((\log y)K^{-5/2}).
$$

Indeed products of remaining local means are bounded, and all
truncated products are $O(\log y)$ by Mertens. Markov therefore gives
$\Pr(S_y(u)\le z)\le 2\Pr(Y_s\le C z)$ whenever
$z\gg1/\log X$. Conversely, except on an event of probability
$O(\exp(-c y))$, each of the first $K$ products loses at most a
factor $e$ beyond $y$. The logarithm of its remaining product is
at least $\sum_{q>y}(-k/q)Z_q/q$ where $Z_q=(u/q)$.
The moment generating function of this last sum at real $t$ is
at most $\exp(t^2\sum_{q>y}q^{-2}/2)$ by independence and
$\cosh z\le e^{z^2/2}$. Take $t$ a sufficiently small negative
multiple of $y$ and sum over $k\le K$. Thus
$\Pr(Y_s\le z)\le\Pr(S_y(u)\le e z)+O(\exp(-c y))$.

Combining with Sections 1 and 2 gives fixed positive constants $c,C$
such that throughout the range of (2),

$$
 \Pr(Y_s\le c x)-O(e^{-c y})\ \le\ \Pr_X(R_{p,s}\le x)
 \ \le\ 2\Pr(Y_s\le Cx)+O(e^{-c y}).
$$

All comparisons use the same truncated statistic for the finitely
many permitted observables of a given degree. By [the random left
tail](critical-left.md), the logarithm of the reciprocal of either
random probability is at most $\exp(\exp(o(\log_3 X)))=(\log X)^{o(1)}$.
Hence the additive errors are negligible, proving (2).
