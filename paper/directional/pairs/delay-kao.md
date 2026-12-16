# Twelve prime factors on each fixed fourth-term branch

Take $t=\pm1$ and a fixed positive multiple $D$ of four, excluding
$(t,D)=(1,4)$. Use the [fourth-term polynomial](unequal-fourth.md)
$P=P_{t,D}$ and put $a=31$ for $t=1$, $a=5$ for $t=-1$.

**Theorem.** Fix $c>1$. For all sufficiently large real $x$ there are
$\gg_{t,D,c}x/(\log x)^2$ primes $x<r\le cx$ such that

$$
 r\equiv a\pmod{288},\qquad P^-(P(r))>x^{1/12},\qquad
 \Omega(P(r))\le12 .
$$

Here $P^-$ denotes the smallest prime factor, and $\Omega$ counts
prime factors with multiplicity. The same conclusion holds with a
fixed modulus $M$ divisible by $288$ and class $a'\bmod M$ satisfying
$a'\equiv a\bmod 288$ and $(a'P(a'),M)=1$, allowing the constant
and starting point to depend on $M$. In particular the integer
parameters $N=P(r)$ give $\gg_{t,D} X^{1/8}/(\log X)^2$ distinct
values in every sufficiently large interval $(X,2X]$. Indeed $P$
is eventually increasing with leading coefficient $169/48$. Take
$x=((5/4)X\cdot48/169)^{1/8}$ and $c=(6/5)^{1/8}$.

This is an unconditional statement about integer parameters on each
branch. A composite output does not give an instance of the prime
maximum $U(p)$ or a prime cluster value. The assertion with
$\Omega(P(r))=1$ infinitely often remains open.

## 1. The input sequence

We adapt the proof of [P.-H. Kao, Theorem 1 and Table 1](https://arxiv.org/pdf/1606.03505#page=2)
to a fixed progression. [A. J. Irving, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1410.3333#page=1)
gives the earlier bound of fourteen at degree eight for ordinary
integer polynomials at prime arguments. Simply applying either theorem
to $P(288n+a)$ at prime $n$ would lose the primality of $r=288n+a$.

Write $F(T)=48P(T)=G(T)^2+4(T+t-D)G(T)-12(T+t)^2$ with
$G(T)=13T^4+2T^2-3$. This is an
[irreducible octic over the rationals](unequal-irreducible.md).
Its constant term $12D-12t-3$ is nonzero. By the
[local checks](unequal-fourth.md#3-local-obstructions-and-irreducibility),
$P(a)$ is integral and coprime to six. The positive-degree
coefficients of $F(a+288n)$ are multiples of $288=48\cdot6$.
After division by $48$, $P(a+288n)$ is therefore an integer
polynomial with constant residue $P(a)$ modulo six.
Thus $P(a'+Mn)\in\mathbb Z[n]$ and all outputs on this progression
are coprime to $M$. At primes $\ell>3$ this last claim uses
$48\in\mathbb F_\ell^\times$ and the condition on $a'$ when $\ell\mid M$.
The polynomial in $n$ is irreducible over $\mathbb Q$ by substitution.
It is primitive by the local test below.

Take the sequence of $P(r)$ for **primes** $r\in(x,cx]$ with
$r\equiv a'\bmod M$. Put

$$
 X_1=\frac{\operatorname{Li}(cx)-\operatorname{Li}(x)}{\varphi(M)}
 \sim\frac{(c-1)x}{\varphi(M)\log x},\qquad
 N_* = P(cx) \sim (169/48)(cx)^8 .
$$

In the two sieves below omit the primes dividing $M$. For $\ell\nmid M$ put

$$
 \nu_1(\ell)=\#\{u\in\mathbb F_\ell^\times:F(u)=0\},\qquad
 \nu_2(\ell)=1+\nu_1(\ell).
$$

Extend these multiplicatively to squarefree integers coprime to $M$.
We have $\nu_1(\ell)<\ell-1$ since
$F(1)-F(-1)=48(2-t)$ is nonzero modulo $\ell$. The second count
is the number of roots of $uF(u)$, including zero once. Since $F$
is irreducible with nonzero constant term, the prime-root estimate in
[Kao, Lemma 2.1](https://arxiv.org/pdf/1606.03505#page=3) gives
$\sum_{\ell\le u,\ \ell\nmid M}\nu_1(\ell)\log\ell/(\ell-1)
=\log u+O_{F,M}(1)$. Omitting finitely many primes only changes the
bounded term. Thus the sieve dimensions are one and two, with products

$$
 V_1(z)=\prod_{\ell<z,\ \ell\nmid M}
 \left(1-\frac{\nu_1(\ell)}{\ell-1}\right)\asymp_{F,M}\frac1{\log z},
 \qquad V_2(z)=\prod_{\ell<z,\ \ell\nmid M}
 \left(1-\frac{\nu_2(\ell)}{\ell}\right).
$$

## 2. Checking the progression in the two sieves

Use parameters $0<\alpha<\delta<\beta<1$ with $\delta<1/2$.
Put $z=N_*^{\alpha/8}$, $u=N_*^{\delta/8}$,
$y=N_*^{\beta/8}$. These are the rescaled parameters of
[Kao, (26)](https://arxiv.org/pdf/1606.03505#page=13).

**Prime input.** For squarefree $d$ coprime to $M$ of size at most
$x^{1/2-\epsilon}$, the count of sequence terms divisible by $d$
has main term $X_1\nu_1(d)/\varphi(d)$ by CRT modulo $Md$.
The remainder is bounded by $\nu_1(d)$ times the maximum prime
progression error for the interval modulo $Md$, with the logarithmic
integral as main term. The sum of these remainders in absolute value
weighted by $K^{\omega(d)}$ is $O_{K,M,F,c,\epsilon,A}(x/\log^A x)$
for any fixed $K,A>0$. Indeed $\nu_1(d)\le8^{\omega(d)}$. Use
Bombieri–Vinogradov at $x,cx$ over the moduli $Md$ and
Cauchy–Schwarz as in [Kao, Lemma 2.2](https://arxiv.org/pdf/1606.03505#page=4).
For the second factor the trivial error $O_{M,c}(x/d)$ suffices,
since $\sum_{d\le x}\mu^2(d)(8K)^{2\omega(d)}/d$ is at most a
fixed power of $\log x$. This also works for $d=\ell d'$ with
$z\le\ell<u$ and every prime factor of $d'$ below $z$, the row
used for the weighted upper bound. Consequently the one-dimensional
lower bound (19) and Lemma 5.1 of Kao hold with $X_1,V_1$ as above.

**Integer input.** For $u\le\ell<y$, bound the count with
$\ell\mid P(r)$ and no prime factor below $z$ in $P(r)$ from
above by allowing all integers $m\in(x,cx]$ in the same class,
imposing $\ell\mid P(m)$ and sifting $mP(m)$ below $z$.
Every prime $r$ of interest survives this change since $r>z$.
For squarefree $d$ composed of sieving primes below $z$, CRT gives

$$
 \#\{m\equiv a'\bmod M:\ x<m\le cx,\ \ell\mid P(m),\ d\mid mP(m)\}
 =\frac{(c-1)x}{M}\frac{\nu_1(\ell)}{\ell}\frac{\nu_2(d)}d
   +O(\nu_1(\ell)\nu_2(d)).
$$

Here $\ell$ eventually exceeds every prime divisor of $MF(0)$.
The weighted sum of these errors over $\ell d\le x^{1-\epsilon}$
is $O(x^{1-\epsilon+o(1)})$ since $\nu_2(d)\le9^{\omega(d)}$
and $\ell$ is distinguished by size. This proves the required
remainder estimate for [Kao, Lemma 5.2](https://arxiv.org/pdf/1606.03505#page=11).
The two-dimensional main term has exactly the needed normalization.
Indeed Mertens' theorem gives

$$
 \frac{V_2(z)}{V_1(z)}
 =\prod_{\ell<z,\ \ell\nmid M}(1-1/\ell)
 \sim\frac{M}{\varphi(M)}\frac{e^{-\gamma}}{\log z},
 \qquad
 \frac{(c-1)x V_2(z)}{M X_1 V_1(z)}
 \longrightarrow\frac{e^{-\gamma}}{\alpha}.
$$

Here $\gamma$ denotes Euler's constant. This recovers the coefficient
in Kao's (22)–(26). For both prime sums, partial summation uses
$\sum_{z\le\ell<v}\nu_1(\ell)\log\ell/\ell=\log(v/z)+O(1)$
and the same estimate with $\ell-1$ in the denominator. In the
second sum the lower endpoint is $u$, giving the integral over
$[\delta,\beta]$ in (22).

## 3. A sufficient inequality

For $j=12$ and $\eta=j+1-8/\beta>0$ use the
[Richert weight of Kao, §3](https://arxiv.org/pdf/1606.03505#page=5)

$$
 \mathbf 1_{P^-(N)\ge z}
 \left(1-\frac1\eta\sum_{\substack{z\le\ell<y\\\ell\mid N}}
                (1-\log\ell/\log y)\right),\qquad N=P(r).
$$

The lower bound for the sum of weights divided by $X_1V_1(z)$
is positive in the limit inferior if

$$
 \frac8\beta-1+
 \frac{I_1+I_2/(e^\gamma\alpha)}{f_1(1/(2\alpha))}<j,
 \qquad
 \begin{aligned}
 I_1&=\int_\alpha^\delta(1/s-1/\beta)F_1((1/2-s)/\alpha)\,ds,\\
 I_2&=\int_\delta^\beta(1/s-1/\beta)F_2((1-s)/\alpha)\,ds .
 \end{aligned} \tag{1}
$$

These are the DHR lower and upper sieve functions. This is (26)
after the two changes above. More explicitly, take levels
$x^{1/2-\epsilon}$ and $x^{1-\epsilon}$, dividing the relevant
level by $\ell$ on rows with a prescribed divisor. In the lower
bound $f_1-(I_1+I_2/(e^\gamma\alpha))/\eta$ the two level
exponents replace $1/2$ and $1$ in the arguments. Their limits
suffice by continuity and the strict margin in (1).

For $z\le\ell<y$, the number of inputs with $\ell^2\mid P(r)$
summed over $\ell$ is $O_{F,c}(x/z+y)=o(x/\log^2 x)$, by counting
all integers and lifting the at most eight simple roots of $F$
modulo $\ell$ once $z$ exceeds the exceptional primes. Each
discarded weight is at most one. For the remaining positive
weights, extending the divisor sum above $y$ with multiplicities
only adds nonpositive terms. Hence
$\Omega(N)<\eta+\log N/\log y\le j+1$.
This argument permits repeated prime factors above $y$.

## 4. A rational check below twelve

Take $\alpha=1/12$, $\delta=47/100$, $\beta=43/50$. Then
$z=N_*^{1/96}>x^{1/12}$ for large $x$. We verify only the strict
inequality in (1), independently of the numerical optimization in
Kao's Table 3. We use [Kao, Theorem 2 and §4](https://arxiv.org/pdf/1606.03505#page=6)
for monotonicity, the equations for the sieve functions and
the published DHR bound $\alpha_2>5$.

Put $E=e^\gamma$. The differential equations and $F_1\ge1$ give
$f_1(6)\ge(2E\log3+2)/6$. For $0<v\le3$ use $F_1(v)=2E/v$.
For $3<v\le4$ use

$$
 F_1(v)=\frac{2E}{v}
 \left(1+\int_3^v \frac{\log(t-2)}{t-1}\,dt\right)
 \le\frac{2E}{v}\left(1+\frac{(v-3)^2}4\right).
$$

Also $F_1(v)\le F_1(3)$ for $v\ge3$. Integrating the upper
bound $(t-3)/(t-1)$ on $[3,4]$ gives
$F_1(v)\le F_1(4)\le E(1-\log(3/2))<1.060$ for $v\ge4$.

For $F_2(v)$ take $w=\min(v,5)$. By monotonicity and the DHR
initial range we may bound it by $1/\sigma_2(w)$.
For $w\le2$ use $\sigma_2(w)=w^2/(8E^2)$.
For $2<w\le5$, the derivative of $\sigma_2(w)/w^2$ is
$-2\sigma_2(w-2)/w^3$. Since $\sigma_2(t)\le t^2/(8E^2)$,
integration gives

$$
 \frac{\sigma_2(w)}{w^2}\ge\frac{1-2g(w)}{8E^2},
 \qquad g(w)=\int_2^w\frac{(t-2)^2}{t^3}dt
 =\log(w/2)+4/w-2/w^2-3/2.
$$

The [rational checker](check_delay_kao.py) uses 1,000 equal cells
per integral. On each cell evaluate $1/s-1/\beta$ at its left
endpoint and bound the sieve function at the right endpoint.
These bounds use the monotonicity of the actual sieve functions.
Round each rectangle upwards to the next billionth. For logarithms
the checker uses the positive series in $(v-1)/(v+1)$ and a geometric
tail bound. It proves $1.781<E<1.782$ using the exponential series
and $1/(2(n+1))<H_n-\log n-\gamma<1/(2n)$ at $n=128$. The latter
bounds follow by summing the integrals of $1/t-1/(k+1)$ over
$[k,k+1]$ for $k\ge n$, bounding the integrand between
$(k+1-t)/(k+1)^2$ and $(k+1-t)/(k(k+1))$.

From the repository root run

~~~sh
python -B -O paper/directional/pairs/check_delay_kao.py
~~~

~~~text
integral upper bounds in billionths: 1878920172 258962663
Kao (26), k=8: upper bound < 11.981 < 12
~~~

This checks the last numerical step. The sieve theorems and their
application on arithmetic progressions are used on paper.
