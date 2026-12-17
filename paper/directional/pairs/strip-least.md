# One signed sum selected by the least prime factor

The [square-root reduction](strip-balanced.md) can use one specific
weighted sum in place of a bound uniform in arbitrary coefficients.
The reduction here is an identity followed by a one-sided estimate.
We give the size of the loss that it can tolerate. Proving the
estimate for the quadratic rows remains a separate problem.

## 1. The test

Put $x=2P$, $\theta=47/125=0.376$, $\nu=1-2\theta=31/125$.
Let $a_n,b_n\ge0$ be supported on $P<n\le x$, and write

$$
 w_n=a_n-b_n,\qquad B_P=\sum_{p\ {\rm prime}} b_p>0,\qquad
 H_\theta(n)=\sum_{\substack{d\mid n\\d\le n^\theta}}\mu(d),
 \qquad M=\sum_n w_n H_\theta(n).
$$

For $u>1$ write $p(u)$ for its least prime factor. Define

$$
 S=\sum_{\substack{u,v>1,\ n=uv,\ P<n\le x\\
                    n^\theta<u\le n^{1-\theta}\\
                    u/p(u)\le n^\theta,\ p(u)\le p(v)}}
                \mu(u) w_{uv}.                                      \tag{1}
$$

The smaller factor need not be $u$. The order in (1) assigns a
copy of the least prime to $u$. The weak comparison allows that
prime to divide both factors.

Write $\mathbf v(n)$ for the nondecreasing list of prime-factor
logarithms divided by $\log n$, with multiplicity. Set

$$
 T=\{(s_1,s_2,s_3):\nu<s_1\le s_2\le s_3<\theta,\quad
                              s_1+s_2+s_3=1\},
 \qquad I=\int_T\frac{ds_1\,ds_2}{s_1s_2s_3}.
$$

**Proposition.** If $\sum_{\mathbf v(n)\in T} b_n\le(I+o(1))B_P$,
then

$$
 \sum_{p\ {\rm prime}}a_p
 \ \ge\ (1-2I-o(1))B_P+M+S,\qquad 2I<0.07472.                    \tag{2}
$$

In particular, if $M\ge-o(B_P)$, either one-sided test suffices
for the corresponding conclusion for sufficiently large $P$.

| Lower bound for $S$ | Lower bound for $\sum_p a_p$ |
|---|---|
| $-0.920 B_P$ | $0.005 B_P$ |
| $-0.925 B_P$ | $0.00025 B_P$ |

For the [quadratic rows](strip-balanced-model.md), $B_P\sim2P/\log P$.
The triple input holds by the [prime-product estimate](strip-balanced-model.md#3-prime-product-regularity),
since $T$ lies in the corresponding convex region for $\theta=0.38$.
We have $M=o(B_P)$ unconditionally by the
[rounded divisor estimate](strip-balanced.md#2-why-the-rounding-test-is-enough-for-the-möbius-sum).
Thus the only unproved estimate needed in the second line is
$S\ge-0.925B_P$. Even on an unbounded sequence of blocks
this would give
$$
 \liminf_{p\ {\rm prime}}\frac{Cp^{3/4}-U(p)}{\sqrt p}
     =\frac4{13\sqrt3}
$$
by [the transfer to lattices](strip-balanced.md#3-transfer-to-primes-and-to-lattices).
The allowed loss is a fraction of the comparison prime mass.
It does not measure how close the signed sum is to being estimated.

## 2. An exact identity on integers

Let $s(n)$ be the coefficient of $w_n$ in (1), and let $\omega(n)$
count **distinct** prime factors. We claim that for every $n>1$
in the interval,

$$
 H_\theta(n)+s(n)=
     \mathbf1_{n\ {\rm prime}}
     -(\omega(n)-1)\mathbf1_{\mathbf v(n)\in T}.                  \tag{3}
$$

On a prime the identity is immediate. On a composite let $p=p(n)$.
Pair the squarefree divisors $d$ coprime to $p$ with $pd$.
Only pairs straddling the cutoff contribute. Consequently

$$
 H_\theta(n)=-
    \sum_{\substack{u\mid n,\ p\mid u\\ u/p\le n^\theta<u}}\mu(u).
                                                                    \tag{4}
$$

The terms with $u\le n^{1-\theta}$ are exactly $-s(n)$, since
$p\mid u$ is equivalent to $p(u)\le p(n/u)$ for this range.
For a nonzero remaining term write $d=u/p$ and $v=n/u$. Then

$$
 p>n^{1-2\theta}=n^\nu,\qquad d\le n^\theta,\qquad v<n^\theta.
$$

Neither $d$ nor $v$ is one. Indeed $p\le\sqrt n$ rules out
$u=p$ in this remaining range and rules out $d=n/p\le n^\theta$.
Since $2\nu>\theta$, both $d,v$ must be primes. The value
$n^\theta$ cannot be prime since $n^{47}=q^{125}$ is impossible
for prime $q$. Thus $d<n^\theta$, and $p\le d$ shows that
$\mathbf v(n)\in T$.

Conversely on $T$ every prime factor is below $n^\theta$ and
every product of two prime factors exceeds $n^{1-\theta}$.
Thus $s(n)=0$ and $H_\theta(n)=1-\omega(n)$, including
$-1$ on $q^2 q'$ for distinct primes and zero on $q^3$.
This proves (3) with no restriction on repeated prime factors.

Multiplying (3) by $w_n$ and summing gives the exact formula

$$
 \sum_p a_p=B_P+M+S+
                  \sum_{\mathbf v(n)\in T}(\omega(n)-1)w_n.
$$

Since $w_n\ge-b_n$ and $0\le\omega(n)-1\le2$ on $T$,
the asserted inequality follows.

## 3. A rational bound for the triple loss

Set $h=3\theta-1=16/125$. On the unordered triangle write
$s_i=\theta-h t_i$ with $t_i\ge0$ and $\sum t_i=1$.
Its projected area in the $s$ variables is $h^2/2$, and
ordering divides this by six. With expectation for uniform
projected area, put $z=s_1s_2s_3$. Then

$$
 \nu\theta^2\le z\le1/27,\qquad
 \mathbb E z=\theta^3-h\theta^2+h^2\theta/4-h^3/60
            =1071281/29296875.
$$

The lower bound follows from concavity of $\log z$ and the
three vertices. The upper bound is AM–GM. For the mean use
$\mathbb E(t_i t_j)=1/12$ for distinct indices and
$\mathbb E(t_1t_2t_3)=1/60$ by integration over the unit simplex.
Therefore

$$
 2I=\frac{h^2}{6}\mathbb E\frac1z
   \le\frac{h^2}{6}\left(27+
                  \frac{1-27\mathbb E z}{\nu\theta^2}\right)
   =\frac{1199201408}{16049765625}<0.07472,
$$

using $1/z=27+(1-27z)/z$. This completes the proof of (2).


## 4. Two ways to isolate the remaining estimate

* At $\theta=0.376$, [two comparisons](strip-least-cuts.md)
  per term suffice to give an exact decomposition. This gives
  a two-sided sufficient test with explicit twisted coefficients.
* Alternatively, take $\theta'=3759/10000$ throughout and put
  $\nu'=1-2\theta'$. The proof of (3) still works, since
  $2\nu'>\theta'$ and $n^{\theta'}$ cannot be prime.
  Substituting $\theta'$ in the formula of Section 3 gives
  $2I'\le460230191651812711/6188975478000000000<0.07437$.
  The [small least primes](strip-least-small.md) now cost
  arbitrarily little by the spare Type I range. The rest admits
  a [one-sided estimate on fixed rectangles](strip-least-boxes.md)
  without Fourier twists.

In the second approach fix the tolerance $\xi=1/20000$ in the
rectangle estimate and put $F=\sum_i\sigma_i D_i$ as defined there.
The number of rectangles is fixed before $P$ tends to infinity.
For sufficiently large $P$ we have the unconditional implication
$$
 F\ge-0.925 B_P\quad\Longrightarrow\quad
       \sum_p a_p\ge0.00052 B_P.                                    \tag{5}
$$
Indeed $M\ge-0.00001B_P$ and the combined loss from the
rectangles and the $o(1)$ in the triple comparison is at most
$0.0001 B_P$. Subtract these errors and $0.925$ from
$1-0.07437$. The same calculation allows any additional $o(B_P)$
error in replacing $F$, since half the error budget is reserved for
terms tending to zero. The [character calculation](strip-balanced-characters.md#5-a-test-using-only-congruences)
replaces $F$ by an explicit congruence sum to this accuracy.
The lower bound on $F$ remains open.
A fixed list of rectangles still requires estimates at unbounded
scales.

**Why are products of two primes important?**
The [redistribution example](strip-least-switch.md) changes
the comparison weights only on primes and selected products of
two primes. It has $M=0$, the triple term vanishes and $S=-B_P$.
Thus the required signed estimate must use more about the original
rows than these two controls.

See the [verification guide](CHECKS.md#the-square-root-scale) for
the finite checks and the exact scope of the Lean statements.
