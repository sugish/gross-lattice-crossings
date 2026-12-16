# A sharp four-step bound on prime progressions

Let $Z_p=B(p)/p$ as in the [spectrum theorem](proof.md). Fix $k\ge5$.
Write $\mathcal C_k$ for the set of simultaneous limits of
$(Z_{p_0},\ldots,Z_{p_{k-1}})$ along progressions

$$
 p_i=u+iv,\qquad 0\le i<k,\qquad u,v\in\mathbb Z_{>0},\qquad
 p_i\text{ all prime},\qquad u\to\infty.
$$

Define

$$
 D_k=\max_{\mathbf z\in\mathcal C_k}\ \max_{0\le i\le k-5}|z_i-z_{i+4}|,
 \qquad q_k=\min\{q>k:q\text{ prime},\ q\equiv23\pmod{24}\}.
$$

**Theorem.** For every $k\ge5$,

$$
 \boxed{\displaystyle 6D_k=
 \begin{cases}
 17/31 & 23\le k\le30,\\
 17/79 & 71\le k\le78,\\
 25/q_k & \text{otherwise}.
 \end{cases}}
$$

The same maximum holds over all pairs of positions congruent modulo four.
If all terms are required to be $1\bmod24$, the maximum over **all**
pairs of positions is still $D_k$. The constructions can have $v/u\to0$.
In particular $kD_k\to25/6$ by the prime number theorem modulo 24.
The order of limits fixes $k$ before letting $u$ tend to infinity.

The maximizing positions may depend on $k$. For $k=69,70$, fixing
the first and fifth positions reduces the maximum from $25/(6\cdot71)$
to $17/(6\cdot79)$, as shown at the end of Section 3.
See the [exact result at specified positions](fixed-positions.md)
and a separate [consecutive-prime result](consecutive.md).

## 1. Realizing finite residue conditions

Given $M\ge1$ and $a,b$ with $\gcd(a+ib,M)=1$ at every position,
there are arbitrarily large prime progressions with
$(u,v)\equiv(a,b)\bmod M$. Use nonnegative representatives and apply
the Green–Tao–Ziegler theorem in the form of
[Harpaz, Skorobogatov and Wittenberg, Theorem 1.1](https://www.math.univ-paris13.fr/~wittenberg/gtz.pdf#page=2)
to the forms

$$
 M(x+iy)+a+ib,\qquad 0\le i<k.
$$

Their linear parts are pairwise non-proportional. At primes dividing
$M$ the unit condition suffices. At each other prime one can arrange
$a+Mx\equiv1$ and $b+My\equiv0$. The open convex cone
$x>0,\ 0<y<\epsilon x$ contains an integral direction on which all
linear parts are positive and distinct. Infinitely many lattice points
there imply $x$ unbounded. Taking $\epsilon$ successively smaller
and $x$ sufficiently large gives $v/u\to0$ even if a different fixed
modulus is used at each stage. No uniform estimate in $M$ is needed.

Conversely, every prime $\ell\le k$ divides $v$ once $u>k$.
Otherwise the first $\ell$ terms cover every residue modulo $\ell$.
In particular $6\mid v$, so positions congruent modulo four have
the same residue modulo 24. They also have the same Legendre signs
at every prime $5\le\ell\le k$.

## 2. Which axes can separate two positions?

Consider positions $i,j$ with the same residue modulo 24 throughout
the sequence. Suppose $z_i>z_j$. Since $z_j\ge1/6$, the finite cutoff
in [the spectrum proof, Sections 2 and 4](proof.md) gives a fixed
axis $d$ attaining the larger limiting score $s=z_i$, after passing
to a subsequence with fixed residues at that cutoff. Its score cannot
also occur at position $j$. We use the scaled excess

$$
 E=6s-1,\qquad 6(z_i-z_j)\le E.
$$

For $3\le d<300$, the maximal score above $1/6$, with a single default
value when none exists, depends only on the residue modulo 24 and on
$(p/\ell)$ for primes $\ell\ge5$ dividing $d$. Section 5 gives the
finite verification.

For $d\ge300$, [Section 3 of the spectrum proof](proof.md) gives
the full list of scores above $1/6$. They have

$$
 E=\frac{w^2}{d},\quad d=24b-w^2,\quad
 1\le w\le6,\quad b\ge6,\quad \gcd(6,b,w)=1,
 \qquad -p\equiv6x^2-wxy+by^2\pmod d
$$

for some integers $x,y$. Write $d=cD$ with $\gcd(D,6)=1$.
In increasing order of $w$, the values of $c$ are $1,4,3,8,1,12$,
by reduction modulo 8 and 3 using primitivity. Thus $c\mid24$.
For each prime power $\ell^e\Vert D$ the local condition is exactly
$(-6p/\ell)=1$. Necessity follows from

$$
 24(6x^2-wxy+by^2)=(12x-wy)^2+d y^2.
$$

For sufficiency set $y=0$ and lift a nonzero square root modulo
$\ell$ to $\ell^e$. The local conditions combine by CRT.

In both ranges some prime $\ell>k$ must therefore divide $d$.
Otherwise the larger score occurs at both positions. The same reasoning
works for any two positions if $24\mid v$.

### Long axes

We will use $q_k<5k$ for $k\ge5$ and $q_k+4\le3k$ for $k\ge9$.
For $k<263$ these follow by trial division through 311. For
$263\le k<28800$, the primes

$$
 263,\ 311,\ 503,\ 983,\ 1871,\ 3719,\ 7247,\ 14447,\ 28871
$$

are $23\bmod24$, each less than twice the preceding one.
For $k\ge28800=50\cdot24^2$, use
[Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.6](https://arxiv.org/pdf/1802.00085#page=6).
The lower bound $2k/(8\log(2k))$ for $\pi(2k;24,23)$
exceeds the upper bound $k(1+5/(2\log k))/(8\log k)$ for
$\pi(k;24,23)$ since $\log k>10$. Thus $q_k\le2k$ throughout
$k\ge263$.

If $w\ne5$, then $w^2/c\le3$ and $E\le3/D<3/k<25/q_k$.
For $w=5$ one has $d=D\equiv23\bmod24$. If $D$ is composite,
$D\ge5\ell>5k>q_k$. If it is prime, $D\ge q_k$. This proves
$E\le25/q_k$ for every long axis.

### Short axes

The following are the largest scaled excesses among short axes having
a prime factor greater than $k$. The last column gives an attaining
axis at $p\equiv1\bmod24$ and $(p/d)=-1$.

| $k$ | Maximum $E$ | $d$ |
|---|---:|---:|
| 5–22 | $25/23$ | 23 |
| 23–30 | $17/31$ | 31 |
| 31–46 | $25/47$ | 47 |
| 47–70 | $25/71$ | 71 |
| 71–78 | $17/79$ | 79 |
| 79–166 | $25/167$ | 167 |
| 167–190 | $25/191$ | 191 |
| 191–238 | $25/239$ | 239 |
| 239–262 | $25/263$ | 263 |
| $\ge263$ | $0$ | none |

Combining this table with the long-axis bound proves the asserted
upper bounds. The two exceptional intervals arise from
$17/31>25/47$ and $17/79>25/167$.

## 3. Sharpness

Let $P$ be 31 or 79 in the respective exceptional intervals, and
$q_k$ elsewhere. Then $P>k$. At each stage impose

$$
 (u,v)\equiv(1,1)\pmod P,\qquad
 (u,v)\equiv(1,0)\pmod{24},
$$

and $(u,v)\equiv(1,0)\bmod\ell$ at all primes $5\le\ell\le H$
other than $P$. Let $H\to\infty$, using Section 1 each time and
choosing $u\to\infty$. The terms modulo $P$ are $1,\ldots,k$, all
nonzero.

At each square position, meaning $( (i+1)/P )=1$, the limiting value
is $1/6$ by [the endpoint criterion, Section 6](tail.md).
At every nonsquare position the short-axis table provides the target
score if $P<300$. If $P\ge300$, take $w=5,\ b=(P+25)/24$.
Here $P\equiv23\bmod24$ implies $(-6/P)=-1$, so the congruence
holds and the score is $1/6+25/(6P)$. The upper bound for all pairs
with the same residue modulo 24 gives equality at every nonsquare
position, since position zero is a square. Formally one can pass to
any convergent subsequence of the bounded vectors to see the unique
limit.

It remains to exhibit opposite signs four places apart.

* For $5\le k\le8$, use 1 and 5 modulo 23.
* If $P=24a+23$ and $k\ge9$, take $n=(P+4)/3=8a+9$.
  Then $P-2n=n-4=8a+5$ and $n\le k$.
* For $P=31,79$, take $n=(P-4)/3$.
  Then $P-2n=n+4$, which is respectively 13 or 29 and at most $k$.

In the last two cases $(-2/P)=-1$ since $P\equiv7\bmod8$.
This proves attainment. The construction also allows every term to
be $1\bmod M$ for any prescribed $M$ coprime to $P$, by imposing
$(u,v)\equiv(1,0)\bmod M$. This applies to every fixed $M$ for
all sufficiently large $k$.

**Fixing the first and fifth positions.** For $k=69,70$ their signs
at 71 always agree. If $71\mid v$ this is immediate. Otherwise the
least positive residue of $u/v$ modulo 71 is at most $71-k\le2$
to avoid a zero. The possible pairs after division by $v$ are
$(1,5)$ and $(2,6)$, all entries squares modulo 71. Thus the proof
of the upper bound for $k=71$ still applies to these positions,
since the signs at every prime up to 71 agree. For attainment use
$(u,v)\equiv(2,1)\bmod79$ in the construction above. All residues
from $2$ to $k+1$ are nonzero, and $(2/79)=1$ while $(6/79)=-1$.

## 4. The period and the full finite-pattern test

The period four is necessary for a uniform vanishing bound on
unrestricted progressions. For any length impose
$(u,v)\equiv(1,6)\bmod24$ and $(u,v)\equiv(1,0)$ modulo all
other primes $\ell\ge5$ up to an increasing cutoff. Take a simultaneous
limit. Position zero has value $1/6$. Positions with residues 7 or 19
modulo 24 have residue 43 modulo 84 and score at least $5/21$.
Those with residue 13 have residue 29 modulo 56 and score at least
$3/14$. Thus every position whose index is nonzero modulo four differs
from position zero by at least $1/21$.

There is also a finite test for any proposed vector of values
$s_i\ge1/6$. Take $R=300$ if all equal $1/6$. Otherwise take
$R=R(t)$ from [the spectrum theorem](proof.md) for the smallest
target $t>1/6$. Put $L=\operatorname{lcm}(1,\dots,R)$.
The vector occurs if and only if there are residues $a,b\bmod L$
such that every $r_i=a+ib$ is a unit and the following tests hold.

* For $s_i>1/6$ require $S_R(r_i)=s_i$.
* For $s_i=1/6$ require $r_i\equiv1\bmod24$ and $(r_i/\ell)=1$
  at every prime $\ell\le R$ in the classes $13,17,19,23\bmod24$
  or the set $\{5,11,31,59,79\}$.

For necessity fix the residues along a subsequence and apply the
spectrum theorem and the endpoint criterion. For sufficiency extend
$(a,b)$ by $(1,0)$ at each new prime beyond $R$ up to an increasing
cutoff. Apply Section 1 and the same two criteria. In particular every
single cluster value occurs as a constant vector of arbitrary length,
using $b=0$ in the finite test.

## 5. Finite verification

Run [check_ap_step_four.py](check_ap_step_four.py) with Python 3.10
or later. It uses the standard library and needs no input.

```sh
python -B -O check_ap_step_four.py
```

The script implements the fixed-axis profile rule in
[Section 1 of the spectrum proof](proof.md). For each primitive
reduced block $A=\left(\begin{smallmatrix}2k&w\\w&2b\end{smallmatrix}\right)$
with determinant $d$, it scans the full kernel of $A$ modulo $d$.
Every label $h=-\operatorname{adj}(A)(v,u)^t$ lies in the kernel.
Conversely any integral representative $h$ of a kernel element gives
$(v,u)^t=-Ah/d$ integral with that label. The prime residue is
$-h^tAh/(2d)\bmod d$. Replacing $h$ by $h+dz$ preserves it because
$Ah\equiv0\bmod d$ and $z^tAz$ is even. In the primitive profile
this change shifts the last coordinate by an integral linear form
in $x,y$, preserving primitivity. Completion of squares bounds the coordinates
in each profile. Both orientations of every pair of distinct profiles
are checked. The script groups the resulting slopes by the signs and
residue in Section 2 and requires the scaled excess to be constant
in each group, including zero for every slope at most $1/6$.

The expected counts are 27,316 unit rows and 247 positive sign keys.
The script checks every row of the maximum table, the two short
witnesses for the period, the prime chain and the finite sign flips.
For a separate comparison, generate the table as in
[the replay guide](CHECKS.md) and append `--csv PATH_TO_SPECTRUM_CSV`
to the command. This compares every short-axis $m$ before taking
the maxima over axes. The computation uses the fixed-axis theorem
and makes no numerical assumption about how soon the prime
progressions in Section 1 first occur.

[ProgressionLocal](../../../lean/GrossCrossings/Directional/ProgressionLocal.lean)
checks divisibility of the step, equality of the symbols for smooth
integers and sign changes in the prime witnesses. The prime-pattern
theorem, finite maximum and limiting argument are separate inputs.
