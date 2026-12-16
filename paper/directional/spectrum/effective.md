# An exact threshold test at a specified prime

The [limit law](README.md) has an atom at $7/40$. Can one decide which
side a particular prime falls on, with the bounded correction included?

**Proposition.** For every prime $p\ge3\,000\,000\,000$ one can decide
whether $40B(p)>7p$ using only axes of minimum at most 720. In the
affirmative case these axes determine the exact value of $B(p)$.
The affirmative case has limiting prime frequency $1-3/2^{28}$.
This last statement is asymptotic. The test itself has a uniform
lower cutoff on $p$.

## Computation

From this directory, using standard Python 3.10 or later, run

```sh
python3 -B -O predict.py 3000000109
python3 -B -O check_effective_examples.py
```

The [predictor](predict.py) returns JSON. For the first command it gives
$B(p)=872727308$ at minimum 55, with $m=4$, $T=14$ and $55B=16p+196$.
It gives two even polar matrices, a primitive vector and signed counts
2 and 0. Take adjugates to obtain the Gross Gram matrices.
The final shell is recounted by solving the quadratic in the last
coordinate. The proof of first occurrence and maximality uses the
profile comparison below.

An input up to $10^{13}$ is tested by trial division. Above this size
the flag `--certified-prime` requires an **external proof of primality**.
The flag alone provides no evidence of primality. When the winning
slope is below the cutoff, the returned upper bound is strict relative
to $7p/40$. Any reported fixed-axis slope then refers only to the
range through 720.

## Proof

Put $(R,t,A)=(720,7/40,120)$ or $(732,32/183,122)$, so
$t=1/6+1/A$ and $R=6A$. Write $U=9p^{2/3}/4$. For $d>R$,
[the uniform estimate](proof.md#2-uniform-truncation) gives $d\le U$ and

$$
 h^+(X,Y)/p\le 1/6+6/d+d/p<t.
$$

Indeed $6/d+d/p$ is convex on $[R+1,U]$. The left endpoint is at most
$6/(R+1)+(R+1)/(3\cdot10^9)<1/A$. At $U$ use
$U\ge2250000$ and $U/p\le9/4000$, again giving a strict inequality.

Now $p>R^3$. For $d\le R$ either the excess occurs by $d$ or the
[fixed-axis argument](proof.md#1-fixed-axes-and-the-residue-test) gives

$$
 h^+(X,Y)/p=s+\frac{T^2}{dp},\qquad
 s=\frac{4m}d,\qquad
 0<\frac{T^2}{dp}<\frac{R^2}{32p}.
$$

Distinct slopes differ by at least $4/R^2$. If $s\ne t$ their
separation is at least $1/(R\operatorname{den}(t))$. Both lower
bounds exceed $R^2/(32p)$ for each displayed triple. Thus one first
maximizes the slope and then $T^2/d$ among its ties. A slope of
exactly $t$ yields a ratio strictly above $t$. This proves the numerical
test. At $7/40$ the mass strictly below the threshold is $3/2^{28}$,
giving the asserted frequency by [the endpoint convention](tail.md#which-side-of-an-atom).

Two optional shortcuts are used in `predict.py`. A minimum $d$ must
be 0 or 3 modulo 4 by the determinant of its polar block. Also $-d$
cannot be a square modulo $p$ by the [local obstruction](../limits/README.md).
Once $d\ge300$, the bound on possible slopes is $1/6+6/d$.
The search stops only when this is **strictly** smaller than the
current best score, so equal slopes are compared with their corrections.

## Two 48-digit primes

Let $F$ be the product of the following primes and put $p_k=1+8kF$.

```text
3 7 11 31 59 79 13 17 19 23 37 41 43 47 67 71 167 191 239 263 311 359 383 431 479
```

| $k$ | $d$ | $m$ | $T$ | Ordered comparisons through 732 | Exact answer |
|---:|---:|---:|---:|---:|---|
| 79 | 160 | 7 | 66 | 2,534 | $40B(p_k)=7p_k+1089$ |
| 16 | 183 | 8 | 71 | 2,166 | $183B(p_k)=32p_k+5041$ |

The first slope is $7/40$. The reverse direction has the same slope
with $T=34$ and a smaller correction. In the second example no score
reaches $7/40$. The extra twelve axes and the second cutoff prove the
exact answer below that threshold as well.

[check_effective_examples.py](check_effective_examples.py) verifies
primality with base 2. Every prime factor of $p_k$ would have to be
1 modulo $F$, and $F^2>p_k$. It constructs the profiles independently
of the predictor, using representatives of the gluing column modulo
the polar block, signed residues and no early exits. It compares both
answers with the predictor. The global argument still uses the same
fixed-axis theorem.

[LargePrimes.lean](../../../lean/GrossCrossings/Directional/LargePrimes.lean)
checks both primes independently by Lucas's criterion with base 29.
[EffectiveHead.lean](../../../lean/GrossCrossings/Directional/EffectiveHead.lean)
proves the numerical comparisons at 720 under the stated geometric
and profile bounds. The 732 extension is on paper with rational checks.
The enumeration of the lattice pairs is outside Lean.
