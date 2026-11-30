# When do the two primitive counts tie at the larger minimum?

Consider two Gross lattices of nonconjugate maximal orders in $B_{p,\infty}$. Write $s<t$ for their minimum squared lengths, $L_s,L_t$ for the corresponding lattices, and $r^{\rm prim}_L(n)$ for the number of primitive vectors of norm $n$, counting both signs. We compare two conditions.

- **A.** At the larger minimum, $r^{\rm prim}_{L_s}(t)=r^{\rm prim}_{L_t}(t)$.
- **B.** In $L_s$ there exist independent primitive vectors $x,y$ of norms $s,t$ with $st-\langle x,y\rangle^2=4p$.

## What follows on paper

**A implies B if $st<8p$.** The right lattice has a shortest vector of norm $t$, which is primitive. A tie gives a primitive $y$ of that norm on the left. Choose any shortest vector $x$ on the left. The only primitive vectors on its line are $\pm x$, so $s<t$ makes $x,y$ independent. Their Gram determinant is a positive multiple of $4p$ and is at most $st<8p$. It must equal $4p$. This also shows that a tie is impossible if $st<4p$. At $st=8p$ the determinant bound also allows $8p$. [Gross-lattice area identity](../paper/geometry.tex)

**B implies A for every such pair.** The ingredient needed to turn existence into equality of counts is uniqueness up to sign in each small norm shell. This is the Gross-lattice form of a known embedding bound of Kaneko, also proved by Goren and Love. Here is the argument in this normalization. Suppose two independent vectors in one Gross lattice have the same positive norm $n$ and integer inner product $b$. Then $|b|<n$ and $4p\mid n^2-b^2$. Hence $n$ and $b$ have the same parity. The two positive integers

$$
u=\frac{n-b}{2},\qquad v=\frac{n+b}{2}
$$

satisfy $p\mid uv$ and $u+v=n$. Since $p$ is prime, $n\ge p+1$. Thus for $0<n\le p$ any two vectors of norm $n$ are collinear, and equal norm makes them equal up to sign. The primitive count is either zero or two. [Integrality of the pairing](../paper/linear.tex) · [Kaneko, Theorem 2′](https://doi.org/10.18910/11354) · [Goren–Love, Proposition 3.7 and Corollary 3.14](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-elements-of-prescribed-norm-in-maximal-orders-of-a-quaternion-algebra/38C319D739953D4006BBCEA06FC3F918)

If $t\le p$, B supplies a primitive vector on the left and minimality supplies one on the right. Both counts are exactly two. The minimum bound $t\le 2p^{2/3}$ gives $t<p$ for $p\ge11$. At the remaining primes $2,3,5,7$ there is only one maximal-order type, so no pair with $s<t$ arises. In particular $A\iff B$ when $s<t$ and $st<8p$. Only the forward implication used the product restriction. [Successive minima](../paper/geometry.tex) · [Voight, §25.4, Theorems 25.4.1 and 25.4.6](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_25)

## All 59 pairs at 89, 97 and 101

The program evaluates A and B separately. It counts the two primitive shells at $t$. To test B it takes the full Cartesian product of the signed primitive shells at $s$ and $t$ in the left lattice and computes each Gram determinant. The [per-pair CSV](minimum_ties.csv) records the two counts, both truth values, the number of signed witness pairs, one witness when available, and the first positive and negative primitive differences with their signed values. The differences use left minus right. [Type labels and completeness](extended_slow_pairs.md#how-the-lists-are-certified-complete) · [Verifier](minimum_ties.py)

| $p$ | A true, B true | A true, B false | A false, B true | A false, B false | Equal minima, separate | Largest $st$ among unequal minima |
|---:|---:|---:|---:|---:|---:|---:|
| 89 | 1 | 0 | 0 | 19 | 1 | 437 |
| 97 | 1 | 0 | 0 | 9 | 0 | 460 |
| 101 | 0 | 0 | 0 | 27 | 1 | 480 |
| **Total** | **2** | **0** | **0** | **55** | **2** | |

Every unequal-minimum pair in the table satisfies $st<8p$. The 55 pairs with both conditions false have counts $(0,2)$ at $t$. The other two have counts $(2,2)$, with four signed witness pairs in each case. There are no disagreements in this sample.

| $p$ | Shorter, longer type | $(s,t)$ | Absolute inner product | First positive | First negative |
|---:|---|---|---:|---|---|
| 89 | 6, 7 | $(19,23)$ | 9 | $+2$ at 19 | $-2$ at 31 |
| 97 | 3, 5 | $(19,23)$ | 7 | $+2$ at 19 | $-2$ at 39 |

The equal-minimum pairs both have two representations on each side at norm 15. In increasing type-label order, the pair $(4,5)$ at 89 has its first positive and negative differences at 24 and 27 with values $+2,-2$. The pair $(6,7)$ at 101 has them at 27 and 28 with the same values. The CSV leaves A and B blank for these rows because neither lattice has a strictly smaller minimum.

To reproduce the counts with Python 3.9 or later, run `python examples/minimum_ties.py --check` from the repository root. Omitting `--check` prints all 59 rows.

<a name="a-square-test-for-the-next-range"></a>
<a name="lemma-square-criterion"></a>

## A square criterion for area equality

**Hypotheses.** Let $p$ be prime. Let $L_s,L_t$ be the Gross lattices of two distinct maximal-order types in $B_{p,\infty}$, with minimum squared norms $s<t\le p$. Assume A, meaning that the two lattices have the same number of primitive vectors of norm $t$, counting both signs.

**Lemma (square criterion).** There exist independent primitive vectors $x,y\in L_s$ of norms $s,t$ with Gram determinant $4p$ (condition B) if and only if $st-4p=c^2$ for some integer $c\ge0$.

**Proof.** For a witness $x,y$ to B, take $c=|\langle x,y\rangle|$. The pairing is integral and the Gram determinant is $4p$, so $st-4p=c^2$.

Conversely, suppose $st-4p=c^2$ with $c\ge0$. A shortest vector in $L_t$ is primitive, so A gives a primitive $y\in L_s$ of norm $t$. Choose a shortest vector $x\in L_s$. The only primitive vectors on its line are $\pm x$, so $s<t$ makes $x$ and $y$ independent. Write $a=|\langle x,y\rangle|$. The area identity gives $4p\mid st-a^2$, hence $a^2\equiv c^2\pmod{4p}$. Independence gives $a<\sqrt{st}$, and $c^2=st-4p<st$. Thus $0\le a,c<\sqrt{st}<p$. Reducing the congruence modulo four shows that $a$ and $c$ have the same parity. [Gross-lattice area identity](../paper/geometry.tex)

If $a\ne c$, the integers $|a-c|/2$ and $(a+c)/2$ are both positive and smaller than $p$. Their product is $|a^2-c^2|/4$, a multiple of $p$, contradicting primality. Thus $a=c$, and the pair $x,y$ has Gram determinant $4p$. This includes $c=0$, when the two vectors are orthogonal. $\square$

Together with the earlier implications B $\Rightarrow$ A and A $\Rightarrow$ B when $st<8p$, the criterion decides B at a tie throughout $s<t\le p$. [Both implications](#what-follows-on-paper)

In the first band $8p\le st<12p$, a tie can only give determinant $4p$ or $8p$. None of the 57 unequal-minimum pairs above reaches this band. At $p=163$ there is a tie with $(s,t)=(36,39)$. Each type has exactly two primitive vectors of norm 39, and all four signed pairs on the left have determinant $8p=1304$. Here $st-8p=10^2$, while $st-4p=752$ lies strictly between $27^2$ and $28^2$. [Nine-point hand certificate](https://github.com/sugish/gross-lattice-crossings/blob/cc29854/examples/p163-hand-certificate.md)

From the repository root, run `python examples/verify_area_separation.py` to verify this example with integer arithmetic. The bounded search that locates the pair is included in [find_area_separation.py](find_area_separation.py).
