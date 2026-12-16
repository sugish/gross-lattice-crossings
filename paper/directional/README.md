# The first excess in a Gross lattice and the sharp constant 8/23

**Hiroki Sugishita · Research draft · 16 December 2026**

[Paper (6 pages)](directional.pdf) · [Main source](directional.tex) · [Short-axis proof](short.tex) · [Reproduction guide](CHECKS.md) · [Prime-by-prime results](by-prime.csv)

For an ordered pair $(X,Y)$ of Gross lattices of distinct maximal-order types, let $h^+(X,Y)$ be the least positive norm at which $X$ has more primitive representations than $Y$. Both signs count. Let $B(p)$ be the largest $h^+$ in characteristic $p$, with value zero for a single type.

**In characteristic 4099** the two lattices of minimum 23 illustrate why direction matters.

| Norm | Primitive count in the type with larger second minimum | Primitive count in the other type |
|---|---:|---:|
| 23 | 2 | 2 |
| 715 | 0 | 2 |
| 1431 | 2 | 0 |

Up to its second minimum, each lattice has just one primitive sign pair on its shortest line. The two second minima are $(4p+7^2)/23$ and $(8p+11^2)/23$. The example attains the general upper bound.

## The result

For every prime $p$ the draft proves $23B(p)\le8p+121$. Equality holds exactly at primes $p>5$ congruent to 5 modulo 23. The integer bound with a floor is attained also at primes congruent to 22 modulo 23.

* For $p>7$ nonsquare modulo 23 the exact answer is $(8p+t^2)/23$, where $1\le t\le11$ and $t^2\equiv-8p\pmod{23}$.
* For $p>7$ square modulo 23 the answer is strictly below $8p/23$ except for $B(29)=11$. At the ramified prime, $B(23)=8$.
* The proof for $p\ge4096$ alone gives $\limsup B(p)/p=8/23$ over the primes. It does not determine the lower limit.

## Related work on the lower limit

The separate [limit notes](limits/) prove a lower limit of $1/6$ and
construct infinitely many cluster values. The [verification guide](limits/CHECKS.md)
explains which parts are in Lean. These results are separate from the six-page PDF.

The [full distribution](spectrum/) has 39 atoms at or above $7/40$
and five prime-indexed families below. Its only accumulation point
is $1/6$. [Proof](spectrum/proof.md) · [Replay and Lean scope](spectrum/CHECKS.md)

## Reading and checking the argument

1. **Sections 2–3.** If the other lattice represents two of the chosen norms, the two inner products agree up to sign under the product bound. The marked order of index 1, 2 or 3 determines the type. A short projected basis then suffices for all first minima at least 47. In Lemma 2.1 it matters that the hypothesis is on the product of the norms, even when one norm exceeds $p$.
2. **Section 4.** A short axis leaves nine candidate binary blocks. Congruences at 3, 4 and 8 separate the alternatives at determinants 15, 20 and 32. Only determinant 23 gives the two competing types at the threshold.
3. **Section 5.** Below 4096 two routes check all 564 primes. The first uses certified type representatives. The second generates matrices and compares the number of distinct supports with the type number. The [guide](CHECKS.md) explains their shared inputs.

The [earlier crossing paper](../gross-lattice-crossings.pdf) gives a Fourier bound of $400p$. The [recognition paper](../recognition/sharp-recognition.pdf) studies the first disagreement in either direction, measured in endomorphism degrees. Their releases, DOIs and Lean statements retain their original scope. This draft has been checked internally. [The matrix proof in Lean](limits/matrix.md) now verifies the upper limit, the sharp bound for primes $p\ge138240$ and its equality classes. The order correspondence and small-prime checks remain separate. The draft has not been externally refereed.

To build, run **tectonic directional.tex** in this directory. The finite certificates use Python separately.
