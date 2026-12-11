# A sharp degree bound for recognizing supersingular elliptic curves from endomorphism counts

Hiroki Sugishita

[Read the paper (fixed PDF), Theorem 1.1 on page 1](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.pdf) · [Standalone LaTeX source](sharp-recognition.tex)

Goren and Love showed that the full sequence of individual geometric endomorphism counts determines a supersingular elliptic curve up to Frobenius. Ogg's theorem on the cusp of $X_0(p)$ already gives the finite bound $g(X_0(p))=p/12+O(1)$ for the first disagreement. The recognition paper proves that degrees through $\lfloor(p+4)/15\rfloor$ suffice and classifies all primes of equality. The last degree is needed for every prime congruent to 11 or 14 modulo 15. These two classes have relative density $1/4$ among the primes, so the leading coefficient $1/15$ is sharp. [Comparison with previous bounds](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L68-L103)

One specific question for independent review concerns Lemma 3.1. If $p>5$ and two distinct maximal-order types share a saturated Gross plane, its Gram determinant is $4kp$ for an integer $k$. The proof excludes $k=2,3,4,5$ by showing that the commutator interchanges the two admissible local overorders and identifies their global types. Does that argument account for all saturated realizations? References to an earlier theorem giving the same sharp coefficient for the individual degree counts are also welcome. [Lemma 3.1 and proof](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L225-L322) · [Send a correction or reference](https://github.com/sugish/gross-lattice-crossings/issues)

The follow-up audit gives a second proof of the endpoint exchange in Lemma 3.1, reconstructs the 16 blocks of Table 1, and enumerates all 3,114,181 pairs for $p<4096$. It includes a one-command verifier, individual pair and type records, and a line-by-line map from the public source to the submitted version. [Independent audit and reproduction instructions](independent-audit/README.md)

## Reproduce the numerical proof

Run from this directory with Python 3.10 or later. The first two programs use only the standard library. Run the commands with assertions enabled.

~~~sh
python verify.py --csv reproduced.csv
python crosscheck.py --compare-csv reproduced.csv
~~~

The first program generates positive even ternary forms, counts primitive Gross vectors, and checks that the number of distinct signatures equals the independently known number of types. It compares all unordered pairs. The second uses a different enumeration by marked binary planes and directly counts four-variable norms. Both cover the 564 primes below 4096, 50,682 types, and 3,114,181 pairs. The short-axis classification also checks 1,530 marks and reduces the two exceptional pairs to discriminant $-15$.

[primes.csv](primes.csv) contains one row per prime. The columns give the prime, type count, latest first Gross difference, latest first order degree, number of maximizing Gross pairs, and number of those pairs whose two minima are 15. A prime with one type has zero for both maxima and both pair counts. With LF line endings the SHA-256 digest of the reproduced CSV is `e5f6ff31605b945312c580ec7c4f0c0e25fbe0e959674d07675e5051bbd6462e`.

## Independent data

For a comparison using the quaternion bases of He, Korpal, Tran and Vincent, download the pinned `cases_1_100.txt` file and pass its path to the second program. It verifies the file's SHA-256 after normalizing line endings, reads the order bases, and counts all four-variable norms through the degree cutoff. This checks 25 primes, 88 types, and 159 unordered pairs. [Pinned data](https://raw.githubusercontent.com/gkorpal/minimal-gross/031a3729ebe1c36d6a251f912abc9d4ea5fb057f/scripts/finite_cases/ref/cases_1_100.txt) · [HKTV paper](https://arxiv.org/abs/2503.03478v3)

~~~sh
python crosscheck.py --compare-csv primes.csv --hktv cases_1_100.txt
~~~

An additional program uses FLINT ring class polynomials to compute the Frobenius orbits from the curve side and compares all six columns with the included table. It also checks the Hasse invariant at five selected characteristics, including three primes above the small-prime range. The script declares its pinned dependency on python-flint 0.9.0 for `uv`.

~~~sh
uv run cm_crosscheck.py --compare primes.csv
~~~

## Typeset the article

The article uses `amsart` and an inline bibliography. With Tectonic, run

~~~sh
tectonic sharp-recognition.tex
~~~

The distributed PDF was built with Tectonic 0.17.0. For the deterministic build set `SOURCE_DATE_EPOCH=1795996800` in the environment and run `tectonic --untrusted -Z deterministic-mode sharp-recognition.tex`. The earlier manuscript gives the discriminant $-15$ lower-bound examples in Proposition 6.1. [Earlier manuscript](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf)
