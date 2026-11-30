# A sharp degree bound for recognizing supersingular elliptic curves from endomorphism counts

Hiroki Sugishita, Forcus, Inc.

The counts of individual geometric endomorphisms of a supersingular elliptic curve through degree $\lfloor(p+4)/15\rfloor$ determine its Frobenius orbit. For every prime in the classes $11,14\bmod 15$ the last degree is needed. The article describes all additional primes of equality. [Manuscript (PDF)](sharp-recognition.pdf) · [Standalone LaTeX source](sharp-recognition.tex)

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
