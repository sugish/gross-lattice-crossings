# Independent checks of the sharp recognition bound

The recognition paper bounds the first degree at which two nonconjugate maximal orders have different numbers of endomorphisms. Three steps in the proof can be checked separately. The first is a mathematical argument. The other two have exact, executable checks. The author used Codex to develop these checks; “independent” refers to the alternative arguments and algorithms.

| Step in the submitted paper | What to check | Evidence |
|---|---|---|
| Lemma 3.1 | For $p>5$, a plane saturated in the Gross lattices of two distinct maximal-order types has Gram determinant at least $24p$. | [Proof reconstruction](common-plane.md), including the middle local order at $k=4$ and the one rational element that exchanges the endpoints. |
| Sections 4–5, Table 1 | For $p\ge4096$, exactly 16 primitive reduced binary blocks survive the bound. Only $(d,p\bmod d)=(15,11),(15,14)$ have two orbits. | [Reduction and orbit counts](enumeration.md#the-sixteen-binary-forms) · [Table verifier](independent_table.py) |
| Section 6 | At each of the 564 primes $p<4096$, every type and every unordered pair is accounted for. The first Gross norm and the first ordinary degree are computed separately for all 3,114,181 pairs. | [Type count and pair verification](enumeration.md#every-pair-in-characteristics-below-4096) · [Prime-by-prime results](results/prime-summary.csv) |

## Reproduce the numerical results

From the repository root, run with standard Python 3.10 or later, in ordinary mode with assertions enabled. All inputs are included in the checkout. The first command checks the public source versions. The second recomputes both numerical results and compares them to the archived tables.

```sh
python paper/recognition/independent-audit/check_versions.py
python paper/recognition/independent-audit/run.py
```

Table 1 alone can be checked with `python paper/recognition/independent-audit/independent_table.py`. Expect 120 reduced blocks, 99 primitive blocks, 16 candidates, and 71 orbits at 69 distinct pairs $(d,r)$. The finite check independently produces 50,682 types. All 564 prime rows agree with the six published columns. At $p\ge5$ the sets of all 50,680 primitive norm prefixes also agree with the original certificate before any pairs are aggregated. The remaining primes, 2 and 3, each have one type and an empty prefix. Intermediate tables are written to `generated/`. [GitHub Actions runs](https://github.com/sugish/gross-lattice-crossings/actions/workflows/recognition-audit.yml)

## Inspect one pair

At $p=59$ the maximizing pair has a common minimum of 15 and first differs at Gross norm 16. Its endomorphism counts through degree four are $(2,0,0,6)$ and $(2,0,0,8)$. Use the following files to repeat this comparison at any prime.

| File | How to use it |
|---|---|
| [Prime summaries](results/prime-summary.csv) | Look up the type count, the two maxima, their multiplicities, and one pair attaining the Gross maximum. |
| [All pairs (CSV, gzip)](results/all-pairs.csv.gz) | Each row records the prime, two type IDs, the first Gross norm $h$, and the first ordinary order degree $m$. Every row satisfies $h\in\{4m-1,4m\}$. |
| [Type signatures and witnesses (CSV, gzip)](results/type-signatures.csv.gz) | Join on `p,type_id`. The row gives the primitive norms through $\lfloor(4p+4)/15\rfloor$, the ordinary counts starting at degree 1, the true minimum, and the six entries of a witness matrix $M$ in the order $11,22,33,12,13,23$. Its Gross Gram matrix is $\operatorname{adj} M$. IDs are assigned within each prime by sorting the primitive norm lists. |

## Correspondence with the submitted version

The public mathematical reference is commit [`914f6a12`](https://github.com/sugish/gross-lattice-crossings/tree/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition). The table below maps its TeX lines to the corresponding lines in the submitted source. Each range was compared line by line. Submitted lines 630–631 add a credit for assistance with the verification code.

| Passage | Fixed public source | Submitted TeX |
|---|---|---:|
| Lemma 3.1 and its proof | [229–322](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L229-L322) | 232–325 |
| Geometric reduction | [324–452](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L324-L452) | 327–455 |
| Integral parametrization, Table 1 and exceptions | [453–617](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L453-L617) | 456–620 |
| Finite primes, opening | [618–626](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L618-L626) | 621–629 |
| Finite primes, completeness test and pair results | [627–723](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L627-L723) | 632–728 |

The submitted TeX has SHA-256 `7ba048452484b3f93c1154e2c6b0b37a46b8db8b6c877e4e112bb602a1b0e650`. The public [reference program](../verify.py) and [reference table](../primes.csv) are byte-for-byte identical to their submitted counterparts. A reader with the submitted TeX can pass its path to [the version checker](check_versions.py) to verify both the file digest and all five ranges. The checker accepts LF and CRLF checkouts.
