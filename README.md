<a name="primitive-representation-counts-of-gross-lattices-cross-at-linear-norm"></a>

# Supersingular elliptic curves and Gross lattices

Through what degree must we count endomorphisms to identify a supersingular elliptic curve? In characteristic 59 the curves with $j=48$ and $j=28$ have identical counts through degree 3. At degree 4 the first has **eight** endomorphisms and the second has **six**. For every prime $p$, the counts of individual geometric endomorphisms through degree $\lfloor(p+4)/15\rfloor$ determine the Frobenius orbit of $j$. The last degree is necessary for every prime congruent to 11 or 14 modulo 15. [Degree counts and proof](#recognition-from-endomorphism-counts)

[日本語の概要](#japanese-summary)

## Research questions

| Question | Result in the manuscript | Reproduce | Version to cite |
|---|---|---|---|
| How many degrees identify a curve up to Frobenius? | The sharp uniform cutoff is $\lfloor(p+4)/15\rfloor$. [Theorem 1.1](https://github.com/sugish/gross-lattice-crossings/blob/2d04a608346e7e75f570191cb63ddd61a33fede1/paper/recognition/sharp-recognition.tex#L52-L68) | [Finite proof and independent checks](paper/recognition/README.md#reproduce-the-numerical-proof) | [Recognition paper](https://github.com/sugish/gross-lattice-crossings/blob/2d04a608346e7e75f570191cb63ddd61a33fede1/paper/recognition/sharp-recognition.pdf) |
| When does each of two distinct maximal-order types first have more primitive Gross vectors than the other? | Both directions occur by norm $400p$. [Theorem 5.3](https://github.com/sugish/gross-lattice-crossings/blob/f144e1d83e03f86ba32c806b60e789fe2c42932b/paper/linear.tex#L149-L157) | [Crossing examples](examples/README.md) · [Lean scope](lean/README.md) | [Revised crossing paper](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf) |
| How large can the least absolute discriminant of a CM lift with maximal quadratic order be? | For the worst such minimum $M(p)$ in characteristic $p$, the upper and lower limits of $M(p)/p$ over primes are $3/8$ and $0$. | [Two finite checks](paper/fundamental-cm/draft.md#finite-verification-and-review) | [Least-discriminant draft](https://github.com/sugish/gross-lattice-crossings/blob/93e095b7b92a118419b3dc65d5d17cb4dbef2dab/paper/fundamental-cm/draft.md) |
| How many CM discriminants must be tested together to decide if they all share a reduction? | Take distinct negative fundamental discriminants of absolute value below $p$, with $p>3$ inert in each field. Test all subfamilies of size at most five for a geometric root, or at most four for a prime-field root. Both bounds are sharp. | [Small examples and verifier](paper/cm-reductions/README.md#an-example-in-characteristic-137) | [Common-reductions draft](https://github.com/sugish/gross-lattice-crossings/blob/684a10b7b9f798eda7ad6137a533d1427b11a88e/paper/cm-reductions/common-cm-helly.pdf) |

**A common CM root in characteristic 137.** Any two of the Hilbert class polynomials for $-47,-111,-131$ share a root outside $\mathbb F_{137}$. The only root common to all three is $j=22$, in the prime field. The gcd of all three is $x-22$. Each pair has an additional irreducible quadratic factor in common. [Reproduce the factors](paper/cm-reductions/README.md#an-example-in-characteristic-137) · [CM research catalogue](paper/cm-reductions/README.md)

## Recognition from endomorphism counts

Goren and Love showed that the full sequence of endomorphism counts determines the Frobenius orbit. The recognition paper gives a finite cutoff, describes every prime at which it is attained, and proves that its asymptotic coefficient $1/15$ is optimal. Endomorphisms over $\overline{\mathbb F}_p$ are counted individually in each positive degree. The orbit consists of the values $j$ and $j^p$, which coincide when $j$ lies in $\mathbb F_p$. [Goren–Love, Theorem 1.3](https://doi.org/10.4153/S0008414X24000592) · [Recognition paper and verification guide](paper/recognition/README.md)

**Degree 4 in characteristic 59.** The two curves below have the same counts in degrees 1 through 3. The two extra endomorphisms for $j=48$ in degree 4 have trace zero. [Calculation of the degree counts](https://github.com/sugish/gross-lattice-crossings/blob/2d04a608346e7e75f570191cb63ddd61a33fede1/paper/recognition/sharp-recognition.tex#L198-L219)

| $j$ | Degree 1 | Degree 2 | Degree 3 | Degree 4 |
|---|---:|---:|---:|---:|
| 48 | 2 | 0 | 0 | 8 |
| 28 | 2 | 0 | 0 | 6 |

The proof links the two papers. If $h$ is the first norm where the primitive counts of two Gross lattices differ, the first differing endomorphism degree is exactly $\lceil h/4\rceil$. For the pair above, $h=16$. The large-prime proof uses a classification of common short vectors. At the primes below 4096 the finite certificate compares all 3,114,181 unordered pairs of types. [Proof of the degree bound](paper/recognition/sharp-recognition.tex) · [Per-prime data](paper/recognition/primes.csv)

## The general upper bound

### Contribution and relation to earlier work

Chevyrev and Galbraith gave a linear bound for a prescribed direction under a successive-minima hypothesis. Fung and Kane proved eventual occurrence of both signs for every pair. The crossing paper gives an explicit uniform bound of $400p$ for all pairs. It also constructs infinitely many pairs with equal counts at every norm below $4p/15$, showing that a linear search range is necessary. [Chevyrev–Galbraith, §5](https://arxiv.org/html/1301.6875#S5) · [Fung–Kane, §3](https://arxiv.org/html/1511.02082#S3) · [Comparison with general sign-change bounds](paper/prior.tex)

### The first crossings, verified in Lean

**Norms 16 and 19 in characteristic 59.** Types 5 and 6 tie through norm 15. The difference in primitive vector counts (type 5 minus type 6) is $+2$ at norm 16 and first becomes negative at 19, where it is $-2$. Both vectors $v$ and $-v$ count. [Type labels and exact counts](examples/README.md)

![First differences for the two Gross lattices at p = 59, positive at norm 16 and negative at norm 19.](figures/first-crossings-p59.png)

For $p\ge59$, Proposition 6.1 constructs a pair with common minimum 15 in each progression below. Lean checks the first crossings of these explicit families, their realization by maximal orders and the linear lower bound. [Explicit orders and first crossings](lean/GrossCrossings/Proposition61.lean) · [Local classification](lean/GrossCrossings/LocalClassification.lean) · [Lower bound](lean/GrossCrossings/LinearLowerBound.lean)

| $p\bmod 15$ | First norm with positive difference | First norm with negative difference |
|---|---|---|
| 14 | $(4p+4)/15$ | $(4p+49)/15$ |
| 11 | $(4p+1)/15$ | $(4p+16)/15$ |

### How the proof works

The proof applies the same radial weight to both lattices. Its Fourier transform vanishes along a shortest line in each dual lattice. Lemma 5.1 bounds the contribution from the remaining dual points. The construction of the weight and the uniform Fourier estimate are proved on paper. [Linear bound](paper/linear.tex) · [Second derivation of the dual estimate](paper/proof-review.md)

### The amplification step, verified in Lean

With a sufficiently short common represented norm, Lemma 5.2 turns one ordinary count difference into many differences of the same sign. Lean verifies the amplification lemma under its arithmetic hypotheses and the final deduction of the primitive signs from the stated inputs, including the common-weight estimate. [Precise hypotheses and Lean proofs](lean/README.md) · [Fixed Lean deduction](https://github.com/sugish/gross-lattice-crossings/blob/e725329e9330b719a372f23501d5ba1f95af68df/lean/GrossCrossings/AllPairsReduction.lean#L185-L196)

## Check the examples

From the repository root, Python 3.9 or later reproduces the primitive crossing tables for seven primes.

~~~sh
python examples/crossings.py --check
python examples/extended_slow_pairs.py --check
~~~

For the recognition theorem, run the numerical proof and the independent four-variable enumeration with Python 3.10 or later. The first command writes a fresh table in the current directory. [Recognition checks, independent CM data and PDF build](paper/recognition/README.md) · [Crossing examples and data](examples/README.md)

~~~sh
cd paper/recognition
python verify.py --csv reproduced.csv
python crosscheck.py --compare-csv reproduced.csv
~~~

## Review and citation

For curve recognition, cite Hiroki Sugishita, *A sharp degree bound for recognizing supersingular elliptic curves from endomorphism counts*, November 30, 2026. For crossings, cite *Primitive representation counts of Gross lattices cross at linear norm*, revised November 30, 2026. Release v1.1.0 contains the earlier $1369p$ bound. [Fixed recognition paper](https://github.com/sugish/gross-lattice-crossings/blob/2d04a608346e7e75f570191cb63ddd61a33fede1/paper/recognition/sharp-recognition.pdf) · [Fixed $400p$ crossing paper](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf)

The manuscripts and checks were developed with AI assistance. Independent expert review is open. For the crossing paper, one specific question is whether the second successive minimum and the lattice-point estimate in Lemma 5.1 give the claimed uniform error for both dual lattices. Reports of an earlier theorem with the same hypotheses and conclusion are welcome. [Lemma 5.1](https://github.com/sugish/gross-lattice-crossings/blob/3a03193a9886278cebdd6ae57e475ce8fe8bed55/paper/linear.tex#L22-L89) · [Crossing literature comparison](paper/prior-work-check.md) · [Report a correction or reference](https://github.com/sugish/gross-lattice-crossings/issues)

<a name="日本語の概要"></a>

## Japanese summary

**曲線の識別。** 標数 $p$ の超特異楕円曲線について、代数閉包上の自己準同型を次数ごとに個別に数えます。Goren–Love の全次数での識別に対し、識別論文は次数 $\lfloor(p+4)/15\rfloor$ までで $j$ 不変量のフロベニウス軌道が決まることを示します。$p\equiv11,14\pmod{15}$ のすべての素数で最後の次数が必要です。$p=59$ では $j=48,28$ の個数が次数1〜3で一致し、次数4で8個と6個に分かれます。[主定理・固定版](https://github.com/sugish/gross-lattice-crossings/blob/2d04a608346e7e75f570191cb63ddd61a33fede1/paper/recognition/sharp-recognition.pdf) · [有限部分の証明と検算](paper/recognition/README.md)

**格子の交差。** 異なる二つの極大整環型の Gross 格子を比べると、原始ベクトルの個数でそれぞれが相手を初めて上回るノルムは、いずれも $400p$ 以下です。$p=59$ の例では16と19です。Lean は明示的な族の初回ノルム、増幅補題、所定の入力からの最終還元を検証し、共通の重みを用いる解析評価は論文で証明しています。[現行の交差論文・固定版](https://github.com/sugish/gross-lattice-crossings/blob/6027545223c0c3a4541216e01910638a0517a0e0/paper/gross-lattice-crossings.pdf) · [旧 $1369p$ 版](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.1.0) · [Lean の検証範囲](lean/README.md)

**最初の CM 持ち上げ。** 各曲線について、虚二次体の整数環全体による CM 持ち上げのうち、判別式の絶対値が最小のものを考えます。その最小値を標数 $p$ の全曲線で最大化した $M(p)$ について、$M(p)/p$ の上極限は $3/8$、下極限は $0$ です。[証明草稿・固定版](https://github.com/sugish/gross-lattice-crossings/blob/93e095b7b92a118419b3dc65d5d17cb4dbef2dab/paper/fundamental-cm/draft.md) · [検算手順](paper/fundamental-cm/draft.md#finite-verification-and-review)

**共通 CM 還元。** $p>3$ とし、絶対値が $p$ 未満の相異なる負の基本判別式を選び、対応する各虚二次体で $p$ が惰性とします。共通の幾何根は5個以下の全部分族、共通の素体上の根は4個以下の全部分族を検査すれば判定でき、どちらの上限も鋭いです。たとえば標数137で判別式 $-47,-111,-131$ のどの二つにも素体の外に共通根がありますが、三つすべてに共通するのは素体上の $j=22$ だけです。[例の因数分解と検算](paper/cm-reductions/small-common-root-examples.ja.md) · [日本語の研究目録](paper/cm-reductions/README.ja.md)

以上は公開研究原稿に記載した結果です。外部査読と文献上の優先権の確認は未了です。
