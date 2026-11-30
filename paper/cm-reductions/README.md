# Common supersingular reductions of CM discriminants

Hiroki Sugishita, Forcus, Inc. • Research drafts, 1 December 2026. [日本語](README.ja.md)

Fix a prime $p>3$. Each label is a distinct negative fundamental discriminant $-d$, with $d<p$ and $p$ inert in its quadratic field. Do all the corresponding Hilbert class polynomials have a common root modulo $p$? The first paper gives a sharp rule for deciding this from the intersections of small subfamilies.

| Root sought | Result in the draft |
|---|---|
| A geometric root | It suffices to test every subfamily of at most five. Four can fail at $p=379$. |
| A root in the prime field | Four suffice uniformly. Three can fail at $p=1811$. |
| A root outside the prime field | Minimal obstructions have unbounded size as the prime varies. |

The companion paper studies the last question with $d\le C\sqrt p$. For each fixed $C>0$ and all sufficiently large primes, the test size increases from 2 to 3, 4 and 5 when $C$ strictly exceeds 10, 70 and 770, respectively. Its proof uses the rational distribution companion. The conditional sharpness assertions for three geometric windows in the first manuscript explicitly assume Schinzel's hypothesis H. The manuscripts use AI assistance and are open for independent mathematical review. Scholarly priority is unconfirmed.

| Manuscript | PDF | LaTeX |
|---|---|---|
| Common supersingular reductions of short CM discriminants | [Paper](common-cm-helly.pdf) | [Source](common-cm-helly.tex) |
| Nonrational common roots in a square-root window | [Paper](nonrational-cm-window.pdf) | [Source](nonrational-cm-window.tex) |
| Distribution of the first fundamental CM discriminant | [Paper](first-fundamental-cm.pdf) | [Source](first-fundamental-cm.tex) |
| The prime-field distribution and tails | [Paper](rational-working-paper.pdf) | [Source](rational-working-paper.tex) |
| CM lifts of specified cyclic isogenies | [Paper](cm-lifts-isogenies.pdf) | [Source](cm-lifts-isogenies.tex) |
| Directed CM recognition | [Paper](directed-cm-recognition.pdf) | [Source](directed-cm-recognition.tex) |
| Identification using positive CM labels | [Paper](positive-cm-identification.pdf) | [Source](positive-cm-identification.tex) |
| Discriminants shared by sampled types | [Paper](shared-cm-discriminants.pdf) | [Source](shared-cm-discriminants.tex) |
| Integral coefficient rows and Hecke action | [Paper](integral-cm-rows.pdf) | [Source](integral-cm-rows.tex) |
| First excess in ordinary norm counts | [Proof guide](ordinary-norm-excess.pdf) | [Source](ordinary-norm-excess.tex) |

At $p=137$, every pair from $-47,-111,-131$ has a common root outside the prime field, while the only root common to all three is $j=22$. The following reproduces the omission factors and the first primes for both the three-label and four-label examples. Use Python and `python-flint==0.9.0`. [Finite certificates](small-common-root-examples.ja.md) · [Verifier](verify-small-common-roots.py)

```text
python verify-small-common-roots.py --exhaustive
```

The [versioned release](https://github.com/sugish/gross-lattice-crossings/releases/tag/cm-research-2026-12-01) contains two downloadable archives. The evidence archive includes the full signed-norm proof, the companion working notes, and an offline verification driver. With the dependency above, run `python -B verify.py --extended --cm` from its extracted root. The census archive contains the least fundamental discriminants for all 8,710,678 types at the 6,540 primes from 5 through 65,521; complete independent class-polynomial comparisons cover 648,659 types. The data dictionary specifies censoring in later-minimum columns. [Third-party data and sources](PROVENANCE.md)

[Japanese research report](research-report.ja.pdf) · [Five-year research plan](gross-cm-program-2026-2031.ja.pdf)

The [initial programme](first-programme.ja.md) gives the questions posed before the collection was assembled. [Earlier finite pilots](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-five-year-pilots.zip) · [Earlier proof and data materials](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-followup-proofs.zip)

The [historical supplement](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-prior-research.zip) contains earlier work on initial shells, extreme types, shared prefixes and level-two examples. The archive has a standalone verifier and its own table of contents. [Earlier results in Japanese](earlier-results.ja.md)
