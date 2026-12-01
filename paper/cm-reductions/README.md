# Common supersingular reductions of CM discriminants

Hiroki Sugishita • Research drafts, 1 December 2026. [日本語](README.ja.md)

Fix a prime $p>3$. Each label is a distinct negative fundamental discriminant $-d$, with $d<p$ and $p$ inert in its quadratic field. Do all the corresponding Hilbert class polynomials have a common root modulo $p$? The first paper gives a sharp rule for deciding this from the intersections of small subfamilies.

| Root sought | Result in the draft |
|---|---|
| A geometric root | It suffices to test every subfamily of at most five. [Four can fail at $p=379$.](#geometric-roots-at-379) |
| A root in the prime field | Four suffice uniformly. [Three can fail at $p=1811$.](#prime-field-roots-at-1811) |
| A root outside the prime field | Minimal obstructions have unbounded size as the prime varies. |

The companion paper studies the last question with $d\le C\sqrt p$. For each fixed $C>0$ and all sufficiently large primes, the test size increases from 2 to 3, 4 and 5 when $C$ strictly exceeds 10, 70 and 770, respectively. Its proof uses the rational distribution companion. The conditional sharpness assertions for three geometric windows in the first manuscript explicitly assume Schinzel's hypothesis H. The manuscripts use AI assistance and are open for independent mathematical review. Scholarly priority is unconfirmed.

## Choose a manuscript

| Question | Manuscript | LaTeX |
|---|---|---|
| How many discriminants at a time decide the existence of a common root? | [Common supersingular reductions](common-cm-helly.pdf) | [Source](common-cm-helly.tex) |
| What changes when the root must lie outside the prime field and $d\le C\sqrt p$? | [Nonrational roots in a square-root window](nonrational-cm-window.pdf) | [Source](nonrational-cm-window.tex) |
| How large is the first fundamental discriminant for a typical type? | [Distribution of the first fundamental CM discriminant](first-fundamental-cm.pdf) | [Source](first-fundamental-cm.tex) |
| How does this distribution change over the prime field? | [Prime-field distribution and tails](rational-working-paper.pdf) | [Source](rational-working-paper.tex) |
| What if a particular cyclic isogeny must lift with the curve? | [CM lifts of specified isogenies](cm-lifts-isogenies.pdf) | [Source](cm-lifts-isogenies.tex) |
| Which fundamental discriminant first has more representations in one specified type than in another? | [Directed CM recognition](directed-cm-recognition.pdf) | [Source](directed-cm-recognition.tex) |
| Can the presence of CM labels identify a type? | [Identification using positive labels](positive-cm-identification.pdf) | [Source](positive-cm-identification.tex) |
| When do sampled types share a discriminant? | [Discriminants shared by sampled types](shared-cm-discriminants.pdf) | [Source](shared-cm-discriminants.tex) |
| What integral lattice do the CM coefficient rows generate, and how does Hecke act? | [Integral coefficient rows and Hecke action](integral-cm-rows.pdf) | [Source](integral-cm-rows.tex) |
| At what norm does one type first exceed another in ordinary representation counts? | [First excess in ordinary norm counts](ordinary-norm-excess.pdf) | [Source](ordinary-norm-excess.tex) |

## Families witnessing sharpness

### Geometric roots at 379

Take the five discriminants $-191,-239,-311,-319,-335$. Modulo 379 their five class polynomials have gcd 1. Omit any one and the gcd is an irreducible quadratic, so every four share a conjugate pair of roots. This is why the uniform geometric test needs five. [Five omission gcds and polynomial data](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/cm-reductions/common-cm-helly.tex#L109-L179)

### Prime-field roots at 1811

Take $-1092,-660,-420,-1716$. The full gcd is 1 modulo 1811. Omitting these discriminants in turn gives $X+1181$, $X+1206$, $X+141$ and $X+1559$. Every three thus share a root in the prime field. This is why the uniform prime-field test needs four. [Theorem 4 and its linear witnesses](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/cm-reductions/common-cm-helly.tex#L192-L198)

## An example in characteristic 137

At $p=137$, every pair from $-47,-111,-131$ has a common root outside the prime field, while the only root common to all three is $j=22$. From this directory, with Python and `python-flint==0.9.0`, run the verifier to factor the gcd after dropping each discriminant. Dropping $-47$, for instance, gives $(x-22)(x^2+30x+91)$ in $\mathbb F_{137}[x]$. It also checks the four-label example at $p=5101$. [All omission factors](small-common-root-examples.ja.md) · [Verifier](verify-small-common-roots.py)

```text
python verify-small-common-roots.py
```

Add `--exhaustive` to search the earlier primes and verify that 137 and 5101 are the first characteristics for the respective examples.

The [evidence archive](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-research-evidence-author-edition.zip) includes the full signed-norm proof, the companion working notes, and an offline verification driver. With the dependency above, run `python -B verify.py --extended --cm` from its extracted root. The [census archive](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-census-data.zip) contains the least fundamental discriminants for all 8,710,678 types at the 6,540 primes from 5 through 65,521. Independent class-polynomial comparisons cover 648,659 types. The data dictionary specifies censoring in later-minimum columns. [Evidence archive SHA-256](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-research-evidence-author-edition.sha256) · [Release and census checksums](https://github.com/sugish/gross-lattice-crossings/releases/tag/cm-research-2026-12-01) · [Third-party data and sources](PROVENANCE.md)

[Japanese research report](research-report.ja.pdf) · [Five-year research plan](gross-cm-program-2026-2031.ja.pdf)

The [initial programme](first-programme.ja.md) gives the questions posed before the collection was assembled. [Earlier finite pilots](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-five-year-pilots.zip) · [Earlier proof and data materials](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-followup-proofs.zip)

The [historical supplement](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-prior-research.zip) contains earlier work on initial shells, extreme types, shared prefixes and level-two examples. The archive has a standalone verifier and its own table of contents. [Earlier results in Japanese](earlier-results.ja.md)
