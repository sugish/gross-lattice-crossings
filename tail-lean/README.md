# Lean checks for the lower tail

For each prime, take the largest first excess over ordered pairs of
Gross lattices. Divide by the prime and give all primes equal weight.
[The identification theorem](identification.md) proves weak convergence
and computes the closed lower tail using strict prime counts.
The error in its negative logarithm has both signs in every sufficiently
long logarithmic window. [Results and notation](results.md) give the
normalization and the role of the conductor imbalance.

| What to check | Source |
|---|---|
| Weak convergence and the residue fraction at every level above $1/6$ | [LawIdentification](LawIdentification.lean) |
| All 297 axes and the four prime counts for $x>20$ | [LawClosed](LawClosed.lean) |
| Atom locations and sizes, order types and the fixed-algebra hypothesis | [LawResults](LawResults.lean) |
| A single family of ramified algebras realizing the law for all maximal orders | [LawRamified](LawRamified.lean), [proof map](ramified.md) |
| Oscillation for the logarithm of the limiting probability | [LawActual](LawActual.lean) |
| At least $kT/\log T$ distinct surviving heights in $(T,2T]$ and $\Theta=1/2$ | [VerifiedZeros](VerifiedZeros.lean) |
| Passage from von Mangoldt weights to strict prime counts | [PrimeTransfer](PrimeTransfer.lean) |
| Why the primitive explicit formula suffices | [PIBridge](PIBridge.lean) |
| Ordinary prime-count error and uniform positive and negative proportions | [PrimeWindows](PrimeWindows.lean) |

The independent variable for oscillation is the log of the real cutoff $x$.
The prime limit defining the measure is taken first.

## Audit scope

Each row links the target list, its printed types and axioms, and a
separate replay in Lean's kernel. The dependency closures overlap.

| Targets | Types and axioms | Declarations replayed from an empty environment |
|---|---|---:|
| [39 on the prime-count oscillation](FinalAudit.lean) | [Output](records/theorems.txt) | [210,909](records/kernel.txt) |
| [67 on residue densities](LawAudit.lean) | [Output](records/density.txt) | [210,235](records/density-kernel.txt) |
| [24 on the lattice law, atoms and oscillation](LawResultAudit.lean) | [Output](records/identification.txt) | [214,999](records/identification-kernel.txt) |
| [14 on the ramified family and comparison of cutoffs](LawRamifiedAudit.lean) | [Output](records/ramified.txt) | [215,473](records/ramified-kernel.txt) |

Read the types for the scope of intermediate implications. The older
[route](GrossConclusion.lean) assumes an all-height character estimate.
The final route uses the primitive explicit formula at the heights it
actually needs. The [proof map](identification.md) distinguishes the
chosen family from an arbitrary prescribed family and gives independent
integer checks. The [norm check](ramified.md#independent-integer-check)
covers all 16,745 short-axis triples.

[KernelCheck](KernelCheck.lean) and [LawKernel](LawKernel.lean) traverse
the proof terms, reject unsafe or partial dependencies, and permit only
`propext`, `Classical.choice` and `Quot.sound`. Each driver compares the
replayed theorem types and universe parameters with the original ones.
These are local Lean 4.35.0 records. Repository CI builds the separate
Lean 4.33.1 project.

For the local cross-check we reused the first 155 compiled inputs after
checking their sources against the manifest. We rebuilt the remaining
59 modules in order in a separate directory without access to their
previous builds. All three audits in those modules reproduced the
recorded output. The command below rebuilds all 214 modules.

## Rebuild

This directory uses **Lean 4.35.0** (revision `eb6cafb7`) alongside
the lattice project's Lean 4.33.1. Use Python 3.10 or later and the
standard library. Prepare these three external checkouts.

* [grh-lean at 72fead10](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
  supplies the compact proof, with
  [mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).
  In its `grh-compact` directory run `lake exe cache get` and `lake build`.
* [The period-integral archive at 40e56bab](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab/src/Formalism/PeriodIntegrals)
  supplies the primitive explicit formula. Pass the directory containing
  `src/`. The script checks 87 source hashes and groups the files into
  12 modules, preserving original file boundaries. For Lean 4.35 it
  updates product comparisons, log derivative rewrites and pointwise
  evaluation of a product. The statement file is unchanged.
* [Zeta23 at 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23)
  supplies the zero counts. Pass the directory containing `Zeta23/`.
  The [port data](port.json) include local compatibility edits for 10 of 66
  inputs from Anthropic, PBC, under the [Apache 2.0 license](Zeta23-LICENSE).
  These cover additive normalization, measurability, composition of
  continuous functions and product identities.

Run the following from the repository root with the Lean 4.35.0 binary
directory first on PATH, or pass its executable via `--lean`.
Replace the three example paths. Use a new
output directory for each invocation.

```sh
python3 tail-lean/replay.py --rh /path/to/riemann-hypothesis \
  --zeta /path/to/formal-math/zeta23 --compact /path/to/grh-lean/grh-compact \
  --out /tmp/gross-tail-build --kernel
```

[replay.py](replay.py) has no download step. It reconstructs the sources,
including [the lattice bundles](LawGrid.md), [the short-axis tests](LawGridRows.md),
[the ramified comparison](law_grid_ramified.py)
and [the orbit certificate](make_orbit_data.py). It
checks [SHA-256 hashes in build order](sources.sha256) after UTF-8/LF
normalization, elaborates them, and runs the audit. Add `--prepare`
to stop after source checks. The optional `--compiled DIR` flag can be
repeated to search existing local Lean libraries and skip elaboration
of the dependencies. It trusts their correspondence with the sources.
Omit it to rebuild from source. Omit `--kernel` to skip the slower
proof-term replay. Some imported proofs have nonfatal linter warnings.
No change of the primary project's compiler is required.
