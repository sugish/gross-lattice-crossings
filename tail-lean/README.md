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

The [14 statements on maximal orders](LawRamifiedAudit.lean) include the
norm certificate, the comparison of cutoffs and the existence of a family
valid for all real thresholds. See the [audit output](records/ramified.txt).
The [independent integer check](ramified.md#independent-integer-check)
covers all 16,745 short-axis norm certificates.

The [24 lattice and distribution statements](LawResultAudit.lean) include
the final identification and oscillation theorems. Read the
[theorem types and axiom output](records/identification.txt).
The [67 arithmetic statements](LawAudit.lean) check the density of the
explicit residue test. See their [audit output](records/density.txt)
and [kernel replay](records/density-kernel.txt).
For the independent integer checks and the distinction between order types
and a prescribed rational algebra see the [proof map](identification.md).

The [39 statements](FinalAudit.lean) include intermediate implications.
Check the printed *types* in the [audit output](records/theorems.txt).
The older [route](GrossConclusion.lean) assumes an all-height character
estimate. The final route uses the primitive explicit formula at the
heights it actually needs. The only permitted axioms are Lean's
`propext`, `Classical.choice` and `Quot.sound`.
The [replay record](records/kernel.txt) reports 210,909 reachable
declarations. [KernelCheck](KernelCheck.lean) and [LawKernel](LawKernel.lean)
reject unsafe or partial dependencies and compare the theorem types
after replay in an empty environment using Lean's own kernel.
These are local verification records.
The ordinary repository CI runs a different Lean project.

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
