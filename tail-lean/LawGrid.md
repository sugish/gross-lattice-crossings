# The Gross lattice reduction in Lean 4.35

The original Lean 4.33.1 tree is preserved. The [generator](law_grid.py)
checks its [input manifest](law-grid-sources.sha256) and produces eight
modules for the Lean 4.35.0 environment of the prime-count proof.
The input hashes are SHA-256 of UTF-8 source text with line endings
normalized to LF and the initial BOM omitted, if present.

## Scope

With `import LawGridH`, the namespace
`GrossCrossings.Directional.GrossBridge` provides three versions of
the reduction for every real $x>20$. First take all sufficiently small
positive $\delta$, then all sufficiently large primes $p$ for that
$\delta$. The test on the ratio is

$$
 B(p)/p \le 1/6+1/(6x)+\delta.
$$

The reduction identifies it with absence of both `ShortHit p x δ` and
`LongCondition p x`. The statement makes no assertion at $\delta=0$.
The arithmetic evaluation of those two tests is a separate step.

| Entry point | Meaning of the maximum | Extra classification input |
|---|---|---|
| `gross_gap` | Intrinsic Gross counts for integral order bases | None |
| `type_gap` | Nonconjugate order types with prescribed trace determinant | None |
| `maximal_gap` | All maximal orders in a specified family of rational algebras | `RationalClass p (A p)` at all sufficiently large primes |

## Reproduction

Keep the generator and its input manifest together. From their directory,
set `$source` to the path of the original `lean` directory containing
`GrossCrossings`, and `$out` to a fresh output directory. Use Python 3.10+
with the standard library. The commands below assume PowerShell 7, Lean
4.35.0 and `LEAN_PATH` already configured for the matching Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies.

```powershell
python -B law_grid.py $source --output $out
if ($LASTEXITCODE) { throw 'Source generation failed' }
python -B law_grid.py $source --output $out --check
if ($LASTEXITCODE) { throw 'Bundle verification failed' }
$env:LEAN_PATH = (Resolve-Path $out).Path + [IO.Path]::PathSeparator + $env:LEAN_PATH
foreach ($letter in 'A','B','C','D','E','F','G','H') {
    $module = "LawGrid$letter"
    lean -R $out -o "$out/$module.olean" "$out/$module.lean"
    if ($LASTEXITCODE) { throw "Failed $module" }
}
```

The generator rejects changed source files and does not overwrite a
differing bundle. Each original module occupies a separate section.
Dependencies are imported before use and identically named private
lemmas are kept in different modules. The proof adaptations in `port`
affect 11 of the 121 files. They remove tactics where a previous step
now closes the goal, separate the tokens in `0 < m`, and apply
`mul_add` after simplification has already distributed quaternion
conjugation over addition. All original theorem statements are retained.

In the local build all eight modules compiled. The `#print axioms` output
for each entry point listed only `propext`, `Classical.choice` and
`Quot.sound`. This check includes the conditional theorem with its
classification hypothesis still present as an argument. The original
proofs produce some linter and deprecation warnings under Lean 4.35.
