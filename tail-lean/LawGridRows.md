# Short-axis rows and the periodicity reduction in Lean 4.35

Start with [the eight lattice bundles](LawGrid.md). The
[additional generator](law_grid_rows.py) leaves those modules unchanged.
It checks all 121 original inputs and verifies the generated source
texts for A through H before adding the next two modules.
Keep [the I manifest](law-grid-i.sha256) and
[the J manifest](law-grid-j.sha256) beside the script.
These 18 additional inputs require no proof changes.

Using the same environment and paths as for A through H, run

```powershell
python -B law_grid_rows.py $source --output $out
if ($LASTEXITCODE) { throw 'Row generation failed' }
python -B law_grid_rows.py $source --output $out --check
if ($LASTEXITCODE) { throw 'Row verification failed' }
foreach ($letter in 'I','J') {
    $module = "LawGrid$letter"
    lean -R $out -o "$out/$module.olean" "$out/$module.lean"
    if ($LASTEXITCODE) { throw "Failed $module" }
}
```

After `import LawGridJ`, the following statements are available in
`GrossCrossings.Directional`.

- `GrossBridge.gross_all_cuts` gives a finite residue test for each fixed
  real threshold $t>1/6$. Its modulus and predicate are independent of
  the positive margin $\delta$ and the prime $p$. The test is valid for
  all sufficiently small $\delta>0$, and then for all sufficiently
  large primes, with threshold $t+\delta$.
- For $x>20$ and $t=1/6+1/(6x)$, `GrossBridge.gross_row_gap` identifies
  the event with absence of `LongAxis.RowHit` and
  `LongAxis.LongCondition`. The same order of quantifiers applies.
  `GrossBridge.gross_periodic` makes the period explicit.
- `LongAxis.rowHit_iff_score` reduces the short obstruction to a
  computable integer test over $3\le d<300$ with strict inequality
  $d<(24\,\mathrm{score}(d,p)-d)x$.
  `LongAxis.mem_enumerate` and `LongAxis.winner_iff` justify the
  enumeration and maximum over ordered pairs.
  `LongAxis.firstRow_square_class` transports existence of a first
  differing row at a specified layer under multiplication of the
  residue by a unit square.

The local Lean 4.35.0 checks of I and J reported only `propext`,
`Classical.choice`, and `Quot.sound` for all 33 printed statements.
The next [generator](law_grid_extra.py) adds K, the invariance of the
whole score under multiplication by unit squares. It redirects the
private reference in `LawScoreSquare` to the bundle containing the
original proof. The [remaining checks](identification.md) cover every
representative and compute the probability.
