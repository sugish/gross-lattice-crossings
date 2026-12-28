import GrossCrossings
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let modules := #[`GrossCrossings.Directional.ColoredMoment,
                   `GrossCrossings.Directional.PrimeBump,
                   `GrossCrossings.Directional.PrimeContrast,
                   `GrossCrossings.Directional.GapParity,
                   `GrossCrossings.Directional.FourthDifference,
                   `GrossCrossings.Directional.FourthOrthogonality,
                   `GrossCrossings.Directional.FourthWeight,
                   `GrossCrossings.Directional.CrossSignedCorrelation,
                   `GrossCrossings.Directional.CrossSignedGap,
                   `GrossCrossings.Directional.CrossSignedNorm,
                   `GrossCrossings.Directional.DiagonalBlock,
                   `GrossCrossings.Directional.DiagonalDivisor,
                   `GrossCrossings.Directional.DiagonalEigen,
                   `GrossCrossings.Directional.DiagonalGram,
                   `GrossCrossings.Directional.DiagonalKernel,
                   `GrossCrossings.Directional.DiagonalProduct,
                   `GrossCrossings.Directional.DiagonalRefined,
                   `GrossCrossings.Directional.DiagonalSlice,
                   `GrossCrossings.Directional.DiagonalSplit,
                   `GrossCrossings.Directional.DiagonalTrace,
                   `GrossCrossings.Directional.ExcessCount,
                   `GrossCrossings.Directional.ExcessCountChoice,
                   `GrossCrossings.Directional.ExcessCountFive,
                   `GrossCrossings.Directional.ExcessCountHalfOpen,
                   `GrossCrossings.Directional.ExcessCountHeight,
                   `GrossCrossings.Directional.ExcessCountPlane,
                   `GrossCrossings.Directional.ExcessCountSigns,
                   `GrossCrossings.Directional.GapArc,
                   `GrossCrossings.Directional.LowerTwinBound,
                   `GrossCrossings.Directional.MatchedRoots,
                   `GrossCrossings.Directional.MixedMoment,
                   `GrossCrossings.Directional.PlaneExcessBase,
                   `GrossCrossings.Directional.PlaneExcessColumns,
                   `GrossCrossings.Directional.PlaneExcessLaw,
                   `GrossCrossings.Directional.PlaneExcessLines,
                   `GrossCrossings.Directional.PlaneExcessMean,
                   `GrossCrossings.Directional.PlaneExcessPolynomial,
                   `GrossCrossings.Directional.PlaneExcessSection,
                   `GrossCrossings.Directional.PlaneExcessTest,
                   `GrossCrossings.Directional.PlaneExcessVolume,
                   `GrossCrossings.Directional.ReciprocalEven,
                   `GrossCrossings.Directional.ReciprocalGap,
                   `GrossCrossings.Directional.ReciprocalJacobi,
                   `GrossCrossings.Directional.ReciprocalPhase,
                   `GrossCrossings.Directional.ReciprocalSign,
                   `GrossCrossings.Directional.ReturnDomain,
                   `GrossCrossings.Directional.ReturnDomainBoundary,
                   `GrossCrossings.Directional.ReturnDomainIndicator,
                   `GrossCrossings.Directional.ReturnDomainLimits,
                   `GrossCrossings.Directional.ReturnDomainMatrix,
                   `GrossCrossings.Directional.ReturnDomainRate,
                   `GrossCrossings.Directional.ReturnDomainSharp,
                   `GrossCrossings.Directional.ReturnDomainUniform,
                   `GrossCrossings.Directional.ReturnVolume,
                   `GrossCrossings.Directional.ReturnVolumeLocal,
                   `GrossCrossings.Directional.ReturnVolumeRadial,
                   `GrossCrossings.Directional.ReturnVolumeSlice,
                   `GrossCrossings.Directional.ReturnVolumeWindow,
                   `GrossCrossings.Directional.ShortSliceBound,
                   `GrossCrossings.Directional.ShortSliceTwin,
                   `GrossCrossings.Directional.SignedArc,
                   `GrossCrossings.Directional.SignedDistinct,
                   `GrossCrossings.Directional.SignedGap,
                   `GrossCrossings.Directional.SignedSparse,
                   `GrossCrossings.Directional.SobolevBarrier,
                   `GrossCrossings.Directional.TraceGram,
                   `GrossCrossings.Directional.TraceGramBoth,
                   `GrossCrossings.Directional.TraceGramConjugacy,
                   `GrossCrossings.Directional.TraceGramSmall,
                   `GrossCrossings.Directional.TwinMinima]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut bad : Nat := 0
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "Not imported: {m}"
    let entries := env.header.moduleData[i.toNat]!.constants
    total := total + entries.size
    for c in entries do
      match c with
      | .thmInfo _ =>
        thms := thms + 1
        let deps ← collectAxioms c.name
        unless deps.all (fun d => allowed.contains d) do
          logError m!"{c.name} depends on {deps}"
          bad := bad + 1
      | .axiomInfo _ => throwError "Axiom introduced: {c.name}"
      | _ => pure ()
  logInfo m!"{modules.size} modules, {total} declarations, {thms} theorem declarations, {bad} outside allowlist"
