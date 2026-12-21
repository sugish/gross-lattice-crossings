import Lean
import Lean.Replay

/-!
This is a checker driver, separate from the proofs. Walk proof bodies and
types directly. Do not read the cached axiom lists or run imported tactics.
Call the same kernel replay used by LeanChecker, with just the transitive
closure of the requested declarations and the requisite inductive blocks.
-/

open Lean

def report (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def reachable (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut work := roots
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    let some c := env.find? n | throw (IO.userError s!"Cannot find {n}")
    if c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Unexpected unchecked dependency {n}")
    seen := seen.insert n c
    if seen.size % 25000 == 0 then report s!"Visited {seen.size} declarations"
    match c with
    | .axiomInfo _ =>
      report s!"Axiom {n}"
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
    | .inductInfo v => work := work ++ v.all.toArray
    | .quotInfo _ => work := work.push `Quot |>.push `Eq
    | _ => pure ()
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then work := work.push d
  return seen

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := #[`GrossCrossings.Directional.GrossBridge.same_ramification,
                 `GrossCrossings.Directional.GrossBridge.global_symbol_uniqueness,
                 `GrossCrossings.Directional.GrossBridge.prescribed_equiv,
                 `GrossCrossings.Directional.GrossBridge.prescribed_class,
                 `GrossCrossings.Directional.GrossBridge.prescribed_maximum,
                 `GrossCrossings.Directional.GrossBridge.prescribed_eventually,
                 `GrossCrossings.Directional.GrossBridge.prescribed_limits,
                 `GrossCrossings.Directional.GrossBridge.exists_pure_pair,
                 `GrossCrossings.Directional.GrossBridge.rescale_pure,
                 `GrossCrossings.Directional.GrossBridge.central_presentation,
                 `GrossCrossings.Directional.GrossBridge.intrinsic_ramified,
                 `GrossCrossings.Directional.GrossBridge.intrinsic_maximum,
                 `GrossCrossings.Directional.GrossBridge.intrinsic_limits]
  let top := `Intrinsic
  report s!"Loading the source environment for {roots.size} targets"
  Lean.withImportModules #[{module := top}] {} fun env => do
    let deps ← reachable env roots
    report s!"Replaying a closure of {deps.size} declarations into an empty kernel environment"
    let fresh ← mkEmptyEnvironment
    let checked ← fresh.toKernelEnv.replay deps
    for n in roots do
      let some (.thmInfo th) := checked.find? n | throw (IO.userError s!"Missing result {n}")
      let some (.thmInfo old) := env.find? n | throw (IO.userError s!"Missing source {n}")
      unless th.type == old.type && th.levelParams == old.levelParams do
        throw (IO.userError s!"Changed type for {n}")
      report s!"Accepted {n}"
    report s!"Kernel replay passed for {roots.size} targets"
