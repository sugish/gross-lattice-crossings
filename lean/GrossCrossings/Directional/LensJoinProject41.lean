import GrossCrossings.Directional.LensJoinNorth41
import GrossCrossings.Directional.LensProject41

/-! A stereographic homotopy on pairs of valid join points.
Only continuity on valid pairs is required. The input representative is
prescribed on the low set, and no value off that set is compared with it. -/

namespace GrossCrossings.Directional.LensJoinProject41

open LensSphere31 LensFormal40 LensJoinModel41 LensJoinNorth41 LensProject41

variable {p N n d w : ℕ} [NeZero p] [Fintype (C p)]
    {M : Model p N n d w} {x : A₀} {f : MapTo p N n}
    {c : Pair p N → E n} {ρ : Pair p N → ℝ}

theorem north (hf : M.rep x f)
    (hc : ContinuousOn c {u | Good u}) (hr : ContinuousOn ρ {u | Good u})
    (he : ∀ a b u v, Good u → MovesBy a b u v → c v = ((a⁻¹*b).val : ℂ) • c u)
    (hi : ∀ a b u v, Good u → MovesBy a b u v → ρ v = ρ u)
    (hp : ∀ u, Good u → 0 ≤ ρ u) (hn : ∀ u, Good u → ρ u = 0 → c u ≠ 0)
    (hend : ∀ u ∈ lowSet p N (d+w+1), f u = H (c u) (ρ u) 1) : North M x := by
  refine ⟨f, hf, fun z => H (c z.1) (ρ z.1) z.2, ?_, ?_,
    fun u hu s => normSq_H (hp u hu) (hn u hu) s, fun u _ => H_zero (c u) (ρ u),
    fun u hu => (hend u hu).symm⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let P := {z : Pair p N × unitInterval | Good z.1}
    have hfst : Continuous (fun z : P => z.val.1) := continuous_subtype_val.fst
    have hsnd : Continuous (fun z : P => z.val.2) := continuous_subtype_val.snd
    exact continuous_H (hc.comp_continuous hfst fun z => z.property)
      (hr.comp_continuous hfst fun z => z.property) hsnd
      (fun z => hp _ z.property) (fun z => hn _ z.property)
  · intro a b u v s hu huv
    change H (c v) (ρ v) s = _
    rw [he a b u v hu huv, hi a b u v hu huv]
    exact H_smul (norm_scalar (a⁻¹*b)) _ _ _

#print axioms north

end GrossCrossings.Directional.LensJoinProject41
