import GrossCrossings.Directional.LensConeProject59
import GrossCrossings.Directional.LensConePhase59
import GrossCrossings.Directional.LensConeRoot59
import GrossCrossings.Directional.LensConeOpen59

/-! # Separation of the disk quotient by continuous coordinates

Each rank-one projector gives a phase. The radial tensor restricts this
phase to a pth root of unity exactly where the radius is positive.
-/

namespace GrossCrossings.Directional.LensCone59

theorem separate {p n : ℕ} [NeZero p] (u v : Disk p n)
    (hl : left p n u = left p n v) (hr : right p n u = right p n v)
    (hx : ∀ i j : Fin n, projLeft p i j u = projLeft p i j v)
    (hy : ∀ i j : Fin n, projRight p i j u = projRight p i j v)
    (hu : ∀ σ : Fin p → Fin n, diskLeft σ u = diskLeft σ v)
    (hv : ∀ σ : Fin p → Fin n, diskRight σ u = diskRight σ v) :
    u = v := by
  induction u using Quot.inductionOn with
  | _ z =>
    induction v using Quot.inductionOn with
    | _ z' =>
      obtain ⟨r, s, x, y⟩ := z
      obtain ⟨r', s', x', y'⟩ := z'
      have hl' : r = r' := Subtype.ext hl
      have hr' : s = s' := Subtype.ext hr
      subst r' s'
      obtain ⟨a, ha, hax⟩ := phase x x' hx
      obtain ⟨b, hb, hby⟩ := phase y y' hy
      apply Quot.sound
      exact ⟨a, b, rfl, rfl, ha, hb, root r x x' a hax hu, root s y y' b hby hv, hax, hby⟩

#print axioms separate

end GrossCrossings.Directional.LensCone59
