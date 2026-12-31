import GrossCrossings.Directional.LensProfile31

/-!
# A rank-one frame on the complex unit circle

Multiplication by the unique coordinate is an equivariant linear frame.
Its inverse is continuous because the coordinate never vanishes.
-/

namespace GrossCrossings.Directional.LensCircle31

open LensSphere31 LensProfile31

/-- The circle quotient admits a motion planner on two open sets. -/
theorem upper {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) : T p 0 ≤ 1 := by
  obtain ⟨w, hw⟩ := LensPrime31.exists_ne_one hp
  let s (x : S 1) : ℂ := (x : E 1) 0
  have hs : Continuous s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0).comp continuous_subtype_val
  have hn : ∀ x, s x ≠ 0 := by
    intro x hx
    apply ne_zero_of_mem_unit_sphere x
    apply PiLp.ext
    intro i
    rw [Subsingleton.elim i 0]
    exact hx
  let ρ (x : S 1) := Units.mk0 (s x) (hn x) • LinearEquiv.refl ℂ (Fin 1 → ℂ)
  have hρ : Continuous (fun z : S 1 × (Fin 1 → ℂ) => ρ z.1 z.2) := by
    change Continuous (fun z : S 1 × (Fin 1 → ℂ) => s z.1 • z.2)
    exact (hs.comp continuous_fst).smul continuous_snd
  have hi : Continuous (fun z : S 1 × (Fin 1 → ℂ) => (ρ z.1).symm z.2) := by
    change Continuous (fun z : S 1 × (Fin 1 → ℂ) => (s z.1)⁻¹ • z.2)
    exact ((hs.inv₀ hn).comp continuous_fst).smul continuous_snd
  have he : ∀ (a : C p) x v, ρ (a • x) v = (a.val : ℂ) • ρ x v := by
    intro a x v
    exact mul_smul (a.val : ℂ) (s x) v
  simpa [T] using LensPlan31.from_frame (n := 1) ho w hw ρ hρ hi he Nat.one_pos le_rfl

#print axioms upper

end GrossCrossings.Directional.LensCircle31
