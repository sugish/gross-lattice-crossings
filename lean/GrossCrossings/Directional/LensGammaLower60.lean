import GrossCrossings.Directional.LensGammaPeak60
import GrossCrossings.Directional.LensGammaSum60
import GrossCrossings.Directional.LensGammaSplit60

/-! # Lower estimate from a single large prime power in a factorial window

Keep the valuation at offset a and the contributions from offsets below a.
These latter terms account for at least the valuation of a factorial.
The estimate does not require a to maximize the valuation over the window.
-/

namespace GrossCrossings.Directional.LensGamma60

open Finset

theorem lower_window {p Z t a : ℕ} (hp : p.Prime) (ht : t ≤ Z) (ha : a < t)
    (h : a < p ^ padicValNat p (Z-a)) :
    padicValNat p (Z-t).factorial + padicValNat p (Z-a) + padicValNat p a.factorial ≤
      padicValNat p Z.factorial := by
  have hf : padicValNat p a.factorial = ∑ b ∈ range a, padicValNat p (a-b) := by
    simpa using factorial_window hp (le_refl a)
  have hl : (∑ b ∈ range a, padicValNat p (a-b)) ≤
      ∑ b ∈ range a, padicValNat p (Z-b) :=
    sum_le_sum fun _ hb => left_bound hp (ha.trans_le ht) (mem_range.mp hb) h
  rw [factorial_window hp ht, split_window (fun b => padicValNat p (Z-b)) ha, hf]
  omega

#print axioms lower_window

end GrossCrossings.Directional.LensGamma60
