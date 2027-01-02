import GrossCrossings.Directional.LensGammaPeak60
import GrossCrossings.Directional.LensGammaSum60
import GrossCrossings.Directional.LensGammaSplit60
import Mathlib.Data.Finset.Max

/-! # Bounding a window of factorial valuations at a maximal term -/

namespace GrossCrossings.Directional.LensGamma60

open Finset

/-- Split the final `t` factors of `Z!` at a term of maximal valuation.
On either side the valuation of each term is bounded by that of its
distance from the chosen term. -/
theorem upper_window {p Z t : ℕ} (hp : p.Prime) (ht : t ≤ Z) (ht' : 0 < t) :
    ∃ a < t, padicValNat p Z.factorial ≤ padicValNat p (Z-t).factorial +
      padicValNat p (Z-a) + padicValNat p a.factorial +
      padicValNat p (t-1-a).factorial := by
  obtain ⟨a, ha', hmax⟩ := exists_max_image (range t)
    (fun b => padicValNat p (Z-b)) ⟨0, mem_range.mpr ht'⟩
  have ha := mem_range.mp ha'
  refine ⟨a, ha, ?_⟩
  have hpeak (b : ℕ) (hb : b < t) (hne : b ≠ a) :
      padicValNat p (Z-b) ≤ padicValNat p (a-b+(b-a)) :=
    peak_bound hp (lt_of_lt_of_le ha ht) (lt_of_lt_of_le hb ht) hne
      (hmax b (mem_range.mpr hb))
  have hfac (n : ℕ) :
      (∑ b ∈ range n, padicValNat p (n-b)) = padicValNat p n.factorial := by
    simpa using (factorial_window hp (le_refl n)).symm
  have hleft : (∑ b ∈ range a, padicValNat p (Z-b)) ≤ padicValNat p a.factorial := by
    rw [← hfac a]
    refine sum_le_sum fun b hb => ?_
    have hba := mem_range.mp hb
    have H := hpeak b (by omega) (by omega)
    rwa [show a-b+(b-a) = a-b by omega] at H
  have hright : (∑ b ∈ range (t-1-a), padicValNat p (Z-(a+1+b))) ≤
      padicValNat p (t-1-a).factorial := by
    rw [← hfac (t-1-a), reverse_window (padicValNat p)]
    refine sum_le_sum fun b hb => ?_
    have hba := mem_range.mp hb
    have H := hpeak (a+1+b) (by omega) (by omega)
    rwa [show a-(a+1+b)+(a+1+b-a) = b+1 by omega] at H
  rw [factorial_window hp ht, split_window (fun b => padicValNat p (Z-b)) ha]
  omega

#print axioms upper_window

end GrossCrossings.Directional.LensGamma60
