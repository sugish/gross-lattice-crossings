import GrossCrossings.Directional.FullDFTSource
import GrossCrossings.Directional.SourceMassGrid

/-!
# Summing the full coefficients before taking norms

The source weight is zero off the units. The surviving weight is D
times the squared norm of the entire coefficient at determinant D.
Consequently its mean square is D times a fourth moment on the units.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset
open CriticalEnergy (Label)

variable {ι κ : Type*}

theorem fourth_sum (B : Finset ι) (f : ι → ℂ) :
    ‖∑ b ∈ B, f b‖^4 ≤ (B.card:ℝ)^3 * ∑ b ∈ B, ‖f b‖^4 := by
  have h (g : ι → ℝ) : (∑ b ∈ B, g b)^2 ≤ (B.card:ℝ) * ∑ b ∈ B, g b ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) g
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le B f) 4).trans ?_
  rw [show (∑ b ∈ B, ‖f b‖)^4 = ((∑ b ∈ B, ‖f b‖)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) (h (fun b => ‖f b‖)) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h (fun b => ‖f b‖^2)) (sq_nonneg _)).trans_eq ?_
  simp only [← pow_mul]
  ring

/-- The two Cauchy inequalities work for a completely empty row as well. -/
theorem grouped (B : Finset ι) (J : Finset κ) (f : ι → κ → ℂ) {d A : ℝ} (hd : 0 ≤ d)
    (hb : ∀ b ∈ B, (∑ j ∈ J, ‖f b j‖^4) * d ≤ A^2) :
    (∑ j ∈ J, ‖∑ b ∈ B, f b j‖^4) * d ≤ (A * (B.card : ℝ)^2)^2 := by
  refine (mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ => fourth_sum B (fun b => f b j)) hd).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc, sum_mul]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

variable (S : ℕ → Finset Label) (w : ℕ → Label → ℝ) {D : ℕ} [NeZero D]

/-- The normalization of SourceMass.weight, including its extension by zero. -/
theorem grid_eq (D : ℕ) [NeZero D] :
    (∑ j : ZMod D, SourceMass.weight S w D j.val ^ 2) / (D : ℝ) =
      (∑ j : (ZMod D)ˣ,
        ‖CriticalEnergy.coefficient (S D) Label.form (w D) (j : ZMod D)‖^4) * D := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  let g (j : ZMod D) := ‖CriticalEnergy.coefficient (S D) Label.form (w D) j‖^4
  have hu : (∑ j : (ZMod D)ˣ, g (j : ZMod D)) =
      ∑ j ∈ univ.filter (fun j : ZMod D => IsUnit j), g j := by
    refine sum_bij (fun j _ => (j : ZMod D))
      (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isUnit⟩)
      (fun _ _ _ _ h => Units.val_injective h) ?_ (fun _ _ => rfl)
    intro j hj
    obtain ⟨u,hu⟩ := (mem_filter.mp hj).2
    exact ⟨u,mem_univ _,hu⟩
  change _ = (∑ j : (ZMod D)ˣ, g (j : ZMod D)) * D
  rw [hu,sum_filter,sum_mul,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [SourceMass.weight,dif_neg (NeZero.ne D),ZMod.natCast_zmod_val]
  split
  · unfold g
    field_simp
  · simp

end GrossCrossings.Directional.FullDFT
