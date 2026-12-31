import GrossCrossings.Directional.LensMove37
import GrossCrossings.Directional.LensSection36
import Mathlib.Tactic.Linarith

/-!
# A pole homotopy and a nowhere-zero section

A difference map determines a meridian between the two poles at every
point of the base. The converse uses the dimension bound only when moving
the vector component of a given homotopy.
-/

namespace GrossCrossings.Directional.LensBridge37

open LensSphere31 LensData31

/-- An equivariant homotopy between the two poles in the unit sphere of
the difference representation plus a trivial real line. -/
def Bridge (p q k : ℕ) [NeZero p] : Prop :=
  ∃ (V : (S q × S q) × unitInterval → E k) (H : (S q × S q) × unitInterval → ℝ),
    Continuous V ∧ Continuous H ∧
    (∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t)) ∧
    (∀ (a b : C p) x y t, H ((a • x, b • y), t) = H ((x, y), t)) ∧
    (∀ x, H (x, 0) = 1) ∧ (∀ x, H (x, 1) = -1) ∧
    ∀ z, ‖V z‖ ^ 2 + H z ^ 2 = 1

variable {p q k : ℕ} [NeZero p]

/-- A pole homotopy produces a difference map in the indicated dimension range. -/
theorem difference (hk : q + 2 ≤ k) : Bridge p q k → Difference p q k := by
  rintro ⟨V, H, hV, hH, he, hi, h0, h1, hu⟩
  refine LensMove37.difference hk V H hV hH he hi ?_ ?_ ?_
  · intro x
    rw [h0]
    exact zero_lt_one
  · intro x
    rw [h1]
    exact neg_lt_zero.mpr zero_lt_one
  · intro z hz
    have h := hu z
    rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (by simp))

/-- The meridian construction requires no dimension bound. -/
theorem of_difference (hd : Difference p q k) : Bridge p q k := by
  obtain ⟨F, hF, hf⟩ := hd
  let H : (S q × S q) × unitInterval → ℝ := fun z => 1 - 2 * (z.2 : ℝ)
  let V : (S q × S q) × unitInterval → E k :=
    fun z => Real.sqrt (1 - H z ^ 2) • (F z.1 : E k)
  have hH : Continuous H :=
    continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hV : Continuous V :=
    (Real.continuous_sqrt.comp (continuous_const.sub (hH.pow 2))).smul
      (continuous_subtype_val.comp (hF.comp continuous_fst))
  refine ⟨V, H, hV, hH, ?_, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro a b x y t
    simp only [V, H, hf, smul_val]
    exact smul_comm _ _ _
  · intro x
    change 1 - 2 * (0 : ℝ) = 1
    simp
  · intro x
    change 1 - 2 * (1 : ℝ) = -1
    norm_num
  · intro z
    have hsq : 0 ≤ 1 - H z ^ 2 := by
      have ht : 0 ≤ (z.2 : ℝ) * (1 - (z.2 : ℝ)) :=
        mul_nonneg z.2.property.1 (sub_nonneg.mpr z.2.property.2)
      unfold H
      nlinarith
    unfold V
    rw [norm_smul, mem_sphere_zero_iff_norm.mp (F z.1).property, mul_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsq, sub_add_cancel]

/-- The pole homotopy is equivalent to an actual nowhere-zero section. -/
theorem iff_section (hk : q + 2 ≤ k) :
    Bridge p q k ↔ LensSection36.HasSection p q k :=
  (Iff.intro (difference hk) of_difference).trans LensSection36.difference_iff

#print axioms difference
#print axioms of_difference
#print axioms iff_section

end GrossCrossings.Directional.LensBridge37
