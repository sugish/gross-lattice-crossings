import GrossCrossings.Directional.CoarseHalf
import GrossCrossings.Directional.SmallAxisMatch

/-!
# The reduced blocks at the five small axes

Only the left block needs to be in the exceptional range. At d = 15,
the second block could a priori be (1,4,1). Its determinant forces
the opposite square class modulo three.
-/

open Matrix
namespace GrossCrossings.Directional

variable {p d k b W c v u K B T C V U : ℤ}

namespace SmallAxis

private theorem sq_mod_three (x : ℤ) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with h|h|h <;>
    rw [h] <;> decide

/-- A block (2,2,1) and a block (1,4,1) require 3 to divide p. -/
theorem mixed_fifteen (hl : (polar c 2 1 2 v u).det = 2*p)
    (hr : (polar C 1 1 4 V U).det = 2*p) : 3 ∣ p := by
  simp only [polar, det_fin_three, Matrix.cons_val, Matrix.of_apply] at hl hr
  have ha : p = (u-v)^2 + 3*(5*c-u^2+u*v-v^2) := by linarith only [hl]
  have hb : p = -(U+V)^2 + 3*(5*C+U*V-V^2) := by linarith only [hr]
  have hx := sq_mod_three (u-v)
  have hy := sq_mod_three (U+V)
  omega

private theorem shape (hk : 0 < k) (hb : k ≤ b)
    (hw : W^2 ≤ k^2) (hw0 : 0 ≤ W) (hd : d = 4*k*b-W^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ d = 15) :
    (d = 3 ∧ k = 1 ∧ b = 1 ∧ W = 1) ∨
    (d = 4 ∧ k = 1 ∧ b = 1 ∧ W = 0) ∨
    (d = 7 ∧ k = 1 ∧ b = 2 ∧ W = 1) ∨
    (d = 8 ∧ k = 1 ∧ b = 2 ∧ W = 0) ∨
    (d = 15 ∧ k = 1 ∧ b = 4 ∧ W = 1) ∨
    (d = 15 ∧ k = 2 ∧ b = 2 ∧ W = 1) := by
  have hred : 3*k^2 ≤ d := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_left hb hk.le]
  have hsmall : k ≤ 2 := by
    by_contra! h
    nlinarith only [hred, show d ≤ 15 by omega, show 3 ≤ k by omega]
  have hwk : W ≤ k := by nlinarith only [hw, hk]
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · rcases (show W = 0 ∨ W = 1 by omega) with rfl | rfl <;>
      norm_num at hd ⊢ <;> omega
  · rcases (show W = 0 ∨ W = 1 ∨ W = 2 by omega) with rfl | rfl | rfl <;>
      norm_num at hd ⊢ <;> omega

/-- The same small reduced block occurs on both sides. -/
theorem same_block (h3 : ¬ 3 ∣ p)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2) (hw0 : 0 ≤ W)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2) (hT0 : 0 ≤ T)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (hm : (polar c k W b v u).det = 2*p) (hn : (polar C K T B V U).det = 2*p) :
    K = k ∧ B = b ∧ T = W ∧
    ((k = 1 ∧ b = 1 ∧ W = 1) ∨ (k = 1 ∧ b = 1 ∧ W = 0) ∨
     (k = 1 ∧ b = 2 ∧ W = 1) ∨ (k = 1 ∧ b = 2 ∧ W = 0) ∨
     (k = 2 ∧ b = 2 ∧ W = 1)) := by
  have he' : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ d = 15 := by omega
  have hl := shape hk hb hw hw0 hd he'
  have hr := shape hK hB hT hT0 hD he'
  have hmix : ¬ (d = 15 ∧ K = 1) := by
    rintro ⟨hd15, hK1⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        k = 2 ∧ b = 2 ∧ W = 1 ∧ K = 1 ∧ B = 4 ∧ T = 1 := by omega
    exact h3 (mixed_fifteen hm hn)
  omega

/-- Direct version with the single left-axis inequality d < 9k. -/
theorem below_nine (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2) (hw0 : 0 ≤ W)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2) (hT0 : 0 ≤ T)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2) (h9 : d < 9*k)
    (hm : (polar c k W b v u).det = 2*p) (hn : (polar C K T B V U).det = 2*p) :
    K = k ∧ B = b ∧ T = W ∧
    ((k = 1 ∧ b = 1 ∧ W = 1) ∨ (k = 1 ∧ b = 1 ∧ W = 0) ∨
     (k = 1 ∧ b = 2 ∧ W = 1) ∨ (k = 1 ∧ b = 2 ∧ W = 0) ∨
     (k = 2 ∧ b = 2 ∧ W = 1)) := by
  have hc : d*c = p+k*u^2-W*u*v+b*v^2 := by
    have h := hm
    simp only [polar, det_fin_three, Matrix.cons_val, Matrix.of_apply] at h
    rw [hd]
    linarith only [h]
  exact same_block h3 hk hb hw hw0 hK hB hT hT0 hd hD
    ((CoarseHalf.small_cases h2 hk hb hw hd hc).resolve_left h9.not_ge) hm hn

end SmallAxis

/-- Once the blocks have been identified, use the signed glue moves. -/
theorem small_axis_reduced (h3 : ¬ 3 ∣ p)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2) (hw0 : 0 ≤ W)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2) (hT0 : 0 ≤ T)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (hm : (polar c k W b v u).det = 2*p) (hn : (polar C K T B V U).det = 2*p) :
    ∃ R : Mat, (polar C K T B V U).adjugate =
      Rᵀ * (polar c k W b v u).adjugate * R := by
  obtain ⟨rfl, rfl, rfl, hcase⟩ :=
    SmallAxis.same_block h3 hk hb hw hw0 hK hB hT hT0 hd hD he hm hn
  exact small_axis_match hcase (hm.trans hn.symm)

/-- The centered left block need not have a nonnegative cross term. -/
theorem small_axis_reduced_count {P : ℕ} (hp : P.Prime) (hp3 : 3 < P)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2) (hT0 : 0 ≤ T)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (hm : (polar c k W b v u).det = 2*(P:ℤ)) (hn : (polar C K T B V U).det = 2*(P:ℤ)) :
    count (polar c k W b v u) = count (polar C K T B V U) := by
  have h3 : ¬ 3 ∣ (P : ℤ) := by
    intro hh
    have hh' : 3 ∣ P := by exact_mod_cast hh
    rcases hp.eq_one_or_self_of_dvd 3 hh' with h|h <;> omega
  have aux {w x : ℤ} (hw' : w^2 = W^2) (hw0 : 0 ≤ w)
      (hm' : (polar c k w b x u).det = 2*(P:ℤ)) :
      count (polar c k w b x u) = count (polar C K T B V U) := by
    obtain ⟨R, hR⟩ := small_axis_reduced h3 hk hb (hw'.trans_le hw) hw0 hK hB hT hT0
      (show d = 4*k*b-w^2 by rwa [hw']) hD he hm' hn
    exact count_eq_of_isometry
      (Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos hm' hn hR)) hR
  rcases le_or_gt 0 W with h|h
  · exact aux rfl h hm
  · obtain ⟨hdet, hc⟩ := small_axis_flip c k W b v u
    exact hc.symm.trans (aux (neg_sq W) (by omega) (hdet.trans hm))

end GrossCrossings.Directional
