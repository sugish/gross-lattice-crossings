import GrossCrossings.Directional.ArrivalCentered
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# From an integer matrix near a scalar to the anisotropic coordinates

The individual scale t³ = 2p varies with the prime. Subtract the first
diagonal entry before passing to a common box with T³ = P.
-/

namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

abbrev Ternary := Matrix (Fin 3) (Fin 3) ℤ

def coordinates (M : Ternary) : Fin 6 → ℤ :=
  ![M 0 0, M 1 1 - M 0 0, M 2 2 - M 0 0, M 0 1, M 0 2, M 1 2]

theorem coordinates_det (M : Ternary) (hs : ∀ i j, M i j = M j i) :
    detDiff (coordinates M) = M.det := by
  simp only [detDiff,coordinates,symDet,Matrix.cons_val,Matrix.det_fin_three,
    hs 1 0, hs 2 0, hs 2 1]
  ring

def Near (C t δ : ℝ) (M : Ternary) : Prop :=
  (∀ i, |(M i i : ℝ) / t - 1| ≤ C * δ^2) ∧
  (∀ i j, i ≠ j → |(M i j : ℝ) / t| ≤ C * δ)

def Witness (C δ : ℝ) (p : ℕ) : Prop :=
  ∃ (M : Ternary) (t : ℝ), (∀ i j, M i j = M j i) ∧ M.det = 2*(p:ℤ) ∧
    0 < t ∧ t^3 = 2*(p:ℝ) ∧ Near C t δ M

theorem scale_le {P T t : ℝ} {p : ℕ} (hT : T^3 = P) (ht : 0 ≤ T)
    (ht' : t^3 = 2*(p:ℝ)) (hp : (p:ℝ) ≤ 2*P) : t ≤ 2*T := by
  by_contra! h
  have h' := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
  linarith [Nat.cast_nonneg (α := ℝ) p]

theorem coordinates_bound {C T δ t : ℝ} {M : Ternary}
    (hc : 1 ≤ C) (ht : 0 < t) (hs : t ≤ 2*T)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hm : Near C t δ M) (i : Fin 6) :
    |(coordinates M i : ℝ)| ≤ radii (4*C) T δ i := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hd2 : δ^2 ≤ 1 := by nlinarith
  have diag (j : Fin 3) : |(M j j : ℝ) - t| ≤ 2*C*T*δ^2 := by
    have h := hm.1 j
    rw [div_sub_one ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht] at h
    linarith only [h, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*δ^2)]
  have main : |(M 0 0 : ℝ)| ≤ 4*C*T := by
    have h := abs_add_le ((M 0 0 : ℝ) - t) t
    rw [sub_add_cancel, abs_of_pos ht] at h
    have ht' : 0 ≤ T := by linarith
    linarith only [h,diag 0,hs,mul_le_mul_of_nonneg_right hc ht',
      mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ C*T)]
  have diff (j : Fin 3) : |(M j j : ℝ) - M 0 0| ≤ 4*C*T*δ^2 := by
    have h := abs_sub_le (M j j : ℝ) t (M 0 0 : ℝ)
    rw [abs_sub_comm t] at h
    linarith only [h,diag j,diag 0]
  have off (j k : Fin 3) (hne : j ≠ k) : |(M j k : ℝ)| ≤ 4*C*T*δ := by
    have h := hm.2 j k hne
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h
    linarith only [h, mul_le_mul_of_nonneg_left (by linarith : t ≤ 4*T)
      (by positivity : 0 ≤ C*δ)]
  fin_cases i <;> simp (config := {decide := true}) [coordinates, radii]
  · exact main
  · exact diff 1
  · exact diff 2
  · exact off 0 1 (by decide)
  · exact off 0 2 (by decide)
  · exact off 1 2 (by decide)

/-- The dyadic prime bound needs just one integer matrix for each prime.
It imposes no count on matrices per prime. -/
theorem count_near {L : ℕ} {C T δ P : ℝ}
    (hL : 126^5 ≤ L) (hLP : (L:ℝ) ≤ P) (hP : P ≤ (L:ℝ)^30)
    (hc : 1 ≤ C) (ht : 0 ≤ T) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hT : T^3 = P) (hr : (L:ℝ) ≤ 4*C*T*δ^2)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ P < p ∧ (p:ℝ) ≤ 2*P)
    (hw : ∀ p ∈ S, Witness C δ p) :
    (S.card : ℝ) * Real.log P ≤ 900 * (12*C)^6 * P^2 * δ^7 := by
  rw [show 12*C = 3*(4*C) by ring]
  apply count_centered hL hLP hP (by linarith : 0 ≤ 4*C) ht hd hd' hT hr S
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
  intro p h
  obtain ⟨M,t,hs,hdet,htp,htp',hm⟩ := hw p h
  exact ⟨coordinates M,(coordinates_det M hs).trans hdet,
    coordinates_bound hc htp (scale_le hT ht htp' (hp p h).2.2) hd hd' hm⟩

end
end GrossCrossings.Directional.Arrival
