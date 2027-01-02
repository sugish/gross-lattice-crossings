import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Fin

/-! # The final relations in the finite presentation

A unitriangular change of the last generators preserves the integral span
if the weight of each later row divides every earlier weight on the tail.
We first prove this for arbitrary integer weights and then use the two
exponents in Minowa, Theorem 4.5.
-/

namespace GrossCrossings.Directional.LensTail46

open Submodule

variable {d p : ℕ}

private def std (j : Fin (d+1)) : Fin (d+1) → ℤ := Pi.single j 1

private theorem remainder (U : Fin (d+1) → Fin (d+1) → ℤ)
    (hdiag : ∀ j, U j j = 1) (htri : ∀ j i, i < j → U j i = 0)
    (w : Fin (d+1) → ℤ) (j : Fin (d+1))
    (hw : ∀ i, j < i → w i ∣ w j) (M : Submodule ℤ (Fin (d+1) → ℤ))
    (hstd : ∀ i, j < i → w i • std i ∈ M) :
    w j • U j - w j • std j ∈ M := by
  rw [pi_eq_sum_univ' (w j • U j - w j • std j)]
  apply M.sum_mem
  intro i _
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change (w j * U j i - w j * std j i) • std i ∈ M
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [htri j i hij, std, Pi.single_eq_of_ne hij.ne]
  · simp [std, hdiag]
  · have hzero : std j i = 0 := Pi.single_eq_of_ne hji.ne' _
    obtain ⟨c, hc⟩ := hw i hji
    rw [hzero, mul_zero, sub_zero, hc, mul_assoc, mul_comm (w i), mul_smul]
    exact M.smul_mem _ (hstd i hji)

/-- The generators before the cut are left unchanged, so only the tail
needs divisibility of weights. Zero weights are allowed. -/
theorem triangular_span (J : ℕ) (U : Fin (d+1) → Fin (d+1) → ℤ)
    (hdiag : ∀ j, U j j = 1) (htri : ∀ j i, i < j → U j i = 0)
    (w : Fin (d+1) → ℤ) (hw : ∀ j i, J ≤ j.val → j < i → w i ∣ w j) :
    span ℤ (Set.range (fun j => if j.val < J then w j • U j else w j • std j)) =
      span ℤ (Set.range (fun j => w j • U j)) := by
  let S (j : Fin (d+1)) := if j.val < J then w j • U j else w j • std j
  let M := span ℤ (Set.range S)
  let N := span ℤ (Set.range (fun j => w j • U j))
  have hM (j : Fin (d+1)) : S j ∈ M := subset_span ⟨j,rfl⟩
  have hN (j : Fin (d+1)) : w j • U j ∈ N := subset_span ⟨j,rfl⟩
  have hm (j : Fin (d+1)) (hj : J ≤ j.val) : w j • std j ∈ M := by
    simpa only [S, if_neg (not_lt.mpr hj)] using hM j
  have hn (j : Fin (d+1)) (hj : J ≤ j.val) : w j • std j ∈ N := by
    induction j using WellFounded.induction (measure (fun i : Fin (d+1) => d-i.val)).wf with
    | h j ih =>
      have htail (i : Fin (d+1)) (hi : j < i) : w i • std i ∈ N := by
        apply ih i
        · change d-i.val < d-j.val
          omega
        · omega
      have hsub := remainder U hdiag htri w j (fun i hi => hw j i hj hi) N htail
      simpa only [sub_sub_cancel] using N.sub_mem (hN j) hsub
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (if j.val < J then w j • U j else w j • std j) ∈ N
    by_cases hj : j.val < J
    · rw [if_pos hj]
      exact hN j
    · rw [if_neg hj]
      exact hn j (le_of_not_gt hj)
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change w j • U j ∈ M
    by_cases hj : j.val < J
    · simpa only [S, if_pos hj] using hM j
    · have htail (i : Fin (d+1)) (hi : j < i) : w i • std i ∈ M := hm i (by omega)
      have hsub := remainder U hdiag htri w j (fun i hi => hw j i (by omega) hi) M htail
      simpa only [sub_add_cancel] using M.add_mem hsub (hm j (by omega))

theorem cut_iff {i : ℕ} (hp : 0 < p) (hi : i ≤ d) :
    i < d+1-(d+1)/(p+1) ↔ i+i/p ≤ d := by
  have h₁ : (d+1)/(p+1) < d-i+1 ↔ d+1 < (d-i+1)*(p+1) :=
    Nat.div_lt_iff_lt_mul (by omega)
  have h₂ : i/p < d-i+1 ↔ i < (d-i+1)*p := Nat.div_lt_iff_lt_mul hp
  rw [Nat.mul_add, Nat.mul_one] at h₁
  omega

def rel (p d : ℕ) (U : Fin (d+1) → Fin (d+1) → ℤ)
    (j : Fin (d+1)) : Fin (d+1) → ℤ :=
  if j.val < d+1-(d+1)/(p+1) then (p : ℤ)^(j.val/(p*(p-1))+1) • U j
  else (p : ℤ)^((d-j.val)/(p-1)+1) • Pi.single j 1

def basisRel (p d : ℕ) (U : Fin (d+1) → Fin (d+1) → ℤ)
    (j : Fin (d+1)) : Fin (d+1) → ℤ :=
  (p : ℤ)^(min (j.val/(p*(p-1))) ((d-j.val)/(p-1))+1) • U j

/-- The full mixed presentation has exactly the weighted relation lattice
in the unitriangular basis. No inversion of p is used. -/
theorem span_eq (hp : 1 < p) (U : Fin (d+1) → Fin (d+1) → ℤ)
    (hdiag : ∀ j, U j j = 1) (htri : ∀ j i, i < j → U j i = 0) :
    span ℤ (Set.range (rel p d U)) = span ℤ (Set.range (basisRel p d U)) := by
  let J := d+1-(d+1)/(p+1)
  let w (j : Fin (d+1)) := (p : ℤ)^(min (j.val/(p*(p-1))) ((d-j.val)/(p-1))+1)
  have hhead (j : Fin (d+1)) (hj : j.val < J) :
      w j = (p : ℤ)^(j.val/(p*(p-1))+1) := by
    have h : j.val+j.val/p ≤ d := (cut_iff (by omega : 0 < p) (by omega)).mp hj
    have hv : j.val/(p*(p-1)) ≤ (d-j.val)/(p-1) := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    simp only [w, min_eq_left hv]
  have htail (j : Fin (d+1)) (hj : J ≤ j.val) :
      w j = (p : ℤ)^((d-j.val)/(p-1)+1) := by
    have h : ¬ j.val+j.val/p ≤ d := mt (cut_iff (by omega : 0 < p) (by omega)).mpr
      (not_lt.mpr hj)
    have hv : (d-j.val)/(p-1) ≤ j.val/(p*(p-1)) := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    simp only [w, min_eq_right hv]
  have hw (j i : Fin (d+1)) (hj : J ≤ j.val) (hi : j < i) : w i ∣ w j := by
    rw [htail j hj, htail i (by omega)]
    exact pow_dvd_pow _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)
  have he : rel p d U = (fun j => if j.val < J then w j • U j else w j • std j) := by
    funext j
    change (if j.val < J then _ else _) = _
    by_cases hj : j.val < J
    · rw [if_pos hj, if_pos hj, hhead j hj]
    · rw [if_neg hj, if_neg hj, htail j (le_of_not_gt hj)]
      rfl
  rw [he]
  exact triangular_span J U hdiag htri w hw

#print axioms triangular_span
#print axioms cut_iff
#print axioms span_eq

end GrossCrossings.Directional.LensTail46
