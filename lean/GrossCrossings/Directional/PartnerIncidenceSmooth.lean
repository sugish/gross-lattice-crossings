import GrossCrossings.Directional.PartnerIncidence
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Inner tests and missing partners

The infinite sum starts with the actual normalized numerator grid.
The support condition is closed, so the left endpoint comparison is
strict and the right endpoint comparison is weak. No regularity or
sign assumption on the test is needed for vanishing.
-/

namespace GrossCrossings.Directional.PartnerIncidence

open Finset
noncomputable section

def argument (X R : ℝ) (D E j : ℕ) (n : ℤ) : ℝ :=
  ((E:ℝ) * ((j:ℝ)/D) - n) / (X / R^2)

def innerTerm (X R : ℝ) (ψ : ℝ → ℝ) (D E j : ℕ) (n : ℤ) : ℝ :=
  if Int.gcd n E = 1 then ψ (argument X R D E j n) else 0

/-- The smoothed count over all admissible integer representatives. -/
def smooth (S : Finset ℕ) (m : ℕ → ℕ) (X R : ℝ) (ψ : ℝ → ℝ) (D j : ℕ) : ℝ :=
  ∑ E ∈ S.filter (Nat.Coprime D), (m E : ℝ) * ∑' n : ℤ, innerTerm X R ψ D E j n

variable {a b X R A B : ℝ} {ψ : ℝ → ℝ} {D E j : ℕ} {n : ℤ}

theorem argument_eq (hD : 0 < D) (hX : 0 < X) (hR : 0 < R) :
    argument X R D E j n = (gap D E j n : ℝ) * R^2 / (D*X) := by
  unfold argument gap
  push_cast
  field_simp

/-- A nonzero term is a member of the exact sharp partner window. -/
theorem inner_mem (hD : 0 < D) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B)
    (ha : a * R^2 < A * D) (hb : B * D ≤ b * R^2)
    (ht : innerTerm X R ψ D E j n ≠ 0) : n ∈ numerators a b X D E j := by
  have hg : Int.gcd n E = 1 := by
    by_contra h
    exact ht (if_neg h)
  rw [innerTerm,if_pos hg] at ht
  have hpos : 0 < (D:ℝ) * X := by positivity
  have hr : 0 < R^2 := by positivity
  obtain ⟨hl,hu⟩ := hsupp _ ht
  rw [argument_eq hD hX hR,le_div_iff₀ hpos] at hl
  rw [argument_eq hD hX hR,div_le_iff₀ hpos] at hu
  refine (mem_numerators hD).mpr ⟨hg,?_,?_⟩
  · by_contra! h
    linarith only [hl,mul_lt_mul_of_pos_right ha hX,mul_le_mul_of_nonneg_right h hr.le]
  · by_contra! h
    linarith only [hu,mul_le_mul_of_nonneg_right hb hX.le,mul_lt_mul_of_pos_right h hr]

/-- This equality justifies the finite truncation of the infinite sum. -/
theorem smooth_eq_finite (S : Finset ℕ) (m : ℕ → ℕ)
    (hD : 0 < D) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B)
    (ha : a * R^2 < A * D) (hb : B * D ≤ b * R^2) :
    smooth S m X R ψ D j =
      ∑ E ∈ S.filter (Nat.Coprime D), (m E : ℝ) *
        ∑ n ∈ numerators a b X D E j, ψ (argument X R D E j n) := by
  unfold smooth
  apply sum_congr rfl
  intro E _
  congr 1
  rw [tsum_eq_sum (s := numerators a b X D E j) (fun n hn =>
    Classical.byContradiction fun ht => hn (inner_mem hD hX hR hsupp ha hb ht))]
  apply sum_congr rfl
  intro n hn
  exact if_pos ((mem_numerators hD).mp hn).1

theorem smooth_zero_of_K_zero (S : Finset ℕ) (m : ℕ → ℕ)
    (hD : 0 < D) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B)
    (ha : a * R^2 < A * D) (hb : B * D ≤ b * R^2)
    (hK : K S m a b X D j = 0) : smooth S m X R ψ D j = 0 := by
  rw [smooth_eq_finite S m hD hX hR hsupp ha hb]
  apply sum_eq_zero
  intro E hE
  have hle : m E * (numerators a b X D E j).card ≤ K S m a b X D j :=
    single_le_sum (f := fun F => m F * (numerators a b X D F j).card)
      (fun _ _ => Nat.zero_le _) hE
  rw [hK] at hle
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle) with h | h
  · rw [h,Nat.cast_zero,zero_mul]
  · rw [card_eq_zero.mp h,sum_empty,mul_zero]

end
end GrossCrossings.Directional.PartnerIncidence
