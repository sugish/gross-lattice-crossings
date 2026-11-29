import GrossCrossings.FamilyNorm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The first nonaxial shells of the four integral norm forms. -/

namespace GrossCrossings.Family

/-- Square of the least absolute residue furnishing the first nonaxial norm. -/
def shellOffset : Family → ℤ
  | .a14 => 4
  | .b14 => 49
  | .a11 => 1
  | .b11 => 16

/-- The unique minimizing coordinate over each of the two choices of `y`. -/
def shellZ (f : Family) (y : ℤ) : ℤ :=
  match f with
  | .b14 => y
  | _ => 0

private theorem shell_square (f : Family) (y : ℤ) (hy : y = -1 ∨ y = 1) :
    (15 * f.shellZ y + f.s * y)^2 = f.shellOffset := by
  cases f <;> rcases hy with rfl | rfl <;> norm_num [shellZ, shellOffset, s]

private theorem abs_le_seven {t : ℤ} (ht : t^2 ≤ 49) : -7 ≤ t ∧ t ≤ 7 := by
  constructor
  · by_contra! h
    have h' : 0 ≤ -8 - t := by omega
    have h'' : 0 ≤ -t := by omega
    nlinarith [mul_nonneg h' h'']
  · by_contra! h
    have h' : 0 ≤ t - 8 := by omega
    have h'' : 0 ≤ t := by omega
    nlinarith [mul_nonneg h' h'']

/-- Complete classification on the two slices `y = ±1`, up to and including
the larger of the two first crossing norms. -/
theorem low_unit_fiber (f : Family) (k n y z : ℤ) (hy : y = -1 ∨ y = 1)
    (hlow : 15 * n ≤ 4 * f.p k + 49) :
    f.norm k 0 y z = n ↔ 15 * n = 4 * f.p k + f.shellOffset ∧ z = f.shellZ y := by
  have hy2 : y^2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hnorm := f.binary_identity k y z
  rw [hy2, mul_one] at hnorm
  constructor
  · intro hn
    rw [hn] at hnorm
    have hsq : (15 * z + f.s * y)^2 ≤ 49 := by linarith
    have hr := abs_le_seven hsq
    have hz : z = f.shellZ y := by
      cases f <;> rcases hy with rfl | rfl <;> norm_num [s, shellZ] at hr ⊢ <;> omega
    rw [hz, shell_square f y hy] at hnorm
    exact ⟨by linarith, hz⟩
  · rintro ⟨heq, hz⟩
    rw [hz]
    rw [hz, shell_square f y hy] at hnorm
    linarith

/-- The signed points of a nonaxial shell in the range of `low_unit_fiber`. -/
def offAxisShell (f : Family) (k n : ℤ) : Finset (ℤ × ℤ) :=
  if 15 * n = 4 * f.p k + f.shellOffset then
    {(-1, f.shellZ (-1)), (1, f.shellZ 1)}
  else ∅

theorem mem_offAxisShell_iff (f : Family) (k n y z : ℤ)
    (hlow : 15 * n ≤ 4 * f.p k + 49) :
    (y, z) ∈ f.offAxisShell k n ↔ (y = -1 ∨ y = 1) ∧ f.norm k 0 y z = n := by
  constructor
  · intro hm
    by_cases h : 15 * n = 4 * f.p k + f.shellOffset
    · simp only [offAxisShell, if_pos h, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, (f.low_unit_fiber k n _ _ (Or.inl rfl) hlow).2 ⟨h, rfl⟩⟩
      · exact ⟨Or.inr rfl, (f.low_unit_fiber k n _ _ (Or.inr rfl) hlow).2 ⟨h, rfl⟩⟩
    · simp [offAxisShell, h] at hm
  · rintro ⟨hy, hn⟩
    obtain ⟨heq, hz⟩ := (f.low_unit_fiber k n y z hy hlow).1 hn
    rcases hy with rfl | rfl <;> simp [offAxisShell, heq, hz]

theorem offAxisShell_card (f : Family) (k n : ℤ) (_hlow : 15 * n ≤ 4 * f.p k + 49) :
    (f.offAxisShell k n).card = if 15 * n = 4 * f.p k + f.shellOffset then 2 else 0 := by
  unfold offAxisShell
  split <;> simp

end GrossCrossings.Family
