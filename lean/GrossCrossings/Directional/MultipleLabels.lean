import GrossCrossings.Directional.CriticalDirections
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

/-!
# The labels of simultaneous distance ratios

For a fixed tuple of multipliers the vector of *all* squared ratios
identifies a primitive label. Also, two different centered labels in the
same multiplier class have a genuine nonzero minor divisible by the
modulus. Neither result assumes primality of the modulus.
-/

open Finset
namespace GrossCrossings.Directional.MultipleLabels

variable {ι : Type*} [Fintype ι]

/-- Fix the sign by choosing a positive pivot. -/
structure Label (P : ℤ) (o : ι) (a b : ι → ℤ) : Prop where
  pos : 0 < b o
  prim : univ.gcd (fun i => (b i).natAbs) = 1
  centered : ∀ i, 2 * (b i).natAbs < P.natAbs
  residue : ∀ i, b i ≡ a i * b o [ZMOD P]

variable {P : ℤ} {o : ι} {a b c : ι → ℤ}

theorem Label.same_of_pivot (hb : Label P o a b) (hc : Label P o a c)
    (h : b o = c o) : b = c := by
  funext i
  have hi := hb.residue i
  rw [h] at hi
  have hd := (hi.trans (hc.residue i).symm).dvd
  have h₁ := hb.centered i
  have h₂ := hc.centered i
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem Label.same_of_abs_cross (hb : Label P o a b) (hc : Label P o a c)
    (h : ∀ i, (b i * c o).natAbs = (c i * b o).natAbs) : b = c := by
  have hbo := hb.pos
  have hco := hc.pos
  simp only [Int.natAbs_mul] at h
  have he : (fun i => (b i).natAbs) = (fun i => (c i).natAbs) := by
    apply CriticalDirections.primitive_parallel hb.prim hc.prim
    intro i j
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (c o).natAbs by omega)
    calc
      _ = ((b i).natAbs * (c o).natAbs) * (c j).natAbs := by ring
      _ = (c i).natAbs * ((c j).natAbs * (b o).natAbs) := by rw [h i]; ring
      _ = _ := by rw [← h j]; ring
  have hh : (b o).natAbs = (c o).natAbs := congrFun he o
  exact hb.same_of_pivot hc (by omega)

/-- Equality of all the ratios, with the denominators cleared. -/
theorem Label.ratios_injective (hb : Label P o a b) (hc : Label P o a c)
    (h : ∀ i, b i ^ 2 * c o ^ 2 = c i ^ 2 * b o ^ 2) : b = c := by
  apply hb.same_of_abs_cross hc
  intro i
  have he : (b i * c o) ^ 2 = (c i * b o) ^ 2 := by
    rw [mul_pow, mul_pow, h i]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h' <;> simp [h']

theorem Label.minor (hb : Label P o a b) (hc : Label P o a c) (i : ι) :
    P ∣ b i * c o - c i * b o := by
  apply Int.modEq_iff_dvd.mp
  apply ((hc.residue i).mul_right (b o)).trans
  rw [show a i * c o * b o = a i * b o * c o by ring]
  exact ((hb.residue i).mul_right (c o)).symm

/-- Quantitative separation. We only need minors containing the pivot. -/
theorem Label.separation (hb : Label P o a b) (hc : Label P o a c) (hne : b ≠ c)
    {H J : ℕ} (hH : ∀ i, (b i).natAbs ≤ H) (hJ : ∀ i, (c i).natAbs ≤ J) :
    ∃ i, P ∣ b i * c o - c i * b o ∧
      P.natAbs ≤ (b i * c o - c i * b o).natAbs ∧
      0 < (b i * c o - c i * b o).natAbs ∧
      (b i * c o - c i * b o).natAbs ≤ 2 * H * J := by
  have hex : ∃ i, b i * c o ≠ c i * b o := by
    by_contra! h
    exact hne (hb.same_of_abs_cross hc fun i => congrArg Int.natAbs (h i))
  obtain ⟨i, hi⟩ := hex
  have hd := hb.minor hc i
  have hp : 0 < (b i * c o - c i * b o).natAbs := by omega
  refine ⟨i, hd, Nat.le_of_dvd hp (Int.natAbs_dvd_natAbs.mpr hd), hp, ?_⟩
  have h₁ : (b i * c o).natAbs ≤ H * J := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hH i) (hJ o)
  have h₂ : (c i * b o).natAbs ≤ H * J := by
    rw [Int.natAbs_mul, Nat.mul_comm H J]
    exact Nat.mul_le_mul (hJ i) (hH o)
  rw [Nat.mul_assoc]
  omega

end GrossCrossings.Directional.MultipleLabels
