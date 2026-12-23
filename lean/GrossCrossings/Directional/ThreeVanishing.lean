import GrossCrossings.Directional.SignTorsion
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Vanishing under short integral relations

A nonsingular matrix sends a sufficiently small vector into the open
unit cube. If every image coordinate is integral the vector vanishes.
Separately, a sum with pairwise coprime denominators can be integral
only when every term is integral.
-/

namespace GrossCrossings.Directional.ThreeVanishing

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K δ : ℝ}

/-- No positivity assumptions on the bounds are needed, even for the
empty index type. -/
theorem row_bound (Z : Matrix ι ι ℝ) (α : ι → ℝ)
    (hZ : ∀ i j, |Z i j| ≤ K) (hα : ∀ j, |α j| ≤ δ) (i : ι) :
    |(Z *ᵥ α) i| ≤ (Fintype.card ι : ℝ) * K * δ := by
  change |∑ j, Z i j * α j| ≤ _
  calc
    _ ≤ ∑ j, |Z i j * α j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, K * δ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hZ i j) (hα j) (abs_nonneg _) ((abs_nonneg _).trans (hZ i j))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- Integer-valued relations on an open small box force vanishing. -/
theorem vanish [DecidableEq ι] (Z : Matrix ι ι ℝ) (α : ι → ℝ)
    (hdet : Z.det ≠ 0) (hZ : ∀ i j, |Z i j| ≤ K) (hα : ∀ j, |α j| ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) * K * δ < 1)
    (hInt : ∀ i, ∃ n : ℤ, (Z *ᵥ α) i = (n : ℝ)) :
    α = 0 := by
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  rw [mulVec_zero]
  funext i
  obtain ⟨n,hn⟩ := hInt i
  have ht := (row_bound Z α hZ hα i).trans_lt hsmall
  rw [hn] at ht ⊢
  by_cases h : n = 0
  · simp [h]
  exact False.elim (ht.not_ge (by exact_mod_cast Int.one_le_abs h))

local notation "C" => AddCircle (1 : ℝ)

private theorem integral_iff (x : ℝ) : (∃ n : ℤ, x = (n : ℝ)) ↔ (x : C) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr fun _ => eq_comm

/-- The denominators may be composite and need not be reduced.
The sum over all local contributions is an integer. -/
theorem separate_denominators (D : κ → ℕ) (x : κ → ℝ)
    (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hx : ∀ i, ∃ n : ℤ, D i * x i = (n : ℝ))
    (h : ∃ n : ℤ, ∑ i, x i = (n : ℝ)) :
    ∀ i, ∃ n : ℤ, x i = (n : ℝ) := by
  let U : κ → C := fun i => (x i : C)
  have hd (i : κ) : addOrderOf (U i) ∣ D i := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    unfold U
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact (integral_iff _).mp (hx i)
  have hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j))) :=
    fun i j hij => Nat.Coprime.of_dvd (hd i) (hd j) (hc hij)
  have hs : ∑ i, (1 : ℤ) • U i = 0 := by
    simp only [one_smul, U]
    rw [← show ((∑ i, x i : ℝ) : C) = ∑ i, (x i : C) from
      map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) x univ]
    exact (integral_iff _).mp h
  intro i
  apply (integral_iff _).mpr
  have hi := addOrderOf_dvd_iff_zsmul_eq_zero.mp
    ((SignTorsion.zero_iff_dvd U hp (fun _ => (1 : ℤ))).mp hs i)
  simpa only [one_smul] using hi

/-- If a finite sum of fractions with pairwise coprime moduli is an integer,
each modulus divides its own signed numerator. -/
theorem numerator_dvd (D : κ → ℕ) (a : κ → ℤ)
    (hD : ∀ i, 0 < D i) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (h : ∃ n : ℤ, (∑ i, (a i : ℝ) / D i) = (n : ℝ)) :
    ∀ i, (D i : ℤ) ∣ a i := by
  have hp (i : κ) : (D i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hD i)).ne'
  have hx (i : κ) : ∃ n : ℤ, (D i : ℝ) * ((a i : ℝ) / D i) = (n : ℝ) :=
    ⟨a i, mul_div_cancel₀ _ (hp i)⟩
  intro i
  obtain ⟨n,hn⟩ := separate_denominators D (fun j => (a j : ℝ) / D j) hc hx h i
  refine ⟨n, ?_⟩
  have h' := (div_eq_iff (hp i)).mp hn
  rw [mul_comm] at h'
  exact_mod_cast h'

end GrossCrossings.Directional.ThreeVanishing
