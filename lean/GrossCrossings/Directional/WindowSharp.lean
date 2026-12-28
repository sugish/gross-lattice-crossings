import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The closed endpoint for an extra short direction

Use two columns meeting at sixty degrees and mutually perpendicular
remaining axes. Coordinates are ordinary real column vectors, with
Euclidean squared length given by a sum of squares.
-/

namespace GrossCrossings.Directional.WindowSharp

noncomputable section

open Matrix

variable {n : ℕ} {a b : Fin n} {r : ℝ}

/-- A scaled planar hexagonal basis with orthogonal extra axes. -/
def hex (a b : Fin n) (r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if j = i then r * (if i = b then Real.sqrt 3 / 2 else 1) else 0) +
    (if j = b then (if i = a then r / 2 else 0) else 0)

theorem det_hex (hab : a < b) (r : ℝ) :
    (hex a b r).det = r ^ n * (Real.sqrt 3 / 2) := by
  have hu : (hex a b r).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    by_cases h : j = b
    · have hai : i ≠ a := (hab.trans (h ▸ hj : b < i)).ne'
      simp [hex, hj.ne, hai]
    · simp [hex, hj.ne, h]
  have hd (i : Fin n) : hex a b r i i =
      r * (if i = b then Real.sqrt 3 / 2 else 1) := by
    by_cases hi : i = b
    · simp [hex, hi, hab.ne']
    · simp [hex, hi]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp_rw [hd]
  rw [Finset.prod_mul_distrib]
  simp

/-- The norm form is integral after dividing out the squared radius. -/
theorem length_formula (hab : a < b) (r : ℝ) (z : Fin n → ℝ) :
    ∑ i, ((hex a b r *ᵥ z) i) ^ 2 =
    r ^ 2 * ((∑ i, z i ^ 2) + z a * z b) := by
  have mv (i : Fin n) : (hex a b r *ᵥ z) i =
      r * (if i = b then Real.sqrt 3 / 2 else 1) * z i +
      (if i = a then r / 2 else 0) * z b := by
    simp [Matrix.mulVec, dotProduct, hex, add_mul, ite_mul, Finset.sum_add_distrib]
  have hi (i : Fin n) : ((hex a b r *ᵥ z) i) ^ 2 =
      r ^ 2 * z i ^ 2 +
      (if i = a then r ^ 2 * (z a * z b + z b ^ 2 / 4) else 0) -
      (if i = b then r ^ 2 * z b ^ 2 / 4 else 0) := by
    rw [mv]
    by_cases ha : i = a
    · simp [ha, hab.ne]
      ring
    by_cases hb : i = b
    · simp only [hb, ↓reduceIte, if_neg hab.ne', zero_mul, add_zero, mul_pow, div_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      ring
    · simp [ha, hb, mul_pow]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

theorem no_shorter (hab : a < b) (r : ℝ) (z : Fin n → ℤ)
    (hz : hex a b r *ᵥ (fun i => (z i : ℝ)) ≠ 0) :
    r ^ 2 ≤ ∑ i, ((hex a b r *ᵥ fun j => (z j : ℝ)) i) ^ 2 := by
  let x := hex a b r *ᵥ (fun j => (z j : ℝ))
  have he : 0 < ∑ i, (x i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  dsimp [x] at he
  rw [length_formula hab] at he ⊢
  have hp := pos_of_mul_pos_right he (sq_nonneg r)
  have hq : 0 < (∑ i, z i ^ 2) + z a * z b := by exact_mod_cast hp
  have hr : (1 : ℝ) ≤ (∑ i, (z i : ℝ) ^ 2) + (z a : ℝ) * z b := by
    exact_mod_cast (show 1 ≤ (∑ i, z i ^ 2) + z a * z b from hq)
  exact le_mul_of_one_le_right (sq_nonneg r) hr

theorem col_length (hab : a < b) (r : ℝ) (j : Fin n) :
    ∑ i, ((hex a b r).col j i) ^ 2 = r ^ 2 := by
  rw [← Matrix.mulVec_single_one, length_formula hab]
  have aux : ∑ i : Fin n, ((Pi.single j 1 : Fin n → ℝ) i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  rw [aux]
  by_cases hj : a = j
  · simp [← hj, hab.ne']
  · simp [hj]

theorem extra_length (hab : a < b) (r : ℝ) :
    ∑ i, (((hex a b r).col b - (hex a b r).col a) i) ^ 2 = r ^ 2 := by
  let x : Fin n → ℝ := Pi.single b 1 - Pi.single a 1
  have he : (hex a b r).col b - (hex a b r).col a = hex a b r *ᵥ x := by
    simp [x, Matrix.mulVec_sub]
  rw [he, length_formula hab]
  have hs : ∑ i, (x i) ^ 2 = ∑ i ∈ ({a,b} : Finset (Fin n)), (x i) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [x, hi.1, hi.2]
  rw [hs, Finset.sum_pair hab.ne]
  simp [x, hab.ne, hab.ne']

theorem extra_line {M : Matrix (Fin n) (Fin n) ℝ} (hl : LinearIndependent ℝ M.col)
    (hab : a < b) (j : Fin n) (t : ℝ) : M.col b - M.col a ≠ t • M.col j := by
  intro he
  have hx : Pi.single b (1 : ℝ) - Pi.single a 1 = t • (Pi.single j (1 : ℝ)) := by
    apply (Matrix.mulVec_injective_iff.mpr hl)
    simp [Matrix.mulVec_sub, Matrix.mulVec_smul, he]
  by_cases hj : a = j
  · simpa [← hj, hab.ne'] using congrFun hx b
  · simpa [hj, hab.ne] using congrFun hx a

/-- For every dimension at least two there is a real determinant-one basis
of length r and an integer difference giving another line of the same length.
All nonzero integer combinations have at least this length. -/
theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      0 < r ∧ r ^ n = 2 / Real.sqrt 3 ∧ M.det = 1 ∧
      LinearIndependent ℝ M.col ∧ a < b ∧
      (∀ j, ∑ i, (M.col j i) ^ 2 = r ^ 2) ∧
      (∑ i, ((M.col b - M.col a) i) ^ 2 = r ^ 2) ∧
      (∀ j (t : ℝ), M.col b - M.col a ≠ t • M.col j) ∧
      (∀ z : Fin n → ℤ, M *ᵥ (fun j => (z j : ℝ)) ≠ 0 →
        r ^ 2 ≤ ∑ i, ((M *ᵥ fun j => (z j : ℝ)) i) ^ 2) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a < b := Fin.mk_lt_mk.mpr (by decide)
  let r := (2 / Real.sqrt 3) ^ (n : ℝ)⁻¹
  have hp : 0 < r := by unfold r; positivity
  have hr : r ^ n = 2 / Real.sqrt 3 := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hd : (hex a b r).det = 1 := by
    rw [det_hex hab, hr]
    have : 0 < Real.sqrt 3 := by positivity
    field_simp
  have hl := Matrix.linearIndependent_cols_of_det_ne_zero (hd.trans_ne one_ne_zero)
  exact ⟨r, hex a b r, a, b, hp, hr, hd, hl, hab, col_length hab r, extra_length hab r,
    extra_line hl hab, no_shorter hab r⟩

end

end GrossCrossings.Directional.WindowSharp
