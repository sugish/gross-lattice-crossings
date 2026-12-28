import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-star matrix in arbitrary rank

Both the determinant and inverse are computed by multiplication of
blocks. The form of the inverse gives the short-vector energy.
-/

namespace GrossCrossings.Directional.SimultaneousMatrix
open Matrix
noncomputable section

abbrev Idx (m : ℕ) := Unit ⊕ Fin m

def raw (m : ℕ) : Matrix (Idx m) (Idx m) ℝ :=
  fromBlocks ((m : ℝ) • 1) (of fun _ _ => -1) (of fun _ _ => -1) ((2 : ℝ) • 1)

def weight (m : ℕ) : ℝ := ((m:ℝ)+1) / (2*m)

def normal (m : ℕ) := weight m • raw m

private theorem factor (m : ℕ) :
    raw m =
    fromBlocks (1 : Matrix Unit Unit ℝ) (of fun _ (_ : Fin m) => -(1/2)) 0
        (1 : Matrix (Fin m) (Fin m) ℝ) *
    fromBlocks (((m:ℝ)/2) • (1 : Matrix Unit Unit ℝ)) 0 (of fun _ _ => -1) ((2:ℝ) • 1) := by
  rw [raw, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, zero_add,
    Matrix.mul_smul, Matrix.mul_one]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply]
  ring

theorem det_raw (m : ℕ) : (raw m).det = ((m:ℝ)/2) * 2^m := by
  rw [factor, Matrix.det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

theorem det_normal (m : ℕ) : (normal m).det =
    weight m ^ (m+1) * (((m:ℝ)/2) * 2^m) := by
  rw [normal, det_smul, det_raw]
  simp [Nat.add_comm]

theorem thresholds :
    (normal 3).det = 64 / 27 ∧ (normal 4).det = 3125 / 1024 := by
  norm_num [det_normal, weight]

def numerator (m : ℕ) : Matrix (Idx m) (Idx m) ℝ :=
  fromBlocks ((4:ℝ) • 1) (of fun _ _ => 2) (of fun _ _ => 2)
    ((m:ℝ) • 1 + of fun _ _ => 1)

def metric (m : ℕ) := ((m:ℝ)+1)⁻¹ • numerator m

theorem raw_mul (m : ℕ) : raw m * numerator m = (2*(m:ℝ)) • 1 := by
  rw [raw, numerator, fromBlocks_multiply, ← Matrix.fromBlocks_one, fromBlocks_smul]
  simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> ring

theorem inverse {m : ℕ} (hm : 0 < m) : normal m * metric m = 1 := by
  rw [normal, metric, Matrix.smul_mul, Matrix.mul_smul, raw_mul, smul_smul, smul_smul]
  have hc : weight m * (((m:ℝ)+1)⁻¹ * (2*(m:ℝ))) = 1 := by
    unfold weight
    field_simp
  rw [mul_assoc, hc, one_smul]

def coordinates {m : ℕ} (a : ℝ) (z : Fin m → ℝ) : Idx m → ℝ := Sum.elim (fun _ => a) z

theorem action {m : ℕ} (a : ℝ) (z : Fin m → ℝ) :
    numerator m *ᵥ coordinates a z =
      coordinates (4*a + 2*∑ i, z i) (fun i => 2*a + ((m:ℝ)*z i + ∑ j, z j)) := by
  rw [numerator, fromBlocks_mulVec]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  cases i <;> simp [coordinates, Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem form {m : ℕ} (a : ℝ) (z : Fin m → ℝ) :
    coordinates a z ⬝ᵥ (metric m *ᵥ coordinates a z) =
      ((2*a + ∑ i, z i)^2 + (m:ℝ) * ∑ i, z i^2) / ((m:ℝ)+1) := by
  rw [metric, Matrix.smul_mulVec, action, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp [coordinates, dotProduct, Fintype.sum_sum_type]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul]
  have he : ∑ i, z i * ((m:ℝ) * z i) = (m:ℝ) * ∑ i, z i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  ring

end
end GrossCrossings.Directional.SimultaneousMatrix
