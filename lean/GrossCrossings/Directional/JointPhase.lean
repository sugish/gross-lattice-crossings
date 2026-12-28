import GrossCrossings.Directional.CrossDual
import Mathlib.Tactic.Linarith

/-!
# Joint bounds for moving partner frequencies

This is the finite step of the restricted-diagonal estimate. The fourth
moment of the original coefficients and the arithmetic count of equal
partner frequencies are separate inputs.
-/

namespace GrossCrossings.Directional.JointPhase

open Finset

variable {d : ℕ} [NeZero d] {ι κ : Type*}

noncomputable section

/-- A prefix of the harmonics, with every partner already summed. -/
def wave (L : Finset ι) (f : ι → ZMod d) (j : ZMod d) : ℂ :=
  ∑ x ∈ L, ZMod.stdAddChar (j * f x)

/-- Ordered coincidences keep all repetitions of a partner frequency. -/
def collisions (L : Finset ι) (f : ι → ZMod d) : ℝ :=
  ∑ x ∈ L, ((L.filter fun y => f x = f y).card : ℝ)

/-- Orthogonality on the whole grid controls the mixed moment on
any subset, in particular on the reduced residues. -/
theorem joint (S : Finset (ZMod d)) (A : ZMod d → ℂ)
    (L : Finset ι) (f : ι → ZMod d) :
    (∑ j ∈ S, ‖A j‖ ^ 2 * ‖wave L f j‖) ^ 2 ≤
    (∑ j ∈ S, ‖A j‖ ^ 4) * ((d : ℝ) * collisions L f) := by
  have hc := sum_mul_sq_le_sq_mul_sq S (fun j => ‖A j‖ ^ 2) (fun j => ‖wave L f j‖)
  simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun j _ => by positivity)
  calc
    _ ≤ ∑ j : ZMod d, ‖wave L f j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := CrossDual.packet_collisions L f

/-- If all prefixes satisfy the same collision estimate, bound the
total charge from an arbitrary nonnegative-coefficient majorant. -/
theorem majorant (S : Finset (ZMod d)) (A : ZMod d → ℂ)
    (T : Finset κ) (L : κ → Finset ι) (f : ι → ZMod d)
    (N : ZMod d → ℝ) {M W P C : ℝ}
    (hW : 0 ≤ W)
    (hN : ∀ j ∈ S, N j ≤ M + W * ∑ t ∈ T, ‖wave (L t) f j‖)
    (hP : ∑ j ∈ S, ‖A j‖ ^ 4 ≤ P)
    (hC : ∀ t ∈ T, collisions (L t) f ≤ C) :
    (∑ j ∈ S, ‖A j‖ ^ 2 * N j) ≤
      M * (∑ j ∈ S, ‖A j‖ ^ 2) + W * T.card * Real.sqrt (P * (d * C)) := by
  have hP₀ : 0 ≤ P := (sum_nonneg fun j _ => by positivity).trans hP
  have hpref (t : κ) (ht : t ∈ T) :
      (∑ j ∈ S, ‖A j‖ ^ 2 * ‖wave (L t) f j‖) ≤ Real.sqrt (P * (d * C)) := by
    apply le_trans (le_abs_self _)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    apply (joint S A (L t) f).trans
    exact mul_le_mul hP (mul_le_mul_of_nonneg_left (hC t ht) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)) hP₀
  calc
    _ ≤ ∑ j ∈ S, (M * ‖A j‖ ^ 2 + W * ∑ t ∈ T, ‖A j‖ ^ 2 * ‖wave (L t) f j‖) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hN j hj) (sq_nonneg _)).trans_eq (by ring)
    _ = M * (∑ j ∈ S, ‖A j‖ ^ 2) +
        W * ∑ t ∈ T, ∑ j ∈ S, ‖A j‖ ^ 2 * ‖wave (L t) f j‖ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    _ ≤ _ := by
      apply add_le_add_right
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hW
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hpref

/-- Expand a geometric square using prefixes of lengths below Y. -/
theorem geometric_square {z : ℂ} (hz : ‖z‖ = 1) (Y : ℕ) :
    ‖∑ m ∈ range Y, z ^ m‖ ^ 2 =
      (Y : ℝ) + 2 * ∑ t ∈ range Y, (∑ m ∈ range t, z ^ (m + 1)).re := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    have hgeom : (∑ m ∈ range (Y+1), z ^ m) = 1 + z * ∑ m ∈ range Y, z ^ m := by
      rw [sum_range_succ', pow_zero, add_comm, mul_sum]
      simp only [pow_succ']
    have hstep (w : ℂ) : ‖1 + z*w‖ ^ 2 = 1 + ‖w‖ ^ 2 + 2 * (z*w).re := by
      rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
        Complex.normSq_eq_norm_sq, norm_mul, hz]
      simp
    rw [hgeom, hstep, ih, sum_range_succ (fun t => (∑ m ∈ range t, z ^ (m + 1)).re)]
    simp only [Nat.cast_add, Nat.cast_one, ← mul_sum, pow_succ']
    ring

/-- Center before taking absolute values so each prefix keeps all of
the partner labels in the same sum. -/
theorem centered (P : Finset κ) (z : κ → ℂ) (hz : ∀ i ∈ P, ‖z i‖ = 1) (Y : ℕ) :
    |(∑ i ∈ P, ‖∑ m ∈ range Y, z i ^ m‖ ^ 2) - (P.card : ℝ) * Y| ≤
      2 * ∑ t ∈ range Y, ‖∑ i ∈ P, ∑ m ∈ range t, z i ^ (m + 1)‖ := by
  rw [sum_congr rfl (fun i hi => geometric_square (hz i hi) Y), sum_add_distrib,
    sum_const, nsmul_eq_mul, add_sub_cancel_left, ← mul_sum, sum_comm, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun t _ => ?_
  rw [← Complex.re_sum]
  exact Complex.abs_re_le_norm _

/-- Every high label sees a collection of neighbors bounded by the
same scalar as its centered Fejér count. -/
theorem symmetric_charge (I : Finset ι) (P : ι → ι → ℝ)
    (A : ι → ℂ) (hP : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ P i j)
    (hs : ∀ i ∈ I, ∀ j ∈ I, P i j = P j i) :
    (∑ i ∈ I, ∑ j ∈ I, P i j * ‖A i‖ * ‖A j‖) ≤
      ∑ i ∈ I, ‖A i‖ ^ 2 * ∑ j ∈ I, P i j := by
  have h :
      (∑ i ∈ I, ∑ j ∈ I, P i j * ‖A i‖ * ‖A j‖) ≤
      ∑ i ∈ I, ∑ j ∈ I, (‖A i‖ ^ 2 / 2 * P i j + ‖A j‖ ^ 2 / 2 * P j i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [← hs i hi j hj]
    linarith only [mul_nonneg (hP i hi j hj) (sq_nonneg (‖A i‖ - ‖A j‖))]
  apply h.trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => ‖A j‖ ^ 2 / 2 * P j i), ← sum_add_distrib]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [← mul_sum]
  ring


theorem diagonal_exponents {β : ℝ} (hb : β < 3 / 4) :
    -3 + 4*β < 0 ∧ -5/2 + 11*β/4 < 0 := by
  constructor <;> linarith

theorem shared_exponents {β : ℝ} (hb : β < 2 / 3) :
    -2 + 3*β < 0 ∧ -3/2 + 7*β/4 < 0 := by
  constructor <;> linarith

end

end GrossCrossings.Directional.JointPhase
