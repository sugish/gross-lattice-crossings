import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two obstructions to using spacing alone

Frequencies may have distinct labels even when their values agree. The
neighbourhood relation counts the label itself. A large-sieve estimate
valid for arbitrary coefficients must allow a test focused on a single
row. This does not give a lower bound for a particular arithmetic choice
of coefficients.
-/

noncomputable section
namespace GrossCrossings.Directional.ReturnCrowding

open Finset
open scoped ComplexConjugate

variable {ι κ : Type*}

/-- If every pair assigned to the same box is near, the number of ordered
near pairs, including diagonal pairs, times the box count is at least
the square of the label count. Empty boxes are allowed. -/
theorem pair_count [Fintype κ] [DecidableEq κ] (S : Finset ι) (box : ι → κ)
    (near : ι → ι → Prop) [DecidableRel near]
    (hsame : ∀ i ∈ S, ∀ j ∈ S, box j = box i → near i j) :
    (S.card : ℝ) ^ 2 ≤ (Fintype.card κ : ℝ) *
      ∑ i ∈ S, ((S.filter (near i)).card : ℝ) := by
  let n (b : κ) : ℝ := ((S.filter fun j => box j = b).card : ℝ)
  have total : (∑ b, n b) = (S.card : ℝ) := by
    simpa only [n, sum_const, nsmul_eq_mul, mul_one] using
      (sum_fiberwise S box (fun _ => (1 : ℝ)))
  have pairs : (∑ b, n b ^ 2) = ∑ i ∈ S, n (box i) := by
    rw [← sum_fiberwise S box (fun i => n (box i))]
    refine sum_congr rfl fun b _ => ?_
    have he : (∑ i ∈ S with box i = b, n (box i)) =
        ∑ _i ∈ S.filter (fun i => box i = b), n b :=
      sum_congr rfl fun _ hi => congrArg n (mem_filter.mp hi).2
    rw [he, sum_const, nsmul_eq_mul, sq]
  have hc : (∑ b, n b) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ b, n b ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
      (fun _ => (1 : ℝ)) n
  rw [total, pairs] at hc
  apply hc.trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  obtain ⟨hjS, hji⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjS, hsame i hi j hjS hji⟩

/-- For J positive, at least L²/J ordered pairs occur. -/
theorem crowding {J : ℕ} (hJ : 0 < J) (S : Finset ι) (box : ι → Fin J)
    (near : ι → ι → Prop) [DecidableRel near]
    (hsame : ∀ i ∈ S, ∀ j ∈ S, box j = box i → near i j) :
    (S.card : ℝ) ^ 2 / (J : ℝ) ≤
      ∑ i ∈ S, ((S.filter (near i)).card : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hJ : (0 : ℝ) < J), mul_comm]
  simpa only [Fintype.card_fin] using pair_count S box near hsame

/-- The conjugates of a unimodular row have energy L and yield output
energy at least L² on any row set containing that row. -/
theorem row_witness (I : Finset ι) (S : Finset κ) (A : ι → κ → ℂ)
    {i₀ : ι} (hi : i₀ ∈ I) (hrow : ∀ j ∈ S, ‖A i₀ j‖ = 1) :
    ∃ c : κ → ℂ, (∑ j ∈ S, ‖c j‖ ^ 2) = (S.card : ℝ) ∧
      (S.card : ℝ) ^ 2 ≤ ∑ i ∈ I, ‖∑ j ∈ S, A i j * c j‖ ^ 2 := by
  let c (j : κ) := conj (A i₀ j)
  refine ⟨c, ?_, ?_⟩
  · calc
      _ = ∑ _j ∈ S, (1 : ℝ) := by
        refine sum_congr rfl fun j hj => ?_
        unfold c
        rw [Complex.norm_conj, hrow j hj, one_pow]
      _ = _ := by simp
  · have he : (∑ j ∈ S, A i₀ j * c j) = (S.card : ℂ) := by
      calc
        _ = ∑ _j ∈ S, (1 : ℂ) := by
          refine sum_congr rfl fun j hj => ?_
          simp [c, Complex.mul_conj, Complex.normSq_eq_norm_sq, hrow j hj]
        _ = _ := by simp
    calc
      _ = ‖∑ j ∈ S, A i₀ j * c j‖ ^ 2 := by rw [he, Complex.norm_natCast]
      _ ≤ _ := single_le_sum (f := fun i => ‖∑ j ∈ S, A i j * c j‖ ^ 2)
        (fun _ _ => sq_nonneg _) hi

/-- The normalized large-sieve constant must be at least L/N if the
estimate is asserted for every coefficient vector. N may be a real
interval scale instead of the exact size of I. -/
theorem large_sieve_lower (I : Finset ι) (S : Finset κ) (A : ι → κ → ℂ)
    {i₀ : ι} (hi : i₀ ∈ I) (hrow : ∀ j ∈ S, ‖A i₀ j‖ = 1)
    (hS : S.Nonempty) {N C : ℝ} (hN : 0 < N)
    (hbound : ∀ c : κ → ℂ, (∑ i ∈ I, ‖∑ j ∈ S, A i j * c j‖ ^ 2) ≤
      C * N * ∑ j ∈ S, ‖c j‖ ^ 2) :
    (S.card : ℝ) / N ≤ C := by
  obtain ⟨c, hc, he⟩ := row_witness I S A hi hrow
  have h := he.trans (hbound c)
  rw [hc, sq] at h
  rw [div_le_iff₀ hN]
  exact le_of_mul_le_mul_right h (by exact_mod_cast card_pos.mpr hS : (0 : ℝ) < S.card)

end GrossCrossings.Directional.ReturnCrowding
