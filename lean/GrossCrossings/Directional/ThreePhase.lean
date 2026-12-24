import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coding a minimum by equal blocks

For N codes and a positive block width D, formula (2) of three-phase.md
uses the quotient of the minimum by D, reduced modulo N. We check the
phase intervals and the exact sum over any full period of integers.
This does not assume or prove that actual lattice minima are uniform.
-/

namespace GrossCrossings.Directional.ThreePhase

open Finset

variable {N D j d₁ : ℕ}

/-- The label before applying the chosen bijection to residue tuples. -/
def code (N D d₁ : ℕ) : ℕ := d₁ / D % N

theorem code_lt (hN : 0 < N) (D d₁ : ℕ) : code N D d₁ < N :=
  Nat.mod_lt _ hN

theorem periodic (hD : 0 < D) (N d₁ : ℕ) :
    code N D (d₁ + N * D) = code N D d₁ := by
  rw [code, code, Nat.add_mul_div_right _ _ hD, Nat.add_mod_right]

theorem periods (hD : 0 < D) (N d₁ q : ℕ) :
    code N D (d₁ + N * D * q) = code N D d₁ := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodic hD, ih]

theorem code_mod (hD : 0 < D) (N d₁ : ℕ) :
    code N D (d₁ % (N * D)) = code N D d₁ := by
  have h := periods hD N (d₁ % (N * D)) (d₁ / (N * D))
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem block_iff (hD : 0 < D) (h : d₁ < N * D) :
    code N D d₁ = j ↔ j * D ≤ d₁ ∧ d₁ < (j + 1) * D := by
  rw [code, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hD).2 h),
    Nat.le_antisymm_iff, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hD,
    Nat.le_div_iff_mul_le hD, and_comm]

/-- After clearing denominators this is membership of the fractional
phase d₁/(N*D) in the half-open interval from j/N to (j+1)/N. -/
theorem phase_iff (hN : 0 < N) (hD : 0 < D) (d₁ j : ℕ) :
    code N D d₁ = j ↔
      j * (N * D) ≤ d₁ % (N * D) * N ∧
      d₁ % (N * D) * N < (j + 1) * (N * D) := by
  rw [← code_mod hD N d₁, block_iff hD (Nat.mod_lt _ (Nat.mul_pos hN hD)),
    Nat.mul_left_comm j N D, Nat.mul_left_comm (j + 1) N D,
    Nat.mul_comm (d₁ % (N * D)) N]
  exact ⟨fun h => ⟨Nat.mul_le_mul_left N h.1, Nat.mul_lt_mul_of_pos_left h.2 hN⟩,
    fun h => ⟨Nat.le_of_mul_le_mul_left h.1 hN, Nat.lt_of_mul_lt_mul_left h.2⟩⟩

theorem block_eq (hD : 0 < D) (hj : j < N) :
    (range (N * D)).filter (fun i => code N D i = j) =
      Ico (j * D) ((j + 1) * D) := by
  ext i
  rw [mem_filter, mem_range, mem_Ico]
  constructor
  · exact fun ⟨hi, he⟩ => (block_iff hD hi).1 he
  · intro hi
    have h := hi.2.trans_le (Nat.mul_le_mul_right D hj)
    exact ⟨h, (block_iff hD h).2 hi⟩

theorem card_block (hD : 0 < D) (hj : j < N) :
    ((range (N * D)).filter (fun i => code N D i = j)).card = D := by
  rw [block_eq hD hj, Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]

/-- Any weighting of the codes has the same total on every full period. -/
theorem sum_period {G : Type*} [AddCancelCommMonoid G] (hN : 0 < N) (hD : 0 < D)
    (f : ℕ → G) (a : ℕ) :
    ∑ i ∈ range (N * D), f (code N D (a + i)) = ∑ j ∈ range N, D • f j := by
  induction a with
  | zero =>
    simp only [Nat.zero_add]
    have hm : ∀ i ∈ range (N * D), code N D i ∈ range N :=
      fun i _ => mem_range.mpr (code_lt hN D i)
    rw [← sum_fiberwise_of_maps_to' hm f]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_const, card_block hD (mem_range.mp hj)]
  | succ a ih =>
    have h := sum_range_succ (fun i => f (code N D (a + i))) (N * D)
    rw [sum_range_succ', periodic hD, Nat.add_zero, ih] at h
    simp only [← Nat.add_assoc, Nat.add_right_comm a _ 1] at h
    exact add_right_cancel h

end GrossCrossings.Directional.ThreePhase
