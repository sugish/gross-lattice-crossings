import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing shared-row collision probabilities

The labels are partitioned by their vertical positions. We compare the
probability that all draws land at one position, with and without replacement.
Only the number of positions enters the relative error, even when some
positions have very few or no labels.
-/

open Finset

namespace GrossCrossings.Directional.SignFiberSharedRows

/-- The probability of falling in one specified box decreases when we
sample without replacement. This form needs no nonzero denominators. -/
theorem box_upper {n N : ℕ} (hn : n ≤ N) (r : ℕ) :
    n.descFactorial r * N^r ≤ n^r * N.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : (n-r)*N ≤ n*(N-r) := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
      exact Nat.sub_le_sub_left (by simpa only [mul_comm n r] using Nat.mul_le_mul_left r hn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = ((n-r)*N)*(n.descFactorial r * N^r) := by ring
      _ ≤ (n*(N-r))*(n^r * N.descFactorial r) := Nat.mul_le_mul hs ih
      _ = _ := by ring

/-- Among all words of length `r+1` on `n` labels, a fixed pair of slots
agreeing leaves `n^r` choices. The union bound also holds for `n < r+1`. -/
theorem box_repeats (n r : ℕ) :
    n^(r+1) ≤ n.descFactorial (r+1) + (r+1).choose 2 * n^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : n ≤ (n-(r+1))+(r+1) := by omega
    have hu : n*n.descFactorial (r+1) ≤
        n.descFactorial (r+2) + (r+1)*n^(r+1) := by
      calc
        _ ≤ ((n-(r+1))+(r+1))*n.descFactorial (r+1) := Nat.mul_le_mul_right _ hs
        _ ≤ _ := by
          rw [add_mul, Nat.descFactorial_succ n (r+1)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)) _
    calc
      _ = n*n^(r+1) := by ring
      _ ≤ n*(n.descFactorial (r+1)+(r+1).choose 2*n^r) := Nat.mul_le_mul_left n ih
      _ = n*n.descFactorial (r+1) + (r+1).choose 2*n^(r+1) := by ring
      _ ≤ _ := by
        rw [Nat.choose_succ_succ (r+1) 1, Nat.choose_one_right, add_mul, ← add_assoc]
        exact Nat.add_le_add_right hu _

private theorem paired_powers (a b r : ℕ) :
    a*b^r + b*a^r ≤ a^(r+1)+b^(r+1) := by
  rw [pow_succ, pow_succ]
  rcases le_total a b with h | h
  · nlinarith only [h, Nat.pow_le_pow_left h r]
  · nlinarith only [h, Nat.pow_le_pow_left h r]

variable {ι : Type*} (s : Finset ι) (n : ι → ℕ)

/-- The adjacent power sum comparison by pairing ordered positions. -/
theorem moment_bound (r : ℕ) :
    (∑ v ∈ s, n v) * (∑ v ∈ s, n v ^ r) ≤ s.card * ∑ v ∈ s, n v ^ (r+1) := by
  have h := sum_le_sum (s := s) fun i _ =>
    sum_le_sum (s := s) fun j _ => paired_powers (n i) (n j) r
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, smul_eq_mul] at h
  linarith only [h]

/-- Counting the discarded words before normalizing. The factor
`(r+1).choose 2` accounts for every possible repeated pair. -/
theorem discarded (r : ℕ) :
    (∑ v ∈ s, n v ^ (r+1)) ≤ (∑ v ∈ s, (n v).descFactorial (r+1)) +
      (r+1).choose 2 * (∑ v ∈ s, n v ^ r) := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun v _ => box_repeats (n v) r

/-- Collision probability when each label is drawn independently. -/
noncomputable def C (r : ℕ) : ℝ := ((∑ v ∈ s, n v ^ r : ℕ) : ℝ) / ((∑ v ∈ s, n v : ℕ) : ℝ)^r

/-- Collision probability for an ordered sample of distinct labels. -/
noncomputable def D (r : ℕ) : ℝ :=
  ((∑ v ∈ s, (n v).descFactorial r : ℕ) : ℝ) / ((∑ v ∈ s, n v).descFactorial r : ℝ)

theorem C_eq_sum (r : ℕ) :
    C s n r = ∑ v ∈ s, ((n v : ℝ) / ((∑ u ∈ s, n u : ℕ) : ℝ))^r := by
  simp only [C, mul_pow, inv_pow, div_eq_mul_inv, Nat.cast_sum, Nat.cast_pow, sum_mul]

/-- A specified repeated pair leaves one fewer freely chosen label. -/
theorem fixed_repeat (r : ℕ) :
    ((∑ v ∈ s, n v ^ (r+1) : ℕ) : ℝ) / ((∑ v ∈ s, n v : ℕ) : ℝ)^(r+2) =
      C s n (r+1) / ((∑ v ∈ s, n v : ℕ) : ℝ) := by
  simp only [C, pow_succ _ (r+1), div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]

theorem adjacent_C (r : ℕ) (hN : 0 < ∑ v ∈ s, n v) :
    C s n r ≤ s.card * C s n (r+1) := by
  let N := ∑ v ∈ s, n v
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold C
  rw [← mul_div_assoc, pow_succ, ← div_div]
  apply (le_div_iff₀ hpos).mpr
  rw [div_mul_eq_mul_div, mul_comm _ (N : ℝ)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hpos.le r)
  exact_mod_cast moment_bound s n r

/-- Both inequalities, for sample sizes from one to the total label count.
For the sign fibers take `∑ v ∈ s, n v = 2^h` and `s.card = ℓ`. -/
theorem shared_rows {r : ℕ} (hr : 0 < r) (hN : r ≤ ∑ v ∈ s, n v) :
    (1 - (r.choose 2 : ℝ) * s.card / ((∑ v ∈ s, n v : ℕ) : ℝ)) * C s n r ≤
      D s n r ∧ D s n r ≤ C s n r := by
  let N := ∑ v ∈ s, n v
  let A := ∑ v ∈ s, n v ^ r
  let B := ∑ v ∈ s, (n v).descFactorial r
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (hr.trans_le hN)
  have hp := pow_pos hpos r
  have hd : 0 < (N.descFactorial r : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hN)
  change (1 - (r.choose 2 : ℝ) * s.card / N) * ((A : ℝ) / (N : ℝ)^r) ≤
    (B : ℝ) / N.descFactorial r ∧ (B : ℝ) / N.descFactorial r ≤ (A : ℝ) / (N : ℝ)^r
  constructor
  · have hcount : N*A ≤ N*B + r.choose 2 * s.card * A := by
      rcases r with _ | r
      · omega
      calc
        _ ≤ N*(B + (r+1).choose 2 * (∑ v ∈ s, n v ^ r)) :=
          Nat.mul_le_mul_left N (discarded s n r)
        _ = N*B + (r+1).choose 2 * (N * (∑ v ∈ s, n v ^ r)) := by ring
        _ ≤ _ := by
          rw [mul_assoc ((r+1).choose 2) s.card A]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (moment_bound s n r)) _
    have hreal : (N : ℝ)*A ≤ (N : ℝ)*B + (r.choose 2 : ℝ)*s.card*A := by
      exact_mod_cast hcount
    calc
      _ ≤ (B : ℝ) / (N : ℝ)^r := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hp.le
        field_simp
        linarith only [hreal]
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd
        (by exact_mod_cast Nat.descFactorial_le_pow N r)
  · apply (div_le_div_iff₀ hd hp).mpr
    have hu : B*N^r ≤ A*N.descFactorial r := by
      unfold A B
      rw [sum_mul, sum_mul]
      apply sum_le_sum
      intro v hv
      exact box_upper (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hv) r
    exact_mod_cast hu

end GrossCrossings.Directional.SignFiberSharedRows
