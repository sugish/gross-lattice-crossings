import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite calculations for the fourth-coefficient average

See §§2–3 of `paper/directional/pairs/prime-values-v15.md`.
The complete-period root count and the error in the local k-fold test
are finite identities and inequalities. The last two deductions take
the bounds on the moments as inputs. The sieve and the comparison of
Artin Euler products are paper arguments.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreePrimeValues

open Finset

section Roots

variable {K : Type*} [Field K]

def quartic (v : K) : K := 13 * v ^ 4 + 2 * v ^ 2 - 3

def octic (t j v : K) : K :=
  quartic v ^ 2 + 4 * (v + t - 4 * j) * quartic v - 12 * (v + t) ^ 2

theorem local_difference (t j : K) :
    octic t j 1 - octic t j (-1) = 48 * (2 - t) := by
  unfold octic quartic
  ring

theorem at_sign {t : K} (ht : t ^ 2 = 1) : quartic (-t) = 12 := by
  unfold quartic
  rw [show (-t) ^ 4 = (t ^ 2) ^ 2 by ring, neg_sq, ht]
  ring

/-- A root of G never contributes to a coefficient fiber. -/
theorem no_bad {t v : K} (ht : t ^ 2 = 1) (h12 : (12 : K) ≠ 0)
    (hg : quartic v = 0) (j : K) : octic t j v ≠ 0 := by
  have hv : v + t ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e, at_sign ht] at hg
    exact h12 hg
  simp [octic, hg, mul_ne_zero h12 (pow_ne_zero 2 hv)]

/-- Otherwise there is exactly one coefficient giving a root. -/
theorem bad_iff {v : K} (t j : K) (h16 : (16 : K) ≠ 0)
    (hg : quartic v ≠ 0) :
    octic t j v = 0 ↔ j = octic t 0 v / (16 * quartic v) := by
  rw [eq_div_iff (mul_ne_zero h16 hg)]
  rw [show octic t j v = octic t 0 v - j * (16 * quartic v) by
    unfold octic
    ring, sub_eq_zero, eq_comm]

variable [DecidableEq K] [Fintype K]

/-- Take S to be the nonzero elements for the local factor of the prime-index sieve. -/
theorem complete_period (S : Finset K) {t : K} (ht : t ^ 2 = 1)
    (h12 : (12 : K) ≠ 0) (h16 : (16 : K) ≠ 0) :
    (∑ j : K, (S.filter fun v => octic t j v = 0).card) =
      (S.filter fun v => quartic v ≠ 0).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hg : quartic v = 0
  · simp [hg, no_bad ht h12 hg]
  · simp [hg, bad_iff t _ h16 hg]

end Roots

/-- First-order approximation for the probability that at least one
of k independent local tests fails. -/
theorem local_error (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ k * x - (1 - (1 - x) ^ k) ∧
    k * x - (1 - (1 - x) ^ k) ≤ (k : ℝ) ^ 2 * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recstep : (↑(k + 1 : ℕ) : ℝ) * x - (1 - (1 - x) ^ (k + 1)) =
        (1 - x) * (k * x - (1 - (1 - x) ^ k)) + k * x ^ 2 := by
      rw [pow_succ, Nat.cast_succ]
      ring
    rw [recstep]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx') ih.1) (by positivity)
    · have aux := mul_le_of_le_one_left ih.1 (sub_le_self 1 hx)
      rw [Nat.cast_succ]
      nlinarith only [aux, ih.2, show 0 ≤ (k : ℝ) * x ^ 2 by positivity, sq_nonneg x]

section LocalMoment

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

/-- Fraction of residues in the test set on which the octic vanishes. -/
def localFactor (S : Finset K) (t j : K) : ℝ :=
  ((S.filter fun v => octic t j v = 0).card : ℝ) / S.card

/-- With S the nonzero residues, the sum in this statement is ℓ times
the local failure probability g_k(ℓ). The two degree bounds on root
counts are inputs. The inequality gives the explicit error
0 ≤ k/ℓ - g_k(ℓ) ≤ (4k + 8k²)/(ℓ(ℓ-1)). -/
theorem period_moment (S : Finset K) (hS : S.Nonempty) {t : K}
    (ht : t ^ 2 = 1) (h12 : (12 : K) ≠ 0) (h16 : (16 : K) ≠ 0)
    (hG : (S.filter fun v => quartic v = 0).card ≤ 4)
    (hF : ∀ j : K, (S.filter fun v => octic t j v = 0).card ≤ 8)
    (k : ℕ) :
    let total := ∑ j : K, (1 - (1 - localFactor S t j) ^ k)
    0 ≤ (S.card : ℝ) * (k - total) ∧
    (S.card : ℝ) * (k - total) ≤ 4 * k + 8 * (k : ℝ) ^ 2 := by
  let N := (S.card : ℝ)
  let h := localFactor S t
  let count (j : K) := (S.filter fun v => octic t j v = 0).card
  let miss := (S.filter fun v => quartic v = 0).card
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have exact_count (j : K) : N * h j = count j := by
    change N * ((count j : ℝ) / N) = count j
    exact mul_div_cancel₀ _ hN.ne'
  have hpos (j : K) : 0 ≤ h j := by unfold h localFactor; positivity
  have hone (j : K) : h j ≤ 1 := by
    apply le_of_mul_le_mul_left _ hN
    rw [exact_count, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have htotal : N * (∑ j : K, h j) + miss = N := by
    rw [Finset.mul_sum]
    simp_rw [exact_count]
    have eq : (∑ j : K, count j) + miss = S.card := by
      unfold count miss
      rw [complete_period S ht h12 h16, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    unfold N
    exact_mod_cast eq
  have lower : 0 ≤ (miss : ℝ) := by positivity
  have upper : (miss : ℝ) ≤ 4 := by exact_mod_cast hG
  have hsum : (∑ j : K, h j) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hN
    rw [mul_one]
    linarith only [htotal, lower]
  let e (j : K) := (k : ℝ) * h j - (1 - (1 - h j) ^ k)
  have error (j : K) : N * e j ≤ 8 * (k : ℝ) ^ 2 * h j := by
    have small : N * h j ≤ 8 := by
      rw [exact_count]
      exact_mod_cast hF j
    calc
      _ ≤ N * ((k : ℝ) ^ 2 * h j ^ 2) :=
        mul_le_mul_of_nonneg_left (local_error k (hpos j) (hone j)).2 hN.le
      _ = N * h j * ((k : ℝ) ^ 2 * h j) := by ring
      _ ≤ 8 * ((k : ℝ) ^ 2 * h j) :=
        mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg _) (hpos j))
      _ = _ := by ring
  have herr : 0 ≤ N * (∑ j : K, e j) := by
    exact mul_nonneg hN.le (Finset.sum_nonneg fun j _ => (local_error k (hpos j) (hone j)).1)
  have herr' : N * (∑ j : K, e j) ≤ 8 * (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j : K, 8 * (k : ℝ) ^ 2 * h j := Finset.sum_le_sum fun j _ => error j
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) hsum
  have eq : N * (k - ∑ j : K, (1 - (1 - h j) ^ k)) =
      (miss : ℝ) * k + N * (∑ j : K, e j) := by
    unfold e
    conv_rhs => rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [congrArg (fun x : ℝ => x * k) htotal]
  change 0 ≤ N * (k - ∑ j : K, (1 - (1 - h j) ^ k)) ∧
    N * (k - ∑ j : K, (1 - (1 - h j) ^ k)) ≤ _
  rw [eq]
  exact ⟨add_nonneg (mul_nonneg lower (by positivity)) herr,
    add_le_add (mul_le_mul_of_nonneg_right upper (by positivity)) herr'⟩

end LocalMoment

section Coefficients

variable {ι : Type*}

/-- If V is bounded by the rough count W, its exceptional set at any
positive scale M satisfies the kth-moment inequality of §2. -/
theorem exceptional (J : Finset ι) (V W : ι → ℝ) (k : ℕ) {A M C : ℝ}
    (ha : 0 ≤ A) (hm : 0 < M)
    (hw : ∀ i ∈ J, 0 ≤ W i) (hvw : ∀ i ∈ J, V i ≤ W i)
    (hbound : (∑ i ∈ J, W i ^ k) ≤ C * J.card * M ^ k) :
    ((J.filter fun i => A * M ≤ V i).card : ℝ) * A ^ k ≤ C * J.card := by
  let S := J.filter fun i => A * M ≤ V i
  apply le_of_mul_le_mul_right _ (pow_pos hm k)
  calc
    _ = ∑ _i ∈ S, (A * M) ^ k := by simp [S, mul_pow, mul_assoc]
    _ ≤ ∑ i ∈ S, W i ^ k := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hJ, hV⟩ := Finset.mem_filter.mp hi
      exact pow_le_pow_left₀ (mul_nonneg ha hm.le) (hV.trans (hvw i hJ)) k
    _ ≤ ∑ i ∈ J, W i ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => pow_nonneg (hw i hi) k)
    _ ≤ _ := hbound

/-- First and second moment bounds, on the same coefficient interval,
give a positive proportion of coefficients with many rough values.
There is no assertion here about a lower bound for the prime outputs. -/
theorem positive_proportion (J : Finset ι) (W : ι → ℝ) {c M C : ℝ}
    (hc : 0 ≤ c) (hm : 0 < M)
    (hfirst : 2 * c * M * J.card ≤ ∑ i ∈ J, W i)
    (hsecond : (∑ i ∈ J, W i ^ 2) ≤ C * J.card * M ^ 2) :
    c ^ 2 * J.card ≤ C * ((J.filter fun i => c * M ≤ W i).card : ℝ) := by
  by_cases hJ : J = ∅
  · simp [hJ]
  let S := J.filter fun i => c * M ≤ W i
  have hcard : 0 < (J.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ))
  have hsmall : (∑ i ∈ J, W i) ≤ (∑ i ∈ S, W i) + J.card * (c * M) := by
    rw [show (J.card : ℝ) * (c * M) = ∑ _i ∈ J, c * M by simp]
    unfold S
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_right (mul_nonneg hc hm.le)
    · rename_i hn
      simpa only [zero_add] using (show W i ≤ 0 + c * M by
        rw [zero_add]
        exact le_of_not_ge hn)
  have hbig : c * M * J.card ≤ ∑ i ∈ S, W i := by linarith only [hfirst, hsmall]
  have hcs : (∑ i ∈ S, W i) ^ 2 ≤ S.card * ∑ i ∈ S, W i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) W
  have hsub : (∑ i ∈ S, W i ^ 2) ≤ ∑ i ∈ J, W i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg (W i))
  apply le_of_mul_le_mul_right _ (mul_pos hcard (pow_pos hm 2))
  calc
    _ = (c * M * J.card) ^ 2 := by ring
    _ ≤ (∑ i ∈ S, W i) ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
    _ ≤ S.card * ∑ i ∈ S, W i ^ 2 := hcs
    _ ≤ S.card * (C * J.card * M ^ 2) :=
      mul_le_mul_of_nonneg_left (hsub.trans hsecond) (by positivity)
    _ = _ := by unfold S; ring

end Coefficients

end GrossCrossings.Directional.ThreePrimeValues
