import GrossCrossings.Directional.FrobeniusSupport
import GrossCrossings.Directional.FrobeniusGcdMoment
import GrossCrossings.Directional.FrobeniusGcdLog
import GrossCrossings.Directional.FrobeniusMomentAll

/-!
# A tail estimate uniform in the last denominator

On the exceptional part of the support, the normalization forces
log q to be controlled by log R and log gcd. Spending one extra gcd
moment removes the dependence on q at fixed R.
-/

open Finset
open GrossCrossings.Directional
open GrossCrossings.Directional.FrobeniusSupport (W)
open GrossCrossings.Directional.FrobeniusWitness (weak)
open GrossCrossings.Directional.FrobeniusBudget
open GrossCrossings.Directional.FrobeniusMomentAll (D base D_pos base_nonneg weak_le)

namespace GrossCrossings.Directional.FrobeniusUniformTail

variable {ι : Type*} [Fintype ι] {q n k : ℕ} {Y R : ℝ}

/-- The large-divisor alternative consumes a single additional power of
the logarithm of the gcd. -/
theorem log_budget (hn : 2 ≤ n) (hq : 1 < q) (hR : 1 ≤ R) (hy : 0 < Y)
    (hY : R ^ n * Y ^ n * (q : ℝ) = (2 * c n) ^ n * (q : ℝ) ^ n)
    (hk : 0 < k) (hkY : Y ≤ (k : ℝ) ^ 2) :
    Real.log q ≤ 2 * (n : ℝ) * (1 + Real.log R) * (1 + Real.log k) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 1 ≤ 2 * c n := by unfold c; nlinarith
  have hcl := Real.log_nonneg hc
  have hlq := Real.log_nonneg (by exact_mod_cast hq.le : (1 : ℝ) ≤ q)
  have hlk := Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)
  have hlR := Real.log_nonneg hR
  have hyl := Real.log_le_log hy hkY
  rw [Real.log_pow, Nat.cast_ofNat] at hyl
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hc' : 0 < 2 * c n := zero_lt_one.trans_le hc
  have h := congrArg Real.log hY
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at h
  have hsum : Real.log q ≤ (n : ℝ) * Real.log R + (n : ℝ) * (2 * Real.log k) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hcl,
      mul_le_mul_of_nonneg_left hyl (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hn' hlq]
  refine hsum.trans ?_
  rw [← mul_add, mul_comm 2 (n : ℝ), mul_assoc (n : ℝ), mul_assoc (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hlR hlk]) (Nat.cast_nonneg _)

noncomputable def A (n : ℕ) : ℝ := (2 * (n : ℝ)) ^ n
noncomputable def B (n : ℕ) : ℝ := FrobeniusGrouped.C n * (2 * n)

theorem A_pos (hn : 2 ≤ n) : 0 < A n := by
  have : 0 < n := by omega
  unfold A
  positivity

theorem B_nonneg (n : ℕ) : 0 ≤ B n :=
  mul_nonneg (FrobeniusGrouped.C_nonneg _) (by positivity)

/-- Insert a factor log q before summing over residues. -/
theorem weighted (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hR : 1 ≤ R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (hk : 0 < k) (S : Finset (ι → ℕ)) :
    Real.log q * (∑ j ∈ S, W Y k j) ≤
      Real.log q * A (Fintype.card ι) +
        B (Fintype.card ι) * (1 + Real.log R) * (1 + Real.log k) ^ (Fintype.card ι - 1) := by
  have hlq := Real.log_nonneg (by exact_mod_cast hq.le : (1 : ℝ) ≤ q)
  have hlk := Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)
  have hlR := Real.log_nonneg hR
  have hb := B_nonneg (Fintype.card ι)
  rcases FrobeniusSupport.sum_le hn hy hk S with hs | ⟨_, hkY, hs⟩
  · exact (mul_le_mul_of_nonneg_left hs hlq).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hlq (A_pos hn).le))
  refine (mul_le_mul (log_budget hn hq hR hy hY hk hkY) hs
    (sum_nonneg fun j _ => FrobeniusSupport.W_nonneg hy.le _ _) (by positivity)).trans_eq ?_
  rw [show Fintype.card ι - 1 = Fintype.card ι - 2 + 1 by omega, pow_succ]
  unfold B
  ring

noncomputable def E (n : ℕ) : ℝ := A n + B n * FrobeniusGcdMoment.K (n - 1) *
  FrobeniusGcdLog.K (n - 1 + 2)

theorem E_pos (hn : 2 ≤ n) : 0 < E n :=
  add_pos_of_pos_of_nonneg (A_pos hn)
    (mul_nonneg (mul_nonneg (B_nonneg n) (FrobeniusGcdMoment.K_nonneg _))
      (FrobeniusGcdLog.K_pos _).le)

/-- Divide out the logarithm after averaging over all residues. -/
theorem average (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hR : 1 ≤ R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (S : Finset (ι → ℕ)) :
    (∑ t ∈ range q, ∑ j ∈ S, W Y (q.gcd t) j) / (q : ℝ) ≤
      E (Fintype.card ι) * (1 + Real.log R) := by
  have hq' : 0 < q := by omega
  have hlog := Real.log_pos (by exact_mod_cast hq : (1 : ℝ) < q)
  have hlR := Real.log_nonneg hR
  have hb := B_nonneg (Fintype.card ι)
  have hg := FrobeniusGcdMoment.K_nonneg (Fintype.card ι - 1)
  have hm := (FrobeniusGcdMoment.sum_le (Fintype.card ι - 1) hq').trans
    (mul_le_mul_of_nonneg_left (FrobeniusGcdLog.bound (Fintype.card ι - 1 + 2) hq)
      (by positivity))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < q)]
  apply le_of_mul_le_mul_left _ hlog
  rw [mul_sum]
  refine (sum_le_sum (s := range q) fun t _ =>
    weighted hn hq hR hy hY (Nat.gcd_pos_of_pos_left t hq') S).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum]
  have ha : Real.log q * A (Fintype.card ι) ≤
      Real.log q * A (Fintype.card ι) * (1 + Real.log R) :=
    le_mul_of_one_le_right (mul_nonneg hlog.le (A_pos hn).le) (le_add_of_nonneg_right hlR)
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq ?_
  unfold E
  ring

/-- Dimension-only coefficient of the uniform tail estimate. -/
noncomputable def K (n : ℕ) : ℝ := D n * (base n + E n)

theorem K_pos (hn : 2 ≤ n) : 0 < K n :=
  mul_pos (D_pos hn) (add_pos_of_nonneg_of_pos (base_nonneg _) (E_pos hn))

/-- The fixed-threshold weak statistic is bounded uniformly over all moduli.
The loss is logarithmic in the threshold alone. -/
theorem upper (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hR : 1 ≤ R) :
    weak ι q R ≤ K (Fintype.card ι) * (1 + Real.log R) := by
  classical
  have hR' : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨Y, hy, hY⟩ := exists_Y (by omega : 0 < Fintype.card ι) (by omega : 0 < q) hR'
  refine (weak_le hn hq hR' hy hY).trans ?_
  unfold K
  rw [mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (D_pos hn).le
  exact add_le_add (le_mul_of_one_le_right (base_nonneg _)
    (le_add_of_nonneg_right (Real.log_nonneg hR))) (average hn hq hR hy hY _)

end GrossCrossings.Directional.FrobeniusUniformTail
