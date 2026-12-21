import GrossCrossings.Directional.FrobeniusMovingSupport
import GrossCrossings.Directional.FrobeniusGcdMoment
import GrossCrossings.Directional.FrobeniusGcdLog

/-!
# Average supported weight over a geometric sweep

Sum all scales for each residue before using the gcd moment. The baseline
is proportional to the number of scales; the logarithmic term is paid once.
-/

open Finset
open GrossCrossings.Directional
open GrossCrossings.Directional.FrobeniusSupport (W)
open GrossCrossings.Directional.FrobeniusTailLower (gcdWeak)

namespace GrossCrossings.Directional.FrobeniusAverageMoment

variable {ι : Type*} [Fintype ι] {q : ℕ} {Y : ℝ}

/-- Keep the length and the arithmetic costs separate. -/
theorem separate {r N : ℕ} {A B G H : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    {S : Finset (ι → ℕ)}
    (hs : ∀ t ∈ range q, (∑ i ∈ range N, ∑ j ∈ S, W (Y / 2 ^ i) (q.gcd t) j) ≤
      (N : ℝ) * A + B * (1 + Real.log (q.gcd t)) ^ r)
    (hg : ∑ t ∈ range q, (1 + Real.log (q.gcd t)) ^ r ≤
      (q : ℝ) * G * (1 + gcdWeak (r + 2) q))
    (hh : 1 + gcdWeak (r + 2) q ≤ H * Real.log q) :
    ∑ i ∈ range N, ∑ t ∈ range q, ∑ j ∈ S, W (Y / 2 ^ i) (q.gcd t) j ≤
      (q : ℝ) * (A * N + B * G * H * Real.log q) := by
  have hlog := hg.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [sum_comm]
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hB)).trans_eq ?_
  ring

theorem combine {N : ℕ} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hq : 1 < q) :
    (q : ℝ) * (A * N + D * Real.log q) ≤
      (q : ℝ) * (A + D) * (N + Real.log q) := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
  rw [mul_assoc (q : ℝ), mul_add (A + D), add_mul, add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
    (by positivity)

noncomputable def K (n : ℕ) : ℝ :=
  (2 * (n : ℝ)) ^ n + FrobeniusMovingSupport.K n *
    FrobeniusGcdMoment.K (n - 1) * FrobeniusGcdLog.K (n - 1 + 2)

theorem K_pos {n : ℕ} (hn : 2 ≤ n) : 0 < K n := by
  have hn' : 0 < n := by omega
  unfold K
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (FrobeniusMovingSupport.K_nonneg n)
      (FrobeniusGcdMoment.K_nonneg _)) (FrobeniusGcdLog.K_pos _).le)

/-- Average all dyadic scales simultaneously for an arbitrary finite
family of boxes. The estimate is uniform in the initial scale. -/
theorem sum_le (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hY : 0 < Y)
    (S : Finset (ι → ℕ)) (N : ℕ) :
    ∑ i ∈ range N, ∑ t ∈ range q, ∑ j ∈ S, W (Y / 2 ^ i) (q.gcd t) j ≤
      (q : ℝ) * K (Fintype.card ι) * (N + Real.log q) := by
  have hq' : 0 < q := by omega
  have hB := FrobeniusMovingSupport.K_nonneg (Fintype.card ι)
  have hG := FrobeniusGcdMoment.K_nonneg (Fintype.card ι - 1)
  have hH := (FrobeniusGcdLog.K_pos (Fintype.card ι - 1 + 2)).le
  have hs := separate hB hG
    (fun t (_ : t ∈ range q) =>
      FrobeniusMovingSupport.total hn hY (Nat.gcd_pos_of_pos_left t hq') S N)
    (FrobeniusGcdMoment.sum_le (Fintype.card ι - 1) hq')
    (FrobeniusGcdLog.bound (Fintype.card ι - 1 + 2) hq)
  exact hs.trans (combine (by positivity) (mul_nonneg (mul_nonneg hB hG) hH) hq)

end GrossCrossings.Directional.FrobeniusAverageMoment
