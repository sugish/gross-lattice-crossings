import GrossCrossings.Directional.FrobeniusUnion
import GrossCrossings.Directional.FrobeniusSupport
import GrossCrossings.Directional.FrobeniusAverage
import GrossCrossings.Directional.FrobeniusNormalize

/-!
# Sharp order of the weak Frobenius tail at a given modulus

The constants in the two directions depend only on the dimension.
No primality hypothesis is imposed on the fixed largest coordinate.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusComparison

open FrobeniusWitness FrobeniusDyadic FrobeniusBudget FrobeniusSupport
  FrobeniusBoxSum FrobeniusTailLower

variable {ι : Type*} [Fintype ι] {q : ℕ} {R Y : ℝ}

noncomputable def boxFactor (n : ℕ) : ℝ :=
  10 ^ n * (2 * (2 * n : ℝ) ^ n +
    ((2 * n : ℝ) ^ n + FrobeniusGrouped.C n * (1 + 2 * (n : ℝ)) ^ (n - 2)))

noncomputable def upperFactor (n : ℕ) : ℝ :=
  4 * (2 * c n) ^ n * boxFactor n

theorem boxFactor_pos (n : ℕ) (hn : 0 < n) : 0 < boxFactor n := by
  have := FrobeniusGrouped.C_nonneg n
  unfold boxFactor
  positivity

theorem upperFactor_pos (n : ℕ) (hn : 0 < n) : 0 < upperFactor n := by
  have := boxFactor_pos n hn
  have := c_pos hn
  unfold upperFactor
  positivity

private theorem finish (n : ℕ) (Q Y G D E : ℝ)
    (hq : 0 ≤ Q) (hy : 0 < Y) (hg : 0 ≤ G)
    (hD : D ≤ (2 * (n : ℝ)) ^ n)
    (hE : E ≤ Q * ((2 * (n : ℝ))^n + FrobeniusGrouped.C n *
        (1 + 2 * (n : ℝ)) ^ (n - 2)) * (1 + G)) :
    2 * 10^n * Y^n * Q * D + 10^n * Y^n * E ≤
      Y^n * Q * (boxFactor n * (1 + G)) := by
  have ha := pow_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)) n
  have hb : (2 * (n : ℝ))^n ≤ (2 * (n : ℝ))^n * (1 + G) :=
    le_mul_of_one_le_right ha (by linarith)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hD.trans hb) (by positivity :
    0 ≤ 2 * 10^n * Y^n * Q)) (mul_le_mul_of_nonneg_left hE (by positivity :
    0 ≤ 10^n * Y^n))).trans_eq ?_
  unfold boxFactor
  ring

theorem count (hn : 2 ≤ Fintype.card ι) (hq : 1 < q)
    (hR : 0 < R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι) :
    ((tail ι q R).card : ℝ) ≤ Y^Fintype.card ι * q *
      (boxFactor (Fintype.card ι) * (1 + gcdWeak (Fintype.card ι - 2) q)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hq₀ : 0 < q := by omega
  let S := levels ι q
  have hm := FrobeniusAverage.sum_le hn hy hq₀
    (by positivity : 0 ≤ (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι)
    (FrobeniusGrouped.C_nonneg (Fintype.card ι))
    (fun t => ∑ j ∈ S, W Y (q.gcd t) j)
    (fun t _ => FrobeniusSupport.sum_le hn hy (Nat.gcd_pos_of_pos_left t hq₀) S)
  have hp := card_partition hq₀ (tail ι q R) (fun _ ha => (mem_tail.mp ha).1.1)
  rw [hp, Nat.cast_sum]
  refine (sum_le_sum (s := S) (fun j _ => FrobeniusUnion.box_le hn hq hR hy hY j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := S) (t := range q)]
  simp_rw [← mul_sum]
  exact finish _ _ _ _ _ _ (by positivity) hy (gcdWeak_nonneg _ hq₀) (bound S) hm

theorem upper (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) :
    C ι q ≤ upperFactor (Fintype.card ι) * (1 + gcdWeak (Fintype.card ι - 2) q) := by
  have hg := gcdWeak_nonneg (Fintype.card ι - 2) (show 0 < q by omega)
  have hb := boxFactor_pos (Fintype.card ι) (by omega)
  unfold upperFactor
  rw [mul_assoc]
  exact FrobeniusNormalize.upper hn hq (by positivity) (fun _ _ => count hn hq)

/-- Both comparisons use the very same supremum over all positive real
thresholds and the probability on ordered primitive samples. -/
theorem fixed_modulus {n : ℕ} (hn : 2 ≤ n) (hq : 1 < q) :
    1 + gcdWeak (n - 2) q ≤ lowerFactor (n - 2) * C (Fin n) q ∧
    C (Fin n) q ≤ upperFactor n * (1 + gcdWeak (n - 2) q) := by
  refine ⟨lower_fin hn (by omega), ?_⟩
  simpa only [Fintype.card_fin] using upper (ι := Fin n) (by rwa [Fintype.card_fin]) hq

end GrossCrossings.Directional.FrobeniusComparison
