import Height24
import ResidueCount
import Conductor24
import RvmSlope
import BinFromLocal

/-!
# From logarithmic-conductor bias to surviving ordinates
Each character is counted with analytic order on the same finite set of
ordinates. The only analytic bounds used here are Riemann--von Mangoldt
and a local count with multiplicities. They are discharged separately.
-/
noncomputable section
namespace ZeroCountBridge
open GrossTail24 Multiplicity24 Height24 Filter
open Classical

theorem sum_signed (T : ℝ) :
    (∑ t ∈ heights T, (m t 0 : ℝ)) =
      ∑ χ : Char24, Conductor24.weight χ * Count χ T := by
  simp only [m, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases he : χ (13 : ZMod 24) = 1 <;> simp [Multiplicity24.sign, row, Conductor24.weight, he]

theorem log_bound {C T t : ℝ} (hc : 0 ≤ C) (h : CoeffBin.orderBound heights C)
    (hT : 3 ≤ T) (ht : t ∈ heights T) (χ : Char24) :
    (multiplicity χ t : ℝ) ≤ 2*C*Real.log T := by
  obtain ⟨hl, hu⟩ := Height24.range ht
  have hp : 0 < T := by linarith
  have hz : 0 ≤ (⌊t⌋ : ℤ) := Int.floor_nonneg.mpr (by linarith)
  have hf : (2:ℝ) + |(⌊t⌋ : ℝ)| ≤ T^2 := by
    rw [abs_of_nonneg (show 0 ≤ (⌊t⌋ : ℝ) by exact_mod_cast hz)]
    nlinarith [Int.floor_le t]
  have hl' := Real.log_le_log (by positivity) hf
  rw [Real.log_pow] at hl'
  norm_num at hl'
  simp only [Multiplicity24.multiplicity, Int.cast_natCast]
  refine le_trans (Finset.single_le_sum
    (f := fun v => (analyticOrderNatAt (entireL χ) (point v) : ℝ))
    (fun v _ => by positivity) (show t ∈ (heights T).filter (fun x => ⌊x⌋ = ⌊t⌋) from
      Finset.mem_filter.mpr ⟨ht, rfl⟩)) ?_
  refine le_trans (h T hp.le ⌊t⌋ χ) ?_
  nlinarith [mul_le_mul_of_nonneg_left hl' hc]

theorem row_bound {C : ℝ} (hc : 0 ≤ C) (h : CoeffBin.orderBound heights C) :
    ∀ᶠ T : ℝ in atTop, ∀ t ∈ heights T, ∀ i, |(m t i : ℝ)| ≤
      (16*C+1)*Real.log T := by
  filter_upwards [eventually_ge_atTop (3:ℝ)] with T hT
  intro t ht i
  simp only [m, Int.cast_sum, Int.cast_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _χ : Char24, 2*C*Real.log T := by
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [abs_mul]
      have he : |(Multiplicity24.sign χ (row i) : ℝ)| = 1 := by
        unfold Multiplicity24.sign
        split <;> norm_num
      have hn : 0 ≤ (multiplicity χ t : ℝ) := by unfold Multiplicity24.multiplicity; positivity
      rw [he, one_mul, abs_of_nonneg hn]
      exact log_bound hc h hT ht χ
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Conductor24.card, nsmul_eq_mul]
      norm_num
      linarith [Real.log_nonneg (show 1 ≤ T by linarith)]

def surviving (T : ℝ) := (heights T).filter (fun t => ResidueCount.b t ≠ 0)

theorem survivors {C : ℝ} (hc : 0 ≤ C) (h : CoeffBin.orderBound heights C)
    (hR : ∀ χ : Char24, RvmSlope.DyadicCount χ.conductor (Count χ)) :
    ∃ k > (0:ℝ), ∀ᶠ T : ℝ in atTop, k*T / Real.log T ≤ ((surviving T).card : ℝ) := by
  obtain ⟨c, hpos, hs⟩ := RvmSlope.linear_of_rvm
    (q := fun χ : Char24 => χ.conductor) (count := Count) Conductor24.weight_sum
    Conductor24.logSum_neg (fun χ => Nat.pos_of_ne_zero χ.conductor_ne_zero) hR
  refine ⟨c / (2 * (16*C+1)), by positivity, ?_⟩
  have ha := ResidueCount.many heights (16*C+1) c (by positivity) hpos (row_bound hc h)
    (by simpa only [sum_signed] using hs)
  filter_upwards [ha] with T hT
  rw [div_mul_eq_mul_div, ← div_mul_eq_div_div]
  exact hT

theorem witness {k : ℝ} (hk : 0 < k)
    (hs : ∀ᶠ T : ℝ in atTop, k*T / Real.log T ≤ ((surviving T).card : ℝ)) :
    ∃ T > (0:ℝ), ∃ t ∈ heights T, ResidueCount.b t ≠ 0 := by
  obtain ⟨T,hT,hl⟩ := (hs.and (eventually_gt_atTop 1)).exists
  have hp : 0 < T := by linarith
  have hn : 0 < k*T / Real.log T := div_pos (mul_pos hk hp) (Real.log_pos hl)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (hn.trans_le hT))
  exact ⟨T,hp,t,Finset.mem_filter.mp ht⟩

end ZeroCountBridge
end

#print axioms ZeroCountBridge.survivors
#print axioms ZeroCountBridge.witness
