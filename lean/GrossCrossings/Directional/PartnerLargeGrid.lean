import GrossCrossings.Directional.PartnerLargeGap
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mean of one periodized partner test on a finite grid

For a single partner denominator E and divisor b in §3, (5) of
`short-partners-v21.md`, the width in the integer gap variable
is B D δ. The resulting grid mean is at most M B δ / b.
No differentiability of the test is needed.
-/

namespace GrossCrossings.Directional.PartnerLargeGrid

open Finset PartnerLargeGap

noncomputable section

variable {D E b : ℕ} [NeZero D] {δ M B : ℝ} {ψ : ℝ → ℝ}

/-- Argument of a periodized test at the grid point j / D. -/
def arg (E b : ℕ) (δ : ℝ) (j : ZMod D) (n : ℤ) : ℝ :=
  ((E : ℝ) / b * ((j.val : ℝ) / D) - n) / (δ / b)

/-- All possible nonzero terms belong to one finite interval,
independent of j. This also treats negative n. -/
theorem mem_interval (hδ : 0 < δ) (hb : 0 < b)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B)
    (j : ZMod D) (n : ℤ) (hn : ψ (arg E b δ j n) ≠ 0) :
    n ∈ Icc ⌊-(B * (δ / b))⌋ ⌊(E : ℝ) / b⌋ := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  have hpos : 0 < δ / (b : ℝ) := by positivity
  obtain ⟨hp,hq⟩ := hs _ hn
  unfold arg at hp hq
  have ht := (div_le_iff₀ hpos).mp hq
  have hu := (div_pos_iff_of_pos_right hpos).mp hp
  have h0 : 0 ≤ (E : ℝ) / b * ((j.val : ℝ) / D) := by positivity
  have h1 : (j.val : ℝ) / D ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (D : ℝ)), one_mul]
    exact_mod_cast j.val_lt.le
  have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ (E : ℝ) / b) h1
  rw [mem_Icc, Int.le_floor]
  have hf := Int.floor_le (-(B * (δ / b)))
  exact ⟨by exact_mod_cast (show (⌊-(B * (δ / b))⌋ : ℝ) ≤ (n : ℝ) by linarith),
    by linarith⟩

/-- An explicit finite sum, without a convergence assumption. -/
theorem period_eq_sum (hδ : 0 < δ) (hb : 0 < b)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (j : ZMod D) :
    (∑' n : ℤ, ψ (arg E b δ j n)) =
      ∑ n ∈ Icc ⌊-(B * (δ / b))⌋ ⌊(E : ℝ) / b⌋, ψ (arg E b δ j n) := by
  apply tsum_eq_sum
  intro n hn
  exact not_ne_iff.mp (fun h => hn (mem_interval hδ hb hs j n h))

/-- The second coordinate in the gap count is the multiple b n. -/
def liftPair (b : ℕ) (w : ZMod D × ℤ) : ℕ × ℤ := (w.1.val, (b : ℤ) * w.2)

theorem liftPair_injective (hb : 0 < b) : Function.Injective (liftPair (D := D) b) := by
  intro w v he
  exact Prod.ext (ZMod.val_injective _ (congrArg Prod.fst he))
    (mul_left_cancel₀ (show (b : ℤ) ≠ 0 by omega) (congrArg Prod.snd he))

theorem gap_eq (hδ : 0 < δ) (hb : 0 < b) (w : ZMod D × ℤ) :
    (gap D E (liftPair b w) : ℝ) = arg E b δ w.1 w.2 * (D * δ) := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  simp only [gap, liftPair, arg]
  push_cast
  field_simp

/-- The finite support bound holds on every finite subset of the grid. -/
theorem card_support (hδ : 0 < δ) (hB : 0 ≤ B)
    (hDE : D.Coprime E) (hb : 0 < b) (hbE : b ∣ E)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B)
    (S : Finset (ZMod D × ℤ)) (hS : ∀ w ∈ S, ψ (arg E b δ w.1 w.2) ≠ 0) :
    (S.card : ℝ) ≤ B * (D * δ) / b := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [← card_image_of_injOn (liftPair_injective (D := D) hb).injOn]
  refine card_le_div _ (by positivity) hD hDE hb hbE ?_
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  obtain ⟨h₀,h₁⟩ := hs _ (hS w hw)
  refine ⟨w.1.val_lt, dvd_mul_right _ _, ?_, ?_⟩
  · have ht : (0 : ℝ) < gap D E (liftPair b w) := by
      rw [gap_eq hδ hb]
      exact mul_pos h₀ (by positivity)
    exact_mod_cast ht
  · rw [gap_eq hδ hb]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- Pointwise upper bounds on the test suffice for the grid sum. -/
theorem grid_sum_le (hδ : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hDE : D.Coprime E) (hb : 0 < b) (hbE : b ∣ E)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M) :
    (∑ j : ZMod D, ∑' n : ℤ,
       ψ (((E : ℝ) / b * ((j.val : ℝ) / D) - n) / (δ / b))) ≤
      M * B * D * δ / b := by
  classical
  let T : Finset (ZMod D × ℤ) := univ ×ˢ Icc ⌊-(B * (δ / b))⌋ ⌊(E : ℝ) / b⌋
  let F (w : ZMod D × ℤ) := ψ (arg E b δ w.1 w.2)
  let S := T.filter (fun w => F w ≠ 0)
  have hcard := card_support hδ hB hDE hb hbE hs S (fun w hw => (mem_filter.mp hw).2)
  calc
    _ = ∑ w ∈ T, F w := by
      rw [show T = _ from rfl, sum_product]
      exact sum_congr rfl (fun j _ => period_eq_sum hδ hb hs j)
    _ = ∑ w ∈ S, F w := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro w hw hn
      exact not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hw,h⟩))
    _ ≤ ∑ _w ∈ S, M := sum_le_sum (fun w _ => hm _)
    _ = (S.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ B * (D * δ) / b * M := mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by ring

/-- The normalized mean has no remaining factor D. -/
theorem grid_mean_le (hδ : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hDE : D.Coprime E) (hb : 0 < b) (hbE : b ∣ E)
    (hs : ∀ x, ψ x ≠ 0 → 0 < x ∧ x ≤ B) (hm : ∀ x, ψ x ≤ M) :
    (∑ j : ZMod D, ∑' n : ℤ,
       ψ (((E : ℝ) / b * ((j.val : ℝ) / D) - n) / (δ / b))) / D ≤
      M * B * δ / b := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [div_le_iff₀ (by positivity : 0 < (D : ℝ))]
  exact (grid_sum_le hδ hB hM hDE hb hbE hs hm).trans_eq (by ring)

end
end GrossCrossings.Directional.PartnerLargeGrid
