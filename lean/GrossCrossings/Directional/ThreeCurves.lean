import GrossCrossings.Directional.ThreeMaximal
import GrossCrossings.Directional.ThreeJump

/-!
# Maximal inequality for a signed sum of monotone curves

Condition on the common threshold in the single-jump representation.
The active indices form a nested family. The signed maximal inequality
bounds each term with the same endpoint energy, preserving the factor four.
-/

namespace GrossCrossings.Directional.ThreeCurves

noncomputable section

open scoped Classical
open ThreeMaximal

variable {ι α : Type*} [Fintype ι]

/-- Maximum absolute value at the observation times, or zero if there are none. -/
def maxAbs (T : Finset α) (g : α → ℝ) : ℝ :=
  if ht : T.Nonempty then T.sup' ht (fun t => |g t|) else 0

theorem maxAbs_nonneg (T : Finset α) (g : α → ℝ) : 0 ≤ maxAbs T g := by
  unfold maxAbs
  split
  next ht =>
    obtain ⟨t, ht⟩ := ht
    exact (abs_nonneg _).trans (Finset.le_sup' (fun t => |g t|) ht)
  · exact le_rfl

theorem maxAbs_le_iff {T : Finset α} {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxAbs T g ≤ c ↔ ∀ t ∈ T, |g t| ≤ c := by
  constructor
  · intro h t ht
    rw [maxAbs, dif_pos (show T.Nonempty from ⟨t, ht⟩)] at h
    exact (Finset.le_sup' (fun t => |g t|) ht).trans h
  · intro h
    unfold maxAbs
    split
    · exact Finset.sup'_le _ _ h
    · exact hc

section Finite

variable [Fintype α] [Nonempty α] [LinearOrder α]

/-- Each fixed threshold gives a monotone family of active indices.
A zero endpoint is harmless, including at threshold zero. -/
theorem jump_sum (f : ι → α → ℝ) (j : α) (w : ι → ℝ)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t) (u : ℝ) :
    (∑ σ : ι → Bool, ThreeJump.peak (fun t =>
      ∑ i, term w σ i * ThreeJump.jump f j u i t)) ≤
      4 * (Fintype.card (ι → Bool) * ∑ i, w i ^ 2 * f i j ^ 2) := by
  let P := fun (t : α) (i : ι) => u ≤ f i t / f i j
  let v := fun i => w i * f i j
  have hP : ∀ s t, s ≤ t → ∀ i, P s i → P t i :=
    fun _ _ h i hi => hi.trans (div_le_div_of_nonneg_right (hm i h) (hn i j))
  have hv : ∑ i, v i ^ 2 = ∑ i, w i ^ 2 * f i j ^ 2 := by simp [v, mul_pow]
  rw [← hv]
  refine le_trans ?_ (doob_sum Finset.univ P hP v)
  refine Finset.sum_le_sum fun σ _ => ?_
  apply Finset.sup'_le
  intro t ht
  have he : (∑ i, term w σ i * ThreeJump.jump f j u i t) = kept (P t) v σ := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u ≤ f i t / f i j <;>
      cases hs : σ i <;> simp [P, v, term, ThreeJump.jump, hi, hs]
  change (∑ i, term w σ i * ThreeJump.jump f j u i t) ^ 2 ≤ _
  rw [he, ← sq_abs (kept (P t) v σ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_running ht P v σ) _

/-- Summing over the signs and the common threshold in either order
gives a bound which depends only on the endpoint values. -/
theorem peak_sum (f : ι → α → ℝ) (j : α) (w : ι → ℝ)
    (hj : ∀ t, t ≤ j) (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t) :
    (∑ σ : ι → Bool, ThreeJump.peak (fun t => ∑ i, term w σ i * f i t)) ≤
      4 * (Fintype.card (ι → Bool) * ∑ i, w i ^ 2 * f i j ^ 2) := by
  obtain ⟨a, ha, ha1, _, hmax⟩ := ThreeJump.maximal f j hj hm hn
  let C := 4 * ((Fintype.card (ι → Bool) : ℝ) * ∑ i, w i ^ 2 * f i j ^ 2)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hmax (term w σ))).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u ∈ ThreeJump.levels f j, a u * C := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (jump_sum f j w hm hn u) (ha u hu)
    _ = _ := by rw [← Finset.sum_mul, ha1, one_mul]

end Finite

variable [LinearOrder α]

/-- Signed maximal inequality on arbitrary finite observation sets. The
endpoint need not be observed. The weights may be real and the curves
only need to be nonnegative and nondecreasing. -/
theorem signed_maximal (T : Finset α) (j : α) (w : ι → ℝ) (f : ι → α → ℝ)
    (hj : ∀ t ∈ T, t ≤ j) (hf : ∀ i, Monotone (f i)) (h0 : ∀ i t, 0 ≤ f i t) :
    (∑ σ : ι → Bool, maxAbs T (fun t => ∑ i, (if σ i then w i else -w i) * f i t) ^ 2) /
      Fintype.card (ι → Bool) ≤ 4 * ∑ i, w i ^ 2 * f i j ^ 2 := by
  let S := insert j T
  let z : ↥S := ⟨j, Finset.mem_insert_self ..⟩
  let : Nonempty ↥S := ⟨z⟩
  let F := fun i (t : ↥S) => f i t.val
  have hz : ∀ t : ↥S, t ≤ z := by
    rintro ⟨t, ht⟩
    change t ≤ j
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact le_rfl
    · exact hj t ht
  have hF : ∀ i, Monotone (F i) := fun i _ _ h => hf i h
  have hpos : 0 < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hpos).mpr
  rw [mul_assoc, mul_comm (∑ i, w i ^ 2 * f i j ^ 2)]
  refine le_trans ?_ (peak_sum F z w hz hF (fun i t => h0 i t.val))
  refine Finset.sum_le_sum fun σ _ => ?_
  let g := fun t => ∑ i, term w σ i * f i t
  change maxAbs T g ^ 2 ≤ ThreeJump.peak (fun t : ↥S => g t.val)
  by_cases ht : T.Nonempty
  · obtain ⟨t, hmem, he⟩ := Finset.exists_mem_eq_sup' ht (fun t => |g t|)
    rw [maxAbs, dif_pos ht, he, sq_abs]
    exact Finset.le_sup' (fun t : ↥S => g t.val ^ 2)
      (Finset.mem_univ (⟨t, Finset.mem_insert_of_mem hmem⟩ : ↥S))
  · rw [maxAbs, dif_neg ht, zero_pow (by norm_num : 2 ≠ 0)]
    exact (sq_nonneg _).trans
      (Finset.le_sup' (fun t : ↥S => g t.val ^ 2) (Finset.mem_univ z))

end

end GrossCrossings.Directional.ThreeCurves
