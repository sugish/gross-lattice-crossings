import GrossCrossings.Directional.SharpWindowRows
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integer partner counts with the exact endpoint convention

The sums run over all integers. Compact support makes every term
outside a finite interval vanish, including for negative n.
-/

namespace GrossCrossings.Directional.SharpWindow

open Set
noncomputable section

variable {R X δ : ℝ} {D : ℕ}

def sample (c δ : ℝ) (E : ℕ) (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  if n.natAbs.Coprime E then f ((c-n)/δ) else 0

theorem finite_support (c : ℝ) (hδ : 0 < δ) (E : ℕ)
    {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ I : Finset ℤ, ∀ n ∉ I, sample c δ E f n = 0 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨Finset.Icc ⌈c-r*δ⌉ ⌊c+r*δ⌋, ?_⟩
  intro n hn
  unfold sample
  split
  · by_contra h
    have hx := hr (subset_tsupport f (Function.mem_support.mpr h))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le,
      le_div_iff₀ hδ, div_le_iff₀ hδ] at hx
    apply hn
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  rfl

theorem sample_mono (c : ℝ) (hδ : 0 < δ) (E : ℕ)
    {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfg : f ≤ g) :
    (∑' n : ℤ, sample c δ E f n) ≤ ∑' n : ℤ, sample c δ E g n := by
  obtain ⟨_, hi⟩ := finite_support c hδ E hf
  obtain ⟨_, hj⟩ := finite_support c hδ E hg
  apply Summable.tsum_le_tsum _ (summable_of_ne_finset_zero hi) (summable_of_ne_finset_zero hj)
  intro n
  unfold sample
  split
  · exact hfg _
  exact le_rfl

/-- All partners for this target determinant, with no choice of a lift. -/
def partners (D E : ℕ) (j : ℤ) (X a b : ℝ) : Set ℤ :=
  {n | n.natAbs.Coprime E ∧ a*X < (E:ℝ)*j-D*n ∧ (E:ℝ)*j-D*n ≤ b*X}

theorem sample_cut (hR : 0 < R) (hX : 0 < X) (hD : 0 < D)
    (E : ℕ) (j n : ℤ) (a b : ℝ) :
    sample ((E:ℝ)*j/D) (X/R^2) E (cut a b (R^2/D)) n =
      (partners D E j X a b).indicator 1 n := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hq : 0 < R^2/D := by positivity
  have hx : ((E:ℝ)*j/D-n)/(X/R^2) = ((E:ℝ)*j-D*n)/X * (R^2/D) := by
    field_simp
  have he : ((E:ℝ)*j/D-n)/(X/R^2) ∈ Ioc (a*(R^2/D)) (b*(R^2/D)) ↔
      a*X < (E:ℝ)*j-D*n ∧ (E:ℝ)*j-D*n ≤ b*X := by
    rw [hx, mem_Ioc, mul_lt_mul_iff_of_pos_right hq, mul_le_mul_iff_of_pos_right hq,
      lt_div_iff₀ hX, div_le_iff₀ hX]
  by_cases hn : n.natAbs.Coprime E
  · rw [sample, if_pos hn, cut]
    by_cases hx' : ((E:ℝ)*j/D-n)/(X/R^2) ∈ Ioc (a*(R^2/D)) (b*(R^2/D))
    · have hp : n ∈ partners D E j X a b := ⟨hn, he.mp hx'⟩
      rw [indicator_of_mem hx', indicator_of_mem hp]
      rfl
    have hp : n ∉ partners D E j X a b := fun h => hx' (he.mpr h.2)
    rw [indicator_of_notMem hx', indicator_of_notMem hp]
  have hp : n ∉ partners D E j X a b := fun h => hn h.1
  rw [sample, if_neg hn, indicator_of_notMem hp]

theorem count_partners (hR : 0 < R) (hX : 0 < X) (hD : 0 < D)
    (E : ℕ) (j : ℤ) (a b : ℝ) :
    (partners D E j X a b).Finite ∧
    (∑' n : ℤ, sample ((E:ℝ)*j/D) (X/R^2) E (cut a b (R^2/D)) n) =
      ((partners D E j X a b).ncard:ℝ) := by
  obtain ⟨I, hi⟩ := finite_support ((E:ℝ)*j/D) (show 0 < X/R^2 by positivity) E
    (Rows.compact_cut a b (R^2/D))
  have hfin : (partners D E j X a b).Finite := by
    apply I.finite_toSet.subset
    intro n hn
    by_contra hx
    have he := hi n hx
    rw [sample_cut hR hX hD, indicator_of_mem hn, Pi.one_apply] at he
    exact one_ne_zero he
  refine ⟨hfin, ?_⟩
  simp_rw [sample_cut hR hX hD]
  rw [tsum_eq_sum (s := hfin.toFinset) (by
    intro n hn
    exact indicator_of_notMem (fun h => hn (hfin.mem_toFinset.mpr h)) _)]
  rw [ncard_eq_toFinset_card _ hfin]
  calc
    _ = ∑ _n ∈ hfin.toFinset, (1:ℝ) := Finset.sum_congr rfl fun _ hn =>
      indicator_of_mem (hfin.mem_toFinset.mp hn) _
    _ = _ := by simp

end
end GrossCrossings.Directional.SharpWindow
