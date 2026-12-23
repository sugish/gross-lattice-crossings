import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite single-jump randomization

One threshold shared by all curves suffices for Jensen's inequality.
Its law is supported on the finitely many normalized heights and 1.
This handles arbitrary real heights, including zero endpoints. The
weights are independent of the coefficients of the signed sum.
-/

namespace GrossCrossings.Directional.ThreeJump

open Finset

noncomputable section

/-- On a finite set of nonnegative levels one can match every cumulative
weight exactly by assigning the successive gaps. -/
theorem cumulative (s : Finset ℝ) (hn : ∀ x ∈ s, 0 ≤ x) :
    ∃ w : ℝ → ℝ, (∀ u ∈ s, 0 ≤ w u) ∧
      ∀ x ∈ s, (∑ u ∈ s, if u ≤ x then w u else 0) = x := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha ih =>
    have ha0 := hn a (mem_insert_self ..)
    have has : a ∉ s := fun h => (ha a h).false
    obtain ⟨w,hw,hc⟩ := ih fun x hx => hn x (mem_insert_of_mem hx)
    have total : (∑ u ∈ s, w u) ≤ a := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using ha0
      have hm := s.max'_mem hs
      calc
        _ = ∑ u ∈ s, if u ≤ s.max' hs then w u else 0 := by
          exact sum_congr rfl fun u hu => (if_pos (s.le_max' u hu)).symm
        _ = _ := hc _ hm
        _ ≤ _ := (ha _ hm).le
    let W := fun u => if u = a then a - ∑ v ∈ s, w v else w u
    have hW (u : ℝ) (hu : u ∈ s) : W u = w u := if_neg (ha u hu).ne
    refine ⟨W, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simpa [W] using sub_nonneg.mpr total
      · rw [hW _ hu]
        exact hw _ hu
    intro x hx
    rw [sum_insert has]
    rcases mem_insert.mp hx with rfl | hx
    · have he : (∑ u ∈ s, if u ≤ x then W u else 0) = ∑ u ∈ s, w u := by
        exact sum_congr rfl fun u hu => (if_pos (ha u hu).le).trans (hW u hu)
      rw [he, if_pos le_rfl]
      simp [W]
    · rw [if_neg (ha x hx).not_ge, zero_add]
      refine Eq.trans ?_ (hc x hx)
      exact sum_congr rfl fun u hu => by rw [hW u hu]

variable {α τ : Type*} [Fintype α] [Fintype τ] [LinearOrder τ]

def levels (f : α → τ → ℝ) (j : τ) : Finset ℝ :=
  insert 1 (univ.image fun a : α × τ => f a.1 a.2 / f a.1 j)

def jump (f : α → τ → ℝ) (j : τ) (u : ℝ) (i : α) (t : τ) : ℝ :=
  if u ≤ f i t / f i j then f i j else 0

omit [Fintype α] [Fintype τ] in
theorem jump_mono (f : α → τ → ℝ) (j : τ) (u : ℝ) (i : α)
    (hm : Monotone (f i)) (hn : 0 ≤ f i j) : Monotone (jump f j u i) := by
  intro t t' h
  have hd := div_le_div_of_nonneg_right (hm h) hn
  unfold jump
  split
  · next hu => rw [if_pos (hu.trans hd)]
  · split <;> simp [hn]

theorem level_bounds (f : α → τ → ℝ) (j : τ) (hj : ∀ t, t ≤ j)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t)
    (u : ℝ) (hu : u ∈ levels f j) : 0 ≤ u ∧ u ≤ 1 := by
  rcases mem_insert.mp hu with rfl | hu
  · exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hu
  refine ⟨div_nonneg (hn i t) (hn i j), ?_⟩
  rcases (hn i j).eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_iff₀ hp).mpr (by simpa using hm i (hj t))

/-- At each supported threshold the curve turns on at one test time and
stays at its endpoint. A zero endpoint is allowed. -/
theorem single_jump (f : α → τ → ℝ) (j : τ) (hj : ∀ t, t ≤ j)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t)
    {u : ℝ} (hu : u ∈ levels f j) (i : α) :
    ∃ t₀ : τ, ∀ t, jump f j u i t = if t₀ ≤ t then f i j else 0 := by
  have hu1 := (level_bounds f j hj hm hn u hu).2
  by_cases hz : f i j = 0
  · exact ⟨j,fun t => by simp [jump,hz]⟩
  let s := univ.filter fun t => u ≤ f i t / f i j
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,by rwa [div_self hz]⟩⟩
  refine ⟨s.min' hs, ?_⟩
  intro t
  have he : u ≤ f i t / f i j ↔ s.min' hs ≤ t := by
    refine ⟨fun h => s.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩), ?_⟩
    intro h
    have hlo : u ≤ f i (s.min' hs) / f i j := (mem_filter.mp (s.min'_mem hs)).2
    exact hlo.trans (div_le_div_of_nonneg_right (hm i h) (hn i j))
  simp only [jump, he]

theorem exact_mean (f : α → τ → ℝ) (j : τ) (hj : ∀ t, t ≤ j)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t) :
    ∃ w : ℝ → ℝ, (∀ u ∈ levels f j, 0 ≤ w u) ∧
      (∑ u ∈ levels f j, w u) = 1 ∧
      ∀ i t, (∑ u ∈ levels f j, w u * jump f j u i t) = f i t := by
  have hh := level_bounds f j hj hm hn
  obtain ⟨w,hw,hc⟩ := cumulative (levels f j) fun u hu => (hh u hu).1
  refine ⟨w,hw,?_,?_⟩
  · exact (sum_congr rfl (fun u hu => (if_pos (hh u hu).2).symm)).trans
      (hc 1 (mem_insert_self ..))
  intro i t
  have hmem : f i t / f i j ∈ levels f j :=
    mem_insert_of_mem (mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩)
  calc
    _ = (∑ u ∈ levels f j, if u ≤ f i t / f i j then w u else 0) * f i j := by
      rw [sum_mul]
      exact sum_congr rfl fun u _ => by unfold jump; split <;> simp
    _ = _ := by
      rw [hc _ hmem]
      rcases (hn i j).eq_or_lt with hz | hp
      · have ht := le_antisymm ((hm i (hj t)).trans hz.ge) (hn i t)
        simp [ht]
      · exact div_mul_cancel₀ _ hp.ne'

theorem square_mean_le (s : Finset ℝ) (w g : ℝ → ℝ)
    (hw : ∀ u ∈ s, 0 ≤ w u) (h1 : (∑ u ∈ s, w u) = 1) :
    (∑ u ∈ s, w u * g u) ^ 2 ≤ ∑ u ∈ s, w u * (g u) ^ 2 := by
  let m := ∑ u ∈ s, w u * g u
  calc
    _ = 2*m*(∑ u ∈ s, w u * g u) - m^2*(∑ u ∈ s, w u) := by rw [h1]; unfold m; ring
    _ = ∑ u ∈ s, w u * (2*m*g u - m^2) := by
      rw [mul_sum s (fun u => w u * g u) (2*m), mul_sum s w (m^2), ← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by ring
    _ ≤ _ := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (g u - m)]) (hw u hu)

variable [Nonempty τ]

/-- Squared maximum of the absolute aggregate over the finite test times. -/
def peak (g : τ → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun t => (g t)^2

/-- Single-jump replacement bounds the squared maximum for every choice of
coefficients simultaneously, including all choices of signed weights. -/
theorem maximal (f : α → τ → ℝ) (j : τ) (hj : ∀ t, t ≤ j)
    (hm : ∀ i, Monotone (f i)) (hn : ∀ i t, 0 ≤ f i t) :
    ∃ w : ℝ → ℝ, (∀ u ∈ levels f j, 0 ≤ w u) ∧
      (∑ u ∈ levels f j, w u) = 1 ∧
      (∀ i t, (∑ u ∈ levels f j, w u * jump f j u i t) = f i t) ∧
      ∀ c : α → ℝ, peak (fun t => ∑ i, c i * f i t) ≤
        ∑ u ∈ levels f j, w u * peak (fun t => ∑ i, c i * jump f j u i t) := by
  obtain ⟨w,hw,h1,hf⟩ := exact_mean f j hj hm hn
  refine ⟨w,hw,h1,hf,?_⟩
  intro c
  apply Finset.sup'_le
  intro t _
  have he : (∑ i, c i * f i t) =
      ∑ u ∈ levels f j, w u * (∑ i, c i * jump f j u i t) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← hf i t, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  change (∑ i, c i * f i t) ^ 2 ≤ _
  rw [he]
  apply le_trans (square_mean_le _ w (fun u => ∑ i, c i * jump f j u i t) hw h1)
  apply sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (hw u hu)
  exact Finset.le_sup' (fun t => (∑ i, c i * jump f j u i t)^2) (mem_univ t)

end

end GrossCrossings.Directional.ThreeJump
