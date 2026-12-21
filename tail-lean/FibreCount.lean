import Mathlib

/-!
# Counting nonzero projected residues

The four integral coordinates record signed multiplicity sums at each
distinct ordinate. Coordinate 0 is the row carrying a nonzero main term.
The four-point fibre estimate is an explicit input. No independence or
simplicity assumption on zeros is used in the counting step.
-/

noncomputable section
namespace FibreCount
open Finset Filter
open scoped Classical

/-- Count the possible exceptions inside the componentwise box.
An exception has nonzero leading coordinate and zero residue. -/
theorem exceptions (s : Finset ℝ) (m : ℝ → Fin 4 → ℤ) (b : ℝ → ℂ) (M : ℕ)
    (hm : ∀ γ ∈ s, ∀ i, |m γ i| ≤ (M : ℤ))
    (hf : ∀ v : Fin 4 → ℤ, v 0 ≠ 0 →
      (s.filter (fun γ => m γ = v ∧ b γ = 0)).card ≤ 4) :
    (s.filter (fun γ => m γ 0 ≠ 0 ∧ b γ = 0)).card ≤ 4 * (2 * M + 1)^4 := by
  let e := s.filter (fun γ => m γ 0 ≠ 0 ∧ b γ = 0)
  let box := Fintype.piFinset (fun _ : Fin 4 => Icc (-(M : ℤ)) (M : ℤ))
  have hbox : box.card = (2 * M + 1)^4 := by
    unfold box
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have hsub : e.image m ⊆ box := by
    intro v hv
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_Icc.mpr (abs_le.mp (hm γ (mem_filter.mp hγ).1 i))
  have he : ∀ v ∈ e.image m, (e.filter (fun γ => m γ = v)).card ≤ 4 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply le_trans _ (hf (m x) (mem_filter.mp hx).2.1)
    apply card_le_card
    intro γ hγ
    obtain ⟨ha,hb⟩ := mem_filter.mp hγ
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, hb, (mem_filter.mp ha).2.2⟩
  calc
    e.card = ∑ v ∈ e.image m, (e.filter (fun γ => m γ = v)).card :=
      card_eq_sum_card_image m e
    _ ≤ ∑ _v ∈ e.image m, 4 := sum_le_sum he
    _ = 4 * (e.image m).card := by simp [mul_comm]
    _ ≤ 4 * (2 * M + 1)^4 := by rw [← hbox]; exact Nat.mul_le_mul_left _ (card_le_card hsub)

/-- Quantitative bound on a signed multiplicity sum, with all counts
taken on distinct ordinates. -/
theorem finite_bound (s : Finset ℝ) (m : ℝ → Fin 4 → ℤ) (b : ℝ → ℂ) (M : ℕ)
    (hm : ∀ γ ∈ s, ∀ i, |m γ i| ≤ (M : ℤ))
    (hf : ∀ v : Fin 4 → ℤ, v 0 ≠ 0 →
      (s.filter (fun γ => m γ = v ∧ b γ = 0)).card ≤ 4) :
    |∑ γ ∈ s, m γ 0| ≤
      (M : ℤ) * (4 * (2 * (M : ℤ) + 1)^4 + (s.filter (fun γ => b γ ≠ 0)).card) := by
  let u := s.filter (fun γ => m γ 0 ≠ 0)
  let e := s.filter (fun γ => m γ 0 ≠ 0 ∧ b γ = 0)
  let r := s.filter (fun γ => b γ ≠ 0)
  have hu : u ⊆ e ∪ r := by
    intro γ hγ
    obtain ⟨hγ',hn⟩ := mem_filter.mp hγ
    by_cases h : b γ = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hγ', hn, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hγ',h⟩)
  have hcard : u.card ≤ 4 * (2 * M + 1)^4 + r.card :=
    (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (exceptions s m b M hm hf) _))
  have hsum : ∑ γ ∈ u, m γ 0 = ∑ γ ∈ s, m γ 0 := by
    apply sum_subset (filter_subset _ _)
    intro γ hγ hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hγ,h⟩)
  rw [← hsum]
  calc
    _ ≤ ∑ γ ∈ u, |m γ 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ u, (M : ℤ) := sum_le_sum fun γ hγ => hm γ (mem_filter.mp hγ).1 0
    _ = (M : ℤ) * u.card := by simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
      exact_mod_cast hcard

theorem exists_nonzero (s : Finset ℝ) (m : ℝ → Fin 4 → ℤ) (b : ℝ → ℂ) (M : ℕ)
    (hm : ∀ γ ∈ s, ∀ i, |m γ i| ≤ (M : ℤ))
    (hf : ∀ v : Fin 4 → ℤ, v 0 ≠ 0 →
      (s.filter (fun γ => m γ = v ∧ b γ = 0)).card ≤ 4)
    (hs : (M : ℤ) * (4 * (2 * (M : ℤ) + 1)^4) < |∑ γ ∈ s, m γ 0|) :
    ∃ γ ∈ s, b γ ≠ 0 := by
  by_contra! h
  have hz : s.filter (fun γ => b γ ≠ 0) = ∅ := by
    ext γ
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun hγ => hγ.2 (h γ hγ.1)
  have H := finite_bound s m b M hm hf
  rw [hz, card_empty, Nat.cast_zero, add_zero] at H
  exact hs.not_ge H


/-- The full cost of all possible exceptions is sublinear in the height.
This bound uses a floor, so no integer rounding error enters the estimate. -/
theorem exception_cost (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop,
      (⌊K * Real.log T⌋₊ : ℝ) * (4 * (2 * (⌊K * Real.log T⌋₊ : ℝ) + 1)^4) ≤ c * T / 2 := by
  let A := K * (4 * (2 * K + 1)^4)
  have hA : 0 < A := by unfold A; positivity
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound
    (show 0 < c / (2 * A) by positivity)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with T hs hL hT
  have hp : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hM := Nat.floor_le (show 0 ≤ K * Real.log T by positivity)
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hp 5), id_eq, abs_of_pos hT] at hs
  have hs' : A * Real.log T ^ 5 ≤ c * T / 2 := by
    calc
      _ ≤ A * (c / (2*A) * T) := mul_le_mul_of_nonneg_left hs hA.le
      _ = _ := by field_simp
  calc
    _ ≤ (K * Real.log T) * (4 * ((2*K+1) * Real.log T)^4) := by
      gcongr
      linarith
    _ = A * Real.log T ^ 5 := by unfold A; ring
    _ ≤ _ := hs'

/-- On any family of height windows, a linear signed main term and
logarithmically bounded multiplicities force a quantitative supply
of distinct ordinates with nonzero residue. -/
theorem eventually_many (s : ℝ → Finset ℝ) (m : ℝ → Fin 4 → ℤ) (b : ℝ → ℂ)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hm : ∀ᶠ T : ℝ in atTop, ∀ γ ∈ s T, ∀ i, |(m γ i : ℝ)| ≤ K * Real.log T)
    (hf : ∀ᶠ T : ℝ in atTop, ∀ v : Fin 4 → ℤ, v 0 ≠ 0 →
      ((s T).filter (fun γ => m γ = v ∧ b γ = 0)).card ≤ 4)
    (hs : ∀ᶠ T : ℝ in atTop, c * T ≤ |∑ γ ∈ s T, (m γ 0 : ℝ)|) :
    ∀ᶠ T : ℝ in atTop, c * T / (2 * K * Real.log T) ≤
      (((s T).filter (fun γ => b γ ≠ 0)).card : ℝ) := by
  filter_upwards [hm, hf, hs, exception_cost K c hK hc, eventually_gt_atTop (1:ℝ)]
    with T hmt hft hst he ht
  let M := ⌊K * Real.log T⌋₊
  let N := ((s T).filter (fun γ => b γ ≠ 0)).card
  have hp := Real.log_pos ht
  have hM : (M : ℝ) ≤ K * Real.log T := Nat.floor_le (by positivity)
  have hint : ∀ γ ∈ s T, ∀ i, |m γ i| ≤ (M : ℤ) := by
    intro γ hγ i
    rw [← Int.natCast_natAbs, Nat.cast_le]
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hmt γ hγ i
  have H : |∑ γ ∈ s T, (m γ 0 : ℝ)| ≤
      (M : ℝ) * (4 * (2 * (M : ℝ) + 1)^4 + (N : ℝ)) := by
    exact_mod_cast finite_bound (s T) m b M hint hft
  change (M : ℝ) * (4 * (2 * (M : ℝ) + 1)^4) ≤ c * T / 2 at he
  change c * T / (2 * K * Real.log T) ≤ (N : ℝ)
  apply (div_le_iff₀ (by positivity : 0 < 2 * K * Real.log T)).mpr
  have hMN := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) N)
  linarith only [hst, H, he, hMN]

end FibreCount
end

#print axioms FibreCount.exceptions
#print axioms FibreCount.finite_bound
#print axioms FibreCount.exists_nonzero
#print axioms FibreCount.exception_cost
#print axioms FibreCount.eventually_many
