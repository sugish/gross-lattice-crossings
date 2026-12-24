import GrossCrossings.Directional.WindowMarks

/-!
# Coefficients at a displaced transition

The nonempty patterns contributing to the statistic have at least
k failures. The finite relative error is then bounded by 2^(-k).
The geometric sparsity input and the asymptotic probability of the
short-plane event are supplied by the application.
-/

namespace GrossCrossings.Directional.WindowCoefficient

noncomputable section

open Finset Filter Topology Real WindowMarks ThreeSelectedLimit

/-- A sparse score sees an exponentially small relative perturbation
away from the exceptional pattern. All denominators may be put in f. -/
theorem sparse_shift {w : ℕ → ℝ} (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i)
    (d k : ℕ) (U : Finset ℕ) (f : Finset ℕ → ℝ) (hf : ∀ S, 0 ≤ f S)
    (hsparse : ∀ S ∈ U.powerset, S.Nonempty → f S ≠ 0 → k ≤ S.card) :
    |(∑ S ∈ U.powerset, weight w d S * f S) -
      (∑ S ∈ U.powerset, base w S * f S) -
      ((d+1).factorial : ℝ) * f ∅| ≤
      (∑ S ∈ U.powerset, base w S * f S) / (2:ℝ)^k := by
  have he : ((d+1).factorial : ℝ) * f ∅ =
      ∑ S ∈ U.powerset, if S = ∅ then ((d+1).factorial : ℝ) * f ∅ else 0 := by
    simp
  rw [he, ← sum_sub_distrib, ← sum_sub_distrib, Finset.sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [if_pos rfl, boost, base, prod_empty]
    rw [show (1 + ((d+1).factorial : ℝ)) * f ∅ - 1 * f ∅ -
      ((d+1).factorial : ℝ) * f ∅ = 0 by ring, abs_zero]
    exact div_nonneg (mul_nonneg zero_le_one (hf ∅)) (by positivity)
  rw [if_neg hs.ne_empty, sub_zero, ← sub_mul, abs_mul, abs_of_nonneg (hf S)]
  by_cases hz : f S = 0
  · simp [hz]
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hsparse S hS hs hz)
  have he' := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (relative_bound hw d hs)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he' (hf S)]

variable {ι : Type*} {l : Filter ι} {m F H A P X : ι → ℝ} {k h : ι → ℕ}
    {c g α : ℝ}

/-- After integration the residual term has coefficient tending to one. -/
theorem residual (hH : ∀ᶠ i in l, 0 < H i) (hk : Tendsto k l atTop)
    (hres : ∀ᶠ i in l, |F i - H i - P i * A i| ≤ H i / (2:ℝ)^k i) :
    Tendsto (fun i => (F i - P i * A i) / H i) l (𝓝 1) := by
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hk
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop he) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hH, hres] with i hp hi
  change ‖(F i - P i * A i) / H i - 1‖ ≤ 1 / (2:ℝ) ^ k i
  rw [Real.norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp,
    sub_right_comm, div_le_div_iff₀ hp (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hi
  simpa using hi

/-- The relative estimate works even if the two terms exchange dominance. -/
theorem relative_pair (hX : ∀ᶠ i in l, 0 < X i) (hA : ∀ᶠ i in l, 0 < A i)
    (hc : 0 < c) (hp : Tendsto P l (𝓝 c))
    (hr : Tendsto (fun i => (F i - P i * A i) / X i) l (𝓝 1)) :
    Tendsto (fun i => F i / (X i + c * A i)) l (𝓝 1) := by
  have he := ((hr.sub_const 1).abs).add (((hp.sub_const c).abs).div_const c)
  simp only [sub_self, abs_zero, zero_div, add_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hX, hA] with i xi ai
  have hd := add_pos xi (mul_pos hc ai)
  rw [Real.norm_eq_abs, div_sub_one hd.ne', abs_div, abs_of_pos hd, div_sub_one xi.ne',
    abs_div, abs_of_pos xi]
  calc
    _ = |(F i - P i * A i - X i) + (P i - c) * A i| / (X i + c * A i) := by
      congr 2
      ring
    _ ≤ (|F i - P i * A i - X i| + |(P i - c) * A i|) / (X i + c * A i) :=
      div_le_div_of_nonneg_right (abs_add_le _ _) hd.le
    _ ≤ _ := by
      rw [add_div, abs_mul, abs_of_pos ai]
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _) xi (le_add_of_nonneg_right (mul_pos hc ai).le)
      · rw [div_le_div_iff₀ hd hc]
        nlinarith only [mul_nonneg (abs_nonneg (P i - c)) xi.le]

/-- With positive displacement, (3) gives both the two-term equivalent
at the shifted critical point and the amplified coefficient above it. -/
theorem coefficient {S : ι → ℝ} (hm : Tendsto m l atTop)
    (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto (fun i => (h i : ℝ) / m i) l (𝓝 0))
    (ha : Tendsto (fun i => (h i : ℝ) * log (h i) / m i) l (𝓝 α))
    (hα : 0 < α) (hc : 0 < c) (hp : Tendsto P l (𝓝 c))
    (hH : ∀ᶠ i in l, 0 < H i) (hS : ∀ᶠ i in l, 0 < S i)
    (hX : ∀ᶠ i in l, 0 < X i)
    (href : Tendsto (fun i => log (H i) / m i) l (𝓝 (max 0 g)))
    (hplane : Tendsto (fun i => log (S i) / m i) l (𝓝 g))
    (hord : g < 0 → Tendsto (fun i => H i / X i) l (𝓝 1))
    (hk : Tendsto k l atTop)
    (hres : ∀ᶠ i in l, |F i - H i - P i * ((h i).factorial * S i)| ≤
      H i / (2:ℝ)^k i) :
    let B := fun i => ((h i).factorial : ℝ) * S i
    Tendsto (fun i => F i / (H i + c * B i)) l (𝓝 1) ∧
    (g + α ≤ 0 → Tendsto (fun i => F i / (X i + c * B i)) l (𝓝 1)) ∧
    (0 < g + α → Tendsto (fun i => F i / B i) l (𝓝 c)) := by
  intro B
  have hf (i : ι) : (0:ℝ) < (h i).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb : ∀ᶠ i in l, 0 < B i := hS.mono fun i hi => mul_pos (hf i) hi
  have hr := residual (P := P) (A := B) (F := F) hH hk hres
  have he := relative_pair hH hb hc hp hr
  refine ⟨he, ?_, ?_⟩
  · intro hg
    apply relative_pair hX hb hc hp
    have ht := hr.mul (hord (by linarith))
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hH, hX] with i hi xi
    field_simp
  · intro hg
    have hbl : Tendsto (fun i => log (B i) / m i) l (𝓝 (g + α)) := by
      refine (hplane.add (factorial_rate hm hh hs ha)).congr' ?_
      filter_upwards [hS] with i hi
      rw [show B i = ((h i).factorial : ℝ) * S i from rfl,
        log_mul (hf i).ne' hi.ne', add_div, add_comm]
    have hratio := ratio_zero hm hH hb href hbl (max_lt hg (lt_add_of_pos_right g hα))
    have ht := he.mul (hratio.add_const c)
    rw [zero_add, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hH, hb] with i hi bi
    have hd := add_pos hi (mul_pos hc bi)
    field_simp

end

end GrossCrossings.Directional.WindowCoefficient
