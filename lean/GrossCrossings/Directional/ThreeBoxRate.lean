import GrossCrossings.Directional.ThreeShrinking

/-!
# Uniform conditional box errors

This file normalizes the volume and mass inequalities in Theorem 4.3
of the minima paper. The box estimates are inputs, including the loss
of at most six copies of the lower error for the complement. The
denominator may tend to zero. No restriction on the masses of faces
or on the rate at which the boxes vary is needed here.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeBoxRate

open Filter GrossCrossings.Directional.ThreeShrinking
open scoped Topology

variable {N T m V ε : ℝ}

/-- Combine lower bounds on at most six disjoint boxes outside a target
box. Only the sum of their volumes and an upper bound on their total
mass are used. In particular equality for their total mass is unneeded. -/
theorem complement_bound {ι : Type*} {s : Finset ι} {P W : ι → ℝ}
    (hm : 0 < m) (he : 0 ≤ ε) (hcard : s.card ≤ 6)
    (hvol : ∑ i ∈ s, W i = 1 - V)
    (hl : ∀ i ∈ s, m * (W i - ε) ≤ P i)
    (hdisjoint : N + ∑ i ∈ s, P i ≤ T) :
    N ≤ T - m * (1 - V - 6 * ε) := by
  have hs := Finset.sum_le_sum hl
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hvol, Finset.sum_const,
    nsmul_eq_mul] at hs
  have hc : (s.card : ℝ) ≤ 6 := by exact_mod_cast hcard
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc he) hm.le
  linarith

theorem denominator (hm : 0 < m) (he : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hT : m * (1 - ε) ≤ T ∧ T ≤ m * (1 + ε)) :
    0 < T ∧ m ≤ 2 * T := by
  have h := mul_le_mul_of_nonneg_left he.2 hm.le
  constructor <;> linarith [hT.1]

theorem lower_bound (hm : 0 < m) (hV : 0 ≤ V ∧ V ≤ 1)
    (he : 0 ≤ ε ∧ ε ≤ 1 / 2) (hT : m * (1 - ε) ≤ T ∧ T ≤ m * (1 + ε))
    (hN : m * (V - ε) ≤ N) : V - 4 * ε ≤ N / T := by
  obtain ⟨hpos, hhalf⟩ := denominator hm he hT
  rw [le_div_iff₀ hpos]
  have hv := mul_le_mul_of_nonneg_right hT.2 hV.1
  have hv' := mul_le_mul_of_nonneg_left hV.2 (mul_nonneg hm.le he.1)
  linarith [mul_le_mul_of_nonneg_right hhalf he.1]

/-- This version does not assume that the numerator is the mass of
a subset of the conditioning event. -/
theorem box_rate_general (hm : 0 < m) (hV : 0 ≤ V ∧ V ≤ 1)
    (he : 0 ≤ ε ∧ ε ≤ 1 / 2) (hT : m * (1 - ε) ≤ T ∧ T ≤ m * (1 + ε))
    (hN : m * (V - ε) ≤ N ∧ N ≤ T - m * (1 - V - 6 * ε)) :
    |N / T - V| ≤ 14 * ε := by
  obtain ⟨hpos, hhalf⟩ := denominator hm he hT
  rw [abs_le]
  constructor
  · linarith [lower_bound hm hV he hT hN.1, he.1]
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have hv := mul_le_mul_of_nonneg_right hT.2 (sub_nonneg.mpr hV.2)
    linarith [hN.2, mul_le_mul_of_nonneg_right hhalf he.1,
      mul_nonneg (mul_nonneg hm.le he.1) hV.1]

/-- For an actual conditional probability, the elementary subset bound
improves the constant. The split avoids reversing an inequality when
the complement estimate is negative. -/
theorem box_rate (hm : 0 < m) (hV : 0 ≤ V ∧ V ≤ 1)
    (he : 0 ≤ ε ∧ ε ≤ 1 / 2) (hT : m * (1 - ε) ≤ T ∧ T ≤ m * (1 + ε))
    (hN : m * (V - ε) ≤ N ∧ N ≤ T - m * (1 - V - 6 * ε)) (hle : N ≤ T) :
    |N / T - V| ≤ 7 * ε := by
  have hpos := (denominator hm he hT).1
  rw [abs_le]
  constructor
  · linarith [lower_bound hm hV he hT hN.1, he.1]
  · rw [sub_le_iff_le_add]
    rcases le_total 1 (7 * ε + V) with h | h
    · exact (div_le_one hpos).mpr hle |>.trans h
    · rw [div_le_iff₀ hpos]
      have hv := mul_le_mul_of_nonneg_right hT.2 (sub_nonneg.mpr h)
      linarith [hN.2, mul_nonneg (mul_nonneg hm.le he.1) hV.1,
        mul_nonneg hm.le (sq_nonneg ε)]

/-- Data before normalization. Smallness of the common error is derived
eventually, so it is omitted from these hypotheses. -/
structure Bounds (N T m V ε : ℝ) : Prop where
  mass : 0 < m
  volume : 0 ≤ V ∧ V ≤ 1
  nonneg : 0 ≤ ε
  total : m * (1 - ε) ≤ T ∧ T ≤ m * (1 + ε)
  numerator : m * (V - ε) ≤ N ∧ N ≤ T - m * (1 - V - 6 * ε)
  subset : N ≤ T

theorem Bounds.rate_le (h : Bounds N T m V ε) (he : ε ≤ 1 / 2) :
    |N / T - V| ≤ 7 * ε :=
  box_rate h.mass h.volume ⟨h.nonneg, he⟩ h.total h.numerator h.subset

section Limits

variable {ι β : Type*} {l : Filter ι} {n t w v e : ι → ℝ}

theorem moving_box_tendsto (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, Bounds (n i) (t i) (w i) (v i) (e i)) :
    Tendsto (fun i => n i / t i - v i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hb, he.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    he.eventually_lt_const (show 0 < δ / 7 by positivity)] with i hi hs hsmall
  rw [Real.dist_eq, sub_zero]
  exact (hi.rate_le hs).trans_lt (by linarith)

variable {num : ι → β → ℝ} {vol : β → ℝ}

/-- A single eventual cutoff works for every box. The type of boxes
can also record the choice of included faces. -/
theorem uniform_box_rate (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ b, Bounds (num i b) (t i) (w i) (vol b) (e i)) :
    ∀ᶠ i in l, ∀ b, |num i b / t i - vol b| ≤ 7 * e i := by
  filter_upwards [hb, he.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with i hi hs
  exact fun b => (hi b).rate_le hs

theorem uniform_box_tendsto (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ b, Bounds (num i b) (t i) (w i) (vol b) (e i)) :
    TendstoUniformly (fun i b => num i b / t i) vol l := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [uniform_box_rate he hb, he.eventually_lt_const
    (show 0 < δ / 7 by positivity)] with i hi hsmall
  intro b
  rw [dist_comm, Real.dist_eq]
  exact (hi b).trans_lt (by linarith)

theorem select_box_tendsto (box : ι → β) (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ b, Bounds (num i b) (t i) (w i) (vol b) (e i)) :
    Tendsto (fun i => num i (box i) / t i - vol (box i)) l (𝓝 0) :=
  moving_box_tendsto (n := fun i => num i (box i)) (v := fun i => vol (box i))
    he (hb.mono fun i hi => hi (box i))

end Limits

/-- The common width in the paper uses the diagonal mass b⁶/(2ζ).
This identity converts it to the displayed rate in η/b⁶. -/
theorem diagonal_width {z η : ℝ} (d b : ℝ) (hz : 0 < z) (hη : 0 ≤ η) :
    width d η (b ^ 6 / (2 * z)) =
      (2 * z) ^ rate d * (η / b ^ 6) ^ rate d := by
  have he : η / (b ^ 6 / (2 * z)) = (2 * z) * (η / b ^ 6) := by
    rw [div_div_eq_mul_div]
    ring
  rw [width, he, Real.mul_rpow (by positivity) (by positivity)]

/-- The error constant in the conditional box estimate is independent
of the numerator's box and of the moving conditioning threshold. -/
theorem marked_uniform {ι β : Type*} {l : Filter ι} {d z C : ℝ}
    {b t η : ι → ℝ} {num : ι → β → ℝ} {vol : β → ℝ}
    (hd : 0 ≤ d) (hz : 0 < z) (hη : ∀ᶠ i in l, 0 ≤ η i)
    (hr : Tendsto (fun i => η i / (b i) ^ 6) l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ B, Bounds (num i B) (t i) ((b i) ^ 6 / (2 * z)) (vol B)
      (C * width d (η i) ((b i) ^ 6 / (2 * z)))) :
    (∀ᶠ i in l, ∀ B, |num i B / t i - vol B| ≤
        (7 * C * (2 * z) ^ rate d) * (η i / (b i) ^ 6) ^ rate d) ∧
      TendstoUniformly (fun i B => num i B / t i) vol l := by
  have hw : Tendsto (fun i => C * width d (η i) ((b i) ^ 6 / (2 * z))) l (𝓝 0) := by
    have h := ((hr.rpow_const (.inr (rate_pos hd).le)).const_mul ((2 * z) ^ rate d)).const_mul C
    rw [Real.zero_rpow (rate_pos hd).ne', mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hη] with i hi
    rw [diagonal_width d (b i) hz hi]
  refine ⟨?_, uniform_box_tendsto hw hb⟩
  filter_upwards [hη, uniform_box_rate hw hb] with i hi hir
  intro B
  refine (hir B).trans_eq ?_
  rw [diagonal_width d (b i) hz hi]
  ring

end GrossCrossings.Directional.ThreeBoxRate
