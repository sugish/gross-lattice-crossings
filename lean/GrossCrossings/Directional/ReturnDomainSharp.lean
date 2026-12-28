import GrossCrossings.Directional.ReturnDomainUniform
import GrossCrossings.Directional.ReturnDomainRate

/-! # Explicit order of the inner and outer tolerance in (H6) -/

namespace GrossCrossings.Directional.ReturnDomain

open Filter Topology Set

theorem threshold_bound {s : ℝ} (hs : 0 < s) (hu : 4*s ≤ 1) :
    2/3 ≤ (Real.exp (2*s/3) - 1)/s ∧
    (Real.exp (2*s/3) - 1)/s ≤ 2/3 + Real.sqrt s := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by linarith : 0 ≤ 2*s/3) (by linarith)
  constructor
  · rw [le_div_iff₀ hs]
    linarith only [Real.add_one_le_exp (2*s/3)]
  · have hss : s ≤ Real.sqrt s := by
      simpa only [Real.mul_self_sqrt hs.le, mul_one] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by linarith : s ≤ 1))
          (Real.sqrt_nonneg s)
    refine le_trans ?_ (add_le_add_right hss (2/3))
    rw [div_le_iff₀ hs, sub_le_iff_le_add]
    refine he.trans ((div_le_iff₀ (by linarith : 0 < 1 - 2*s/3)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s), sq_nonneg s]

theorem sharp_bracket {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ K, ∀ (r l : ℝ), r ≠ 0 →
      (frame s r l w).det = r^3 →
      (w ∈ strip (-(C * Real.sqrt s)) → w ∈ event s r l) ∧
      (w ∈ event s r l → w ∈ strip (C * Real.sqrt s)) := by
  obtain ⟨C, hc, he⟩ := uniform_rate hK
  refine ⟨C+1, by linarith, ?_⟩
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 4*s ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with s h
    change s ≤ 1/4 at h
    linarith
  filter_upwards [he, hs, self_mem_nhdsWithin] with s h hsmall hpos w hw r l hr hd
  change 0 < s at hpos
  have hD (i) := abs_le.mp ((h w hw r l hr hd).2 i)
  obtain ⟨hl, hu⟩ := threshold_bound hpos hsmall
  constructor
  · intro ha i
    have hi : (diagonal i s r l w - 1)/s ≤ (Real.exp (2*s/3) - 1)/s := by
      linarith only [hl, (hD i).2, ha i, Real.sqrt_nonneg s]
    linarith only [(div_le_div_iff_of_pos_right hpos).mp hi]
  · intro ha i
    have hi : (diagonal i s r l w - 1)/s ≤ (Real.exp (2*s/3) - 1)/s :=
      (div_le_div_iff_of_pos_right hpos).mpr (by linarith only [ha i])
    linarith only [hu, (hD i).1, hi]

end GrossCrossings.Directional.ReturnDomain
