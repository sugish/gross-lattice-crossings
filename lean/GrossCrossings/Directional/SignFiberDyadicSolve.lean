import GrossCrossings.Directional.SignFiberDyadicCenter
import GrossCrossings.Directional.SignFiberDyadicMean
import GrossCrossings.Directional.SignFiberDyadicSlope
import GrossCrossings.Directional.SignFiberDyadicVariance

/-!
# Solving the tilt equation at a moving integer

The normalized mean has a strictly increasing limit as a function
of the positive scale. Comparing it at two fixed perturbations is
enough to recover the scale of the exact real center.
-/

namespace GrossCrossings.Directional.SignFiberDyadicSolve

open Filter Topology Real Finset SignFiberWindow SignFiberDyadicCenter SignFiberDyadicBand

noncomputable section

variable {m k : ℕ → ℕ} {d : ℝ}

/-- Exact center for each interior count, with the default of `center`
off the admissible range. -/
def v (m k : ℕ → ℕ) (j : ℕ) : ℝ := center univ (N (m j)) (k j)

theorem spec (hki : ∀ᶠ j in atTop, 0 < k j ∧ k j < m j) :
    ∀ᶠ j in atTop, 0 < v m k j ∧ SignFiberRetilt.A univ (N (m j)) (v m k j) = k j := by
  filter_upwards [hki] with j hj
  exact center_spec (N_pos _) (Nat.cast_pos.mpr hj.1)
    (by simpa only [card_univ, Fintype.card_fin, Nat.cast_lt] using hj.2)

theorem limit (hs : PrimeScale (SignFiberPrime.q 1))
    (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hk : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 (d * log (1 + 1/d))))
    (hki : ∀ᶠ j in atTop, 0 < k j ∧ k j < m j) :
    Tendsto (fun j => v m k j / ((m j : ℝ) * log (m j))) atTop (𝓝 d) := by
  let W := fun j => d * ((m j : ℝ) * log (m j))
  have hpos : ∀ᶠ j in atTop, 0 < (m j : ℝ) ∧ 0 < (m j : ℝ) * log (m j) := by
    filter_upwards [hm.eventually_gt_atTop 1] with j hj
    have h1 : 1 < (m j : ℝ) := by exact_mod_cast hj
    have h0 := zero_lt_one.trans h1
    exact ⟨h0, mul_pos h0 (log_pos h1)⟩
  have hW (x : ℝ) :
      Tendsto (fun j => W j * x / ((m j : ℝ) * log (m j))) atTop (𝓝 (d*x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with j hj
    exact (eq_div_iff hj.2.ne').2 (by unfold W; ring)
  have hb : Brackets atTop (fun j => univ) (fun j => N (m j)) (fun j => k j) W := by
    intro t ht ht'
    have ha : 0 < d*(1-t) := mul_pos hd (sub_pos.mpr ht')
    have hl : d*(1-t) < d := by nlinarith
    have hu : d < d*(1+t) := by nlinarith
    have h₁ := (SignFiberDyadicMean.limit hs hm ha (hW (1-t))).eventually_lt hk
      (SignFiberDyadicSlope.strict ha hl)
    have h₂ := hk.eventually_lt
      (SignFiberDyadicMean.limit hs hm (hd.trans hu) (hW (1+t))) (SignFiberDyadicSlope.strict hd hu)
    filter_upwards [hpos, h₁, h₂] with j hj h₁j h₂j
    exact ⟨((div_lt_div_iff_of_pos_right hj.1).mp h₁j).le,
      ((div_lt_div_iff_of_pos_right hj.1).mp h₂j).le⟩
  have h : Tendsto (fun j => v m k j / W j) atTop (𝓝 1) := by
    refine center_ratio ?_ hb
    filter_upwards [hki, hpos] with j hj hj'
    exact ⟨N_pos _, mul_pos hd hj'.2, Nat.cast_pos.mpr hj.1,
      by simpa only [card_univ, Fintype.card_fin, Nat.cast_lt] using hj.2⟩
  have h' := h.mul_const d
  rw [one_mul] at h'
  refine h'.congr' ?_
  filter_upwards [hpos] with j hj
  have hne := hj.2.ne'
  change v m k j / W j * d = _
  unfold W
  field_simp

/-- The interior condition follows from the limiting fraction. -/
theorem interior (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hk : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 (d * log (1 + 1/d)))) :
    ∀ᶠ j in atTop, 0 < k j ∧ k j < m j := by
  have h1 : 1 < 1 + 1/d := lt_add_of_pos_right _ (by positivity)
  have hlo := mul_pos hd (log_pos h1)
  have hhi : d * log (1 + 1/d) < 1 := by
    refine (mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos
      (zero_lt_one.trans h1) h1.ne') hd).trans_eq ?_
    rw [add_sub_cancel_left]
    field_simp
  filter_upwards [hm.eventually_gt_atTop 0, hk.eventually (Ioo_mem_nhds hlo hhi)]
    with j hj h
  have hj' : 0 < (m j : ℝ) := Nat.cast_pos.mpr hj
  have h₁ := (lt_div_iff₀ hj').mp h.1
  have h₂ := (div_lt_iff₀ hj').mp h.2
  rw [zero_mul] at h₁
  rw [one_mul] at h₂
  exact ⟨Nat.cast_pos.mp h₁, Nat.cast_lt.mp h₂⟩

/-- Variance divergence at the exact solution. -/
theorem variance (hs : PrimeScale (SignFiberPrime.q 1))
    (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hk : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 (d * log (1 + 1/d)))) :
    Tendsto (fun j => SignFiberRetilt.V univ (N (m j)) (v m k j)) atTop atTop :=
  SignFiberDyadicVariance.tendsto hs hm hd (limit hs hm hd hk (interior hm hd hk))

/-- At the critical fraction the tilt has the critical scale. -/
theorem at_star (hs : PrimeScale (SignFiberPrime.q 1)) (hm : Tendsto m atTop atTop)
    (hk : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 θ)) :
    Tendsto (fun j => v m k j / ((m j : ℝ) * log (m j))) atTop (𝓝 SignFiberLocation.dStar) := by
  rw [← SignFiberDyadicSlope.at_star] at hk
  exact limit hs hm SignFiberLocation.dStar_pos hk
    (interior hm SignFiberLocation.dStar_pos hk)

end
end GrossCrossings.Directional.SignFiberDyadicSolve
