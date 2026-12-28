import GrossCrossings.Directional.PrimeOrbitRatePNT

/-! # The factor 42 from the interval-to-modulus ratio

For a common lower bound Y/D ≥ c n^(1/21)/log n, the normalized
Brun–Titchmarsh factor is at most 2 / logRatio c n. The input below
is a bound per parity after summing boxes and intervals. The number
42 is derived from this ratio.
-/
namespace GrossCrossings.Directional.PrimeOrbit

open Filter Arrival CubicBox ReturnVolume Real
open scoped Topology

noncomputable section

def ratioFloor (c : ℝ) (n : ℕ) := c * (n:ℝ)^(1/21:ℝ) / log n

def logRatio (c : ℝ) (n : ℕ) := log (ratioFloor c n) / log n

theorem logRatio_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (logRatio c) atTop (𝓝 (1/21:ℝ)) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => log c / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hm := (he.add_const (1/21:ℝ)).sub loss_zero
  rw [zero_add,sub_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnr : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans hnr
  have hlog := log_pos hnr
  rw [loss,logRatio,ratioFloor,log_div (by positivity) hlog.ne',
    log_mul hc.ne' (by positivity), log_rpow hn0]
  field_simp

theorem bt_factor {c : ℝ} {n : ℕ} {Y D : ℝ} (hn : 1 < n)
    (hl : 0 < logRatio c n) (hc : 0 < c) (h : ratioFloor c n ≤ Y/D) :
    2 * log n / log (Y/D) ≤ 2 / logRatio c n := by
  have hnr : 1 < (n:ℝ) := by exact_mod_cast hn
  have hlog := log_pos hnr
  have hfloor : 0 < ratioFloor c n := by unfold ratioFloor; positivity
  have hm := log_le_log hfloor h
  unfold logRatio at hl ⊢
  have he := (lt_div_iff₀ hlog).mp hl
  rw [zero_mul] at he
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) he hm

/-- Input the Brun–Titchmarsh majorant before evaluating the factor
coming from the logarithm. The additive volume error may be any o(1). -/
theorem prime_cap_bt {t c : ℝ} {E : ℕ → ℝ} (ht : 0 ≤ t) (hc : 0 < c)
    (hpnt : PNT) (he : Tendsto E atTop (𝓝 0))
    (hB : ∀ᶠ n in atTop, ∃ T : Finset ZMat,
      (∀ p ∈ population n, ∀ A, Window (threshold t p) p A →
        bit A 0 1 = true → ValidBlock p A → A ∈ T) ∧
      ∀ x y, ((parityClass T x y).card : ℝ) ≤
        primeScale n * ((2 / logRatio c n) * (perParity 1 t + E n))) :
    limsup (share t) atTop ≤
      min 1 ((42/24 : ℝ) * coefficient * t^(7/2:ℝ)) := by
  let R := fun n => (2 / logRatio c n) * (perParity 1 t + E n) - 42 * perParity 1 t
  have ht2 := (tendsto_const_nhds (x := (2:ℝ))).div (logRatio_limit hc)
    (by norm_num : (1/21:ℝ) ≠ 0)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hl := (ht2.mul (he.const_add (perParity 1 t))).sub_const (42 * perParity 1 t)
    norm_num at hl
    exact hl
  refine share_limsup_of_population ht ?_ hR hpnt.population
  filter_upwards [hB] with n h
  obtain ⟨T,hT,hb⟩ := h
  refine ⟨T,hT,fun x y => ?_⟩
  unfold R
  rw [add_sub_cancel]
  exact hb x y

end
end GrossCrossings.Directional.PrimeOrbit
