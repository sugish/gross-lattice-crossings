import GrossCrossings.Directional.PartnerGridScaleBounds
import GrossCrossings.Directional.PartnerCriticalGrid
import GrossCrossings.Directional.PartnerDivisor
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A common subpower bound for the one-seventh grid variance

The smooth test is fixed. The only arithmetic inputs are uniform
containment in the box and a second moment for the multiplicities.
The source determinant can vary arbitrarily in the box.
-/

namespace GrossCrossings.Directional.PartnerGridScale

open Filter Finset PartnerScale PartnerDecay PartnerPoisson MeasureTheory
open scoped ContDiff Topology

private theorem peak_bound (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 2 ≤ R → (peak (cutoff C R):ℝ) ≤ c * R^a := by
  obtain ⟨c,hc,h⟩ := PartnerDivisor.tauMax_subpower (half_pos ha)
  have hf := factor_pos C
  refine ⟨c * (3 + 3 * factor C)^(a/2), by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith only [hR]
  calc
    _ ≤ c * (cutoff C R:ℝ)^(a/2) := h _
    _ ≤ c * ((3 + 3 * factor C) * R^2)^(a/2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (cutoff_le C hR) (half_pos ha).le) hc.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hr.le,
        show ((2:ℕ):ℝ) * (a/2) = a by push_cast; ring, mul_assoc]

private theorem harmonic_bound {a η : ℝ} (ha : 0 < a) (hη : 1/7 ≤ η) (hu : η ≤ 1) :
    ∀ᶠ R : ℝ in atTop,
      (∑ b ∈ Icc 1 ⌈delta η R * T R⌉₊, 1/(b:ℝ)) ≤ 3 * R^a := by
  have hlim := Subpower.log_pow 1 _ ha
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually (gt_mem_nhds zero_lt_one)]
    with R hR hlog
  have hr : 0 < R := by linarith only [hR]
  have hr₁ : 1 ≤ R^a := Real.one_le_rpow (by linarith only [hR]) ha.le
  have hl : Real.log R ≤ R^a := by
    change Real.log R ^ 1 / R^a < 1 at hlog
    rw [pow_one,div_lt_one (by positivity : 0 < R^a)] at hlog
    exact hlog.le
  let P := ⌈delta η R * T R⌉₊
  obtain ⟨hδ,hδ',hs,ht,htr,_⟩ := scales hη hu hR
  obtain ⟨hp,hp',_⟩ := ceil_bounds ht hδ hδ' hs
  have hp₂ : (P:ℝ) ≤ R^2 := by
    change (P:ℝ) ≤ 2 * T R at hp'
    nlinarith only [hp',htr,hR]
  have hpl := Real.log_le_log (zero_lt_one.trans_le hp) hp₂
  rw [Real.log_pow] at hpl
  push_cast at hpl
  have hh : (∑ b ∈ Icc 1 P, 1/(b:ℝ)) ≤ 1 + Real.log P := by
    have h := harmonic_le_one_add_log P
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [one_div] using h
  exact hh.trans (by linarith only [hpl,hl,hr₁])

/-- The mean squared deviation on every source grid at or above the threshold
is bounded by the expected partner scale times any fixed positive power. -/
theorem smooth_grid {s : ℝ → Finset ℕ} {m : ℝ → ℕ → ℕ} {η L M : ℝ} {ψ : ℝ → ℝ}
    (hs : Box s)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, (∑ E ∈ s R, (m R E : ℝ)^2) ≤ C*R^ε*T R)
    (he : 1/7 ≤ η) (he' : η ≤ 1)
    (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) (hL : 0 ≤ L)
    (hn : ∀ t, 0 ≤ ψ t) (ht : ∀ t, ψ t ≠ 0 → 0 < t ∧ t ≤ L) (hb : ∀ t, ψ t ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ s R, ∀ [NeZero D],
        (∑ j : ZMod D, (PartnerIncidence.smooth (s R) (m R) (X η R) R ψ D j.val -
          smoothMean (s R) (m R) (X η R) R (∫ z, ψ z) D)^2) / (D:ℝ) ≤
            C * R^ε * (delta η R * T R) := by
  intro ε hε
  let a := ε/5
  have ha : 0 < a := by unfold a; positivity
  have hsmall := hs.small (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨C,hC⟩ := hs
  obtain ⟨c,hc',hpeak⟩ := peak_bound C ha
  obtain ⟨b,hb',hmass⟩ := hm a ha
  obtain ⟨K,hK,hgrid⟩ := critical_grid hc hψ hL hn ht hb
  let A := 3 + 2 * factor C + c + b
  have hf := factor_pos C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨K * A^5,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), hsmall, hC, hmass, harmonic_bound ha he he']
    with R hR hsmall hbox hmass hhar
  intro D hD _
  obtain ⟨hδ,hδ',hS,hT,_,hB,_⟩ := scales he he' hR
  obtain ⟨hD',hd,hz,hu⟩ := parameters C he he' hR (hsmall D hD)
  have hr : 0 < R := by linarith only [hR]
  have hx : 0 < X η R := by unfold X; positivity
  have hr₁ : 1 ≤ R^a := Real.one_le_rpow (by linarith only [hR]) ha.le
  have hi : A ≤ A*R^a := le_mul_of_one_le_right hA.le hr₁
  have h₁ : 1 ≤ A*R^a := le_trans (by unfold A; linarith only [hf,hc',hb']) hi
  have h₂ : 2 * factor C ≤ A*R^a :=
    le_trans (by unfold A; linarith only [hc',hb']) hi
  have hc₁ : c ≤ A := by unfold A; linarith only [hf,hb']
  have hb₁ : b ≤ A := by unfold A; linarith only [hf,hc']
  have ha₁ : 3 ≤ A := by unfold A; linarith only [hf,hb',hc']
  have hpos (E : ℕ) (hE : E ∈ s R) : 0 < E :=
    Nat.zero_lt_of_lt (parameters C he he' hR (hsmall E hE)).1
  have hdiam (E : ℕ) (hE : E ∈ s R) : ((E:ℤ)-D).natAbs ≤ width C R :=
    diameter (hbox D hD) (hbox E hE) (zero_le_one.trans hB)
  have hp := (hpeak R hR).trans (mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hr₁))
  have hh := hhar.trans (mul_le_mul_of_nonneg_right ha₁ (zero_le_one.trans hr₁))
  have hm' := hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb₁ (zero_le_one.trans hr₁)) (zero_le_one.trans hT))
  have hd' := hd.trans (div_le_div_of_nonneg_right h₂ (zero_le_one.trans hS))
  refine (hgrid (D := D) (s R) (m R) (width C R) (cutoff C R) (X η R) R (T R) (A*R^a)
    hD' hx hr hδ' hpos hdiam hS h₁ hd' hz hu hp hh hm').trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le,
    show a * ((5:ℕ):ℝ) = ε by unfold a; push_cast; ring]
  unfold delta
  ring

end GrossCrossings.Directional.PartnerGridScale
