import GrossCrossings.Directional.AtomicHeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A typical multiplier in dimension two

A uniform approximation for the atomic mass A is an input. For each
nonzero multiplier we use a short congruence witness of height at most
M. The exceptional probability bound counts multipliers, not witnesses.
-/

open Filter Topology Real Finset
open GrossCrossings.Directional.AtomicHeight

namespace GrossCrossings.Directional.AtomicTypical

noncomputable def radius (C K P : ℝ) : ℝ :=
  ((1 + C/2) * √(log P) + K) / log P

/-- Removing the short-line term costs little once Z = P/M² is at most
the square root of log P. -/
theorem typical_bound {P M A C K : ℝ} (hp : 1 < P) (hm : 0 < M) (hc : 0 < C)
    (hz : 1 ≤ P / M^2) (ht : P / M^2 ≤ √(log P))
    (h : |P*A - P/M^2 - C * log M| ≤ K) :
    |P*A / log P - C/2| ≤ radius C K P := by
  have hp' : 0 < P := zero_lt_one.trans hp
  have hl := log_pos hp
  have hz' := log_nonneg hz
  have hb := log_le_sub_one_of_pos (zero_lt_one.trans_le hz)
  rw [log_div hp'.ne' (by positivity), log_pow, Nat.cast_ofNat] at hz' hb
  have hlo := mul_le_mul_of_nonneg_left (show log P - 2 * log M ≤ √(log P) by
    linarith only [hb, ht]) hc.le
  have hhi := mul_nonneg hc.le hz'
  rw [show P*A / log P - C/2 = (P*A - C/2 * log P) / log P by
    rw [sub_div, mul_div_cancel_right₀ _ hl.ne']]
  rw [abs_div, abs_of_pos hl, radius]
  apply div_le_div_of_nonneg_right _ hl.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi, h₁, h₂, ht, hz]

theorem radius_tendsto (C K : ℝ) :
    Tendsto (radius C K) atTop (𝓝 0) := by
  have hL : Tendsto (fun P : ℝ => √(log P)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have h₁ : Tendsto (fun P : ℝ => (1 + C/2) / √(log P)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have h₂ : Tendsto (fun P : ℝ => K / log P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [← zero_add (0 : ℝ)]
  refine (h₁.add h₂).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  have hl := log_pos hp
  have hs := sqrt_pos.mpr hl
  rw [radius, add_div]
  field_simp
  linarith only [congrArg (fun x : ℝ => (2+C)*x) (Real.sq_sqrt hl.le)]

section Finite

variable {P : ℕ} [Fact P.Prime] {A : ZMod P → ℝ} {M : ZMod P → ℕ}
  {C K ε : ℝ}

/-- The analytic input, including a witness in each relation lattice.
Minimality is not needed once the displayed bounds are known. -/
def Input (C K : ℝ) (M : ZMod P → ℕ) (A : ZMod P → ℝ) : Prop :=
  ∀ a ≠ 0, 0 < M a ∧ M a < P ∧ (relations a (M a)).Nonempty ∧
    1 ≤ (P : ℝ) / (M a : ℝ)^2 ∧
    |(P : ℝ)*A a - (P : ℝ)/(M a : ℝ)^2 - C * log (M a : ℝ)| ≤ K

/-- Uniform probability over the P−1 nonzero residue classes. -/
noncomputable def exceptional (C ε : ℝ) (A : ZMod P → ℝ) : ℝ :=
  ((((univ : Finset (ZMod P)).erase 0).filter fun a =>
      ε < |(P : ℝ) * A a / log P - C/2|).card : ℝ) / ((P : ℝ) - 1)

theorem exceptional_le (hc : 0 < C) (hi : Input C K M A)
    (he : radius C K P ≤ ε) :
    exceptional C ε A ≤ 4 / √(log P) := by
  have hp : (2 : ℝ) ≤ P := by
    exact_mod_cast (Fact.out : P.Prime).two_le
  have hp' : (1 : ℝ) < P := by linarith
  have hs := sqrt_pos.mpr (log_pos hp')
  let S := ((univ : Finset (ZMod P)).erase 0).filter fun a =>
    ε < |(P : ℝ) * A a / log P - C/2|
  change (S.card : ℝ) / ((P : ℝ)-1) ≤ _
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, ha'⟩ := S.exists_max_image M hne
    have hz : a ≠ 0 := (mem_erase.mp (mem_filter.mp ha).1).1
    obtain ⟨hm, hmp, _, h₁, h₂⟩ := hi a hz
    have hm' : (0 : ℝ) < M a := by exact_mod_cast hm
    have hsmall : √(log P) < (P : ℝ)/(M a : ℝ)^2 := by
      by_contra! ht
      exact (not_lt_of_ge ((typical_bound hp' hm' hc h₁ ht h₂).trans he))
        (mem_filter.mp ha).2
    have hsub : S ⊆ (((univ : Finset (ZMod P)).erase 0).filter fun b =>
        (relations b (M a)).Nonempty) := by
      intro b hb
      have hb' := (mem_filter.mp hb).1
      obtain ⟨v, hv⟩ := (hi b (mem_erase.mp hb').1).2.2.1
      obtain ⟨hv', hrel⟩ := mem_filter.mp hv
      obtain ⟨hv₁, hv₂, hv₃⟩ := mem_box.mp hv'
      exact mem_filter.mpr ⟨hb', v, mem_filter.mpr
        ⟨mem_box.mpr ⟨hv₁, hv₂, hv₃.trans (ha' b hb)⟩, hrel⟩⟩
    have hb : (S.card : ℝ) ≤ 2 * (M a : ℝ)^2 := by
      exact_mod_cast (card_le_card hsub).trans (short_multiplier_bound hmp)
    rw [div_le_div_iff₀ (by linarith) hs]
    linarith only [hp, mul_le_mul_of_nonneg_right hb hs.le,
      (lt_div_iff₀ (by positivity : (0 : ℝ) < (M a : ℝ)^2)).mp hsmall]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (by norm_num) hs.le

end Finite

/-- Convergence in probability from a uniform approximation, stated
without having to choose a common probability space for varying P. -/
theorem typical_in_probability {C K : ℝ} (hc : 0 < C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ P : ℕ in atTop, ∀ [Fact P.Prime] (M : ZMod P → ℕ) (A : ZMod P → ℝ),
      Input C K M A → exceptional C ε A < δ := by
  have hr : Tendsto (fun P : ℕ => radius C K P) atTop (𝓝 0) :=
    (radius_tendsto C K).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun P : ℕ => 4 / √(log P)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hr.eventually (gt_mem_nhds hε), hs.eventually (gt_mem_nhds hδ)]
    with P hp hp'
  intro h M A hi
  exact lt_of_le_of_lt (exceptional_le hc hi hp.le) hp'

end GrossCrossings.Directional.AtomicTypical
