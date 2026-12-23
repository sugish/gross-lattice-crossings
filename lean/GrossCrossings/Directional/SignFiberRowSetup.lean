import GrossCrossings.Directional.SignFiberRowBridge

/-!
# Choosing the constants in the selected row bridge

First choose δ and γ from the product bounds. The ordinary and residual
decay rates may be different. This file verifies the numerical conditions
on the cutoff and height, leaving the integral identities and the two
outside estimates to the experiment.
-/

namespace GrossCrossings.Directional.SignFiberRowBridge

open Filter Topology Finset Real SignFiberAssembly SignFiberAssemblyRate SignFiberShape
  SignFiberGeneral SignFiberLocation

noncomputable section

variable {δ γ : ℝ} {L : Rates γ}

/-- The constants in Setup can be chosen after the two tail gains, for any
prescribed lower bound on the prefactor and any two positive decay rates. -/
theorem exists_setup (hδ : 0 < δ) (hγ : 0 < γ) (C : ℝ) {o z : ℝ} (ho : 0 < o) (hz : 0 < z) :
    ∃ L : Rates γ, Nonempty (Setup L δ) ∧ 0 < L.ε ∧ L.ε < log 2 ∧ C ≤ L.C ∧
      L.ordinary = o ∧ L.residual = z := by
  let b := min δ (1/2)
  let t := min (b/128) (min γ (log 2))
  let ε := t / 6
  have hb : 0 < b := lt_min hδ (by norm_num)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 < t := lt_min (by positivity) (lt_min hγ hl)
  have he : 0 < ε := by unfold ε; positivity
  have ht₁ : t ≤ b/128 := min_le_left _ _
  have ht₂ : t ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t ≤ log 2 := (min_le_right _ _).trans (min_le_right _ _)
  have he₁ : 3 * ε < b/128 := by unfold ε; linarith
  have he₂ : 3 * ε < γ := by unfold ε; linarith
  have he₃ : ε < log 2 := by unfold ε; linarith
  have hC : 0 ≤ max C (10 + 4*A) :=
    le_trans (by have := A_pos; positivity) (le_max_right _ _)
  let L : Rates γ := ⟨max C (10 + 4*A), ε, b/128, o, z, hC, he.le, he₁, he₂, ho, hz⟩
  exact ⟨L, ⟨⟨b, hb, min_le_right _ _, min_le_left _ _, rfl, he, le_max_right _ _⟩⟩,
    he, he₃, le_max_left _ _, rfl, rfl⟩

/-- At integral b m the cutoff is b m − 1, so the middle includes equality. -/
def Setup.threshold (S : Setup L δ) (m : ℕ) := ⌈S.b * m⌉₊ - 1

theorem Setup.cutoff (S : Setup L δ) {m : ℕ} (hm : 0 < m) :
    (S.threshold m : ℝ) < S.b * m ∧ S.b * m ≤ (S.threshold m : ℝ) + 1 ∧
      (S.threshold m : ℝ) < δ * m := by
  have hp := mul_pos S.pos (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  have hn := Nat.ceil_pos.mpr hp
  have hl := (cutoff_iff hp (S.threshold m)).mp le_rfl
  refine ⟨hl, ?_, hl.trans_le (mul_le_mul_of_nonneg_right S.within (Nat.cast_nonneg _))⟩
  rw [← Nat.cast_add_one, Setup.threshold, Nat.sub_add_cancel hn]
  exact Nat.le_ceil _

private theorem height_identity {ι : Type*} {I : Finset ι} {u ε : ℝ} (hm : 0 < I.card)
    (hu : u^2 = 1 / (π*M I)) :
    u^2 * exp (ε * I.card) = (2 / π) * exp ((ε - log 2) * I.card) := by
  have hp : (2:ℝ)^I.card = 2 * 2^(I.card-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hu, M, sub_mul, exp_sub, mul_comm (log 2), exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2), hp]
  field_simp

/-- The geometric constraints hold uniformly for every chosen index set
of that cardinality and every u with the required normalization. -/
theorem Setup.eventually_geometry (S : Setup L δ) (he : L.ε < log 2)
    {ι : Type*} {I : ℕ → Finset ι} (hm : Tendsto (fun i => (I i).card) atTop atTop) (a : ℝ) :
    ∀ᶠ i in atTop,
      (S.threshold (I i).card : ℝ) < S.b * (I i).card ∧
      S.b * (I i).card ≤ (S.threshold (I i).card : ℝ) + 1 ∧
      a ≤ exp (L.ε * (I i).card) ∧
      ∀ u : ℝ, u^2 = 1 / (π*M (I i)) → u^2 * exp (L.ε * (I i).card) < 1/2 := by
  have hx : Tendsto (fun i => ((I i).card:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have h₁ := tendsto_exp_atTop.comp (hx.const_mul_atTop S.height)
  have h₂ := (tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (sub_neg.mpr he))).const_mul
    (2 / π)
  rw [mul_zero] at h₂
  filter_upwards [hm.eventually_gt_atTop 0, h₁.eventually_ge_atTop a,
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi ha hu
  refine ⟨(S.cutoff hi).1,(S.cutoff hi).2.1,ha,fun u h => ?_⟩
  rw [height_identity hi h]
  exact hu

/-- Any finite critical ratio forces r ≤ m eventually. -/
theorem eventually_rank {m r : ℕ → ℕ} {x : ℝ} (hm : Tendsto m atTop atTop)
    (hw : Tendsto (fun i => (2:ℝ)^(r i-1) / ((m i:ℝ) * log (m i))) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, r i ≤ m i := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ)<2)).comp hm
  have hu := hw.mul ht
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one), hm.eventually_gt_atTop 1] with i hi hn
  have hn' : 1 < (m i : ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := log_pos hn'
  by_contra! hlt
  have hpow : (2:ℝ)^(m i) ≤ 2^(r i-1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : (m i:ℝ) * log (m i) ≤ (m i:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hp).trans
      (sub_le_self _ zero_le_one)) hp.le
  rw [Function.comp_apply, div_mul_div_comm, div_lt_iff₀ (by positivity), one_mul,
    mul_comm ((m i:ℝ)*log (m i))] at hi
  exact hi.not_ge (mul_le_mul hpow hs (by positivity) (by positivity))

/-- Both actual centers give all scale-only side conditions of Inputs. -/
theorem Setup.nearby (S : Setup L δ) (he : L.ε < log 2)
    {p m R k : ℕ → ℕ} {c a B : ℝ} {F : ℕ → ℝ}
    (h : Scale p c) (hf : Power F a) (hm : Cross p F m) (hr : Tendsto R atTop atTop)
    (hk : ∀ᶠ i in atTop, |(k i:ℝ) - μ p F m (R i)| ≤ B) (z : ℝ) :
    ∀ᶠ i in atTop, 0 < R i ∧ R i ≤ k i ∧
      (S.threshold (k i) : ℝ) < S.b * k i ∧ S.b * k i ≤ (S.threshold (k i) : ℝ) + 1 ∧
      z ≤ exp (L.ε * k i) ∧
      ∀ u : ℝ, u^2 = 1 / (π*M (range (k i))) → u^2 * exp (L.ε * k i) < 1/2 := by
  obtain ⟨hkt,hw⟩ := h.nearby hf hm hr hk
  have hg := S.eventually_geometry he (I := fun i => range (k i))
    (by simpa only [card_range] using hkt) z
  simp only [card_range] at hg
  filter_upwards [hr.eventually_gt_atTop 0, eventually_rank hkt hw, hg] with i hi hi' hv
  exact ⟨hi, hi', hv⟩

end
end GrossCrossings.Directional.SignFiberRowBridge
