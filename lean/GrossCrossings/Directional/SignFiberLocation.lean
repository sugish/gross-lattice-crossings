import GrossCrossings.Directional.SignFiberCrossing
import GrossCrossings.Directional.SignTransition

/-!
# Location of the first product crossing

The sole asymptotic input about the entries is `ProductLimit`, at fixed
positive arguments. The first crossing of either T or D tends to infinity
and forces log P / m to tend to log 2 by elementary product bounds. Testing
on either side of the unique entropy root then locates its moving ratio.
-/

namespace GrossCrossings.Directional.SignFiberLocation

open Finset Filter Topology Real SignFiberCenter SignFiberCrossing SignTransition

/-- The positive solution of f(d) = log 2. -/
noncomputable def dStar : ℝ := Classical.choose SignTransition.root

theorem dStar_pos : 0 < dStar := (Classical.choose_spec SignTransition.root).1

theorem f_dStar : f dStar = log 2 := (Classical.choose_spec SignTransition.root).2.1

/-- Fixed-argument asymptotic for the exact product, with denominator p i + 1. -/
def ProductLimit (p : ℕ → ℕ) : Prop :=
  ∀ d : ℝ, 0 < d →
    Tendsto (fun m : ℕ => log (P p (d * ((m : ℝ) * log m)) m) / (m : ℝ))
      atTop (𝓝 (f d))

/-- Either normalization is allowed, even if the choice varies with r. -/
def Crosses (p : ℕ → ℕ) (r m : ℕ) : Prop :=
  IsCrossing (T p ((2:ℝ)^(r-1))) m ∨ IsCrossing (D p ((2:ℝ)^(r-1)) r) m

variable {p : ℕ → ℕ} {r s : ℕ}

private theorem C_lt_four (hr : 5 ≤ r) : C r < 4 := by
  have hr' : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : 0 < (r : ℝ) - 3 := by linarith
  have hπ : (3 : ℝ)^2 < π^2 :=
    pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by decide)
  unfold C
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right hπ h3]

private theorem scaled_step {a w : ℝ} (hw : 1 < w)
    (h : IsCrossing (fun i => a * score p w i) s) :
    w < (p (s-1) : ℝ) + 2 := by
  have hs := h.two_le
  have hb := (h.before (s-1) (by omega) (by omega)).trans_le
    (previous_bound (p := p) (m := s) (a := a) hw (by omega) h.upper)
  rw [lt_div_iff₀ (by positivity)] at hb
  linarith

/-- Two finite comparisons at either first crossing. -/
theorem crossing_bounds (hr : 5 ≤ r) (hc : Crosses p r s) :
    (2:ℝ)^(r-1) < (p (s-1) : ℝ) + 2 ∧
    1/16 < score p ((2:ℝ)^(r-1)) s ∧ score p ((2:ℝ)^(r-1)) s ≤ 1 := by
  have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  rcases hc with h|h
  · refine ⟨scaled_step (a := 2) hw h, ?_⟩
    have h₁ := h.lower
    have h₂ := h.upper
    unfold T at h₁ h₂
    constructor <;> linarith
  · have he : D p ((2:ℝ)^(r-1)) r =
        fun i => 2 * C r * score p ((2:ℝ)^(r-1)) i := funext (D_eq p _ r)
    rw [he] at h
    have hs := score_pos p hw s
    have hlo := mul_lt_mul_of_pos_right (half_lt_C (show 4 ≤ r by omega)) hs
    have hhi := mul_lt_mul_of_pos_right (C_lt_four hr) hs
    refine ⟨scaled_step hw h, ?_, ?_⟩
    · linarith [h.lower]
    · linarith [h.upper]

variable {m : ℕ → ℕ}

/-- Escape of the first crossing, without a prime number theorem. -/
theorem crossing_atTop (hp : StrictMono p) (hc : ∀ᶠ r in atTop, Crosses p r (m r)) :
    Tendsto m atTop atTop := by
  have hw : Tendsto (fun r : ℕ => (2:ℝ)^(r-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_sub_atTop_nat 1)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hc, eventually_ge_atTop 5, hw.eventually (eventually_ge_atTop
    ((p b : ℝ) + 2))] with r h hr hb
  by_contra! hlt
  have hle : (p (m r - 1) : ℝ) ≤ p b :=
    Nat.cast_le.mpr (hp.monotone (by omega))
  exact (crossing_bounds hr h).1.not_ge ((add_le_add_left hle 2).trans hb)

/-- The power of two in the denominator gives the entire main term. -/
theorem log_normalization {w : ℝ} (hw : 1 < w) (hs : 0 < s) :
    log (P p w s) / (s : ℝ) = log (score p w s) / (s : ℝ) + log 2 := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hP : 0 < P p w s := by
    unfold P
    exact prod_pos fun i _ => by positivity
  rw [score_eq, log_div hP.ne' (by positivity), log_pow]
  field_simp
  ring

/-- At a first crossing the normalized logarithm tends to log 2. -/
theorem log_limit (hp : StrictMono p) (hc : ∀ᶠ r in atTop, Crosses p r (m r)) :
    Tendsto (fun r : ℕ => log (P p ((2:ℝ)^(r-1)) (m r)) / (m r : ℝ))
      atTop (𝓝 (log 2)) := by
  have hm := crossing_atTop hp hc
  have hm' : Tendsto (fun r => (m r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hlo : Tendsto (fun r => log (1/16) / (m r : ℝ) + log 2) atTop (𝓝 (log 2)) := by
    simpa only [zero_add] using (hm'.const_div_atTop (log (1/16))).add_const (log 2)
  have hb : ∀ᶠ r in atTop, log (1/16) / (m r : ℝ) + log 2 ≤
      log (P p ((2:ℝ)^(r-1)) (m r)) / (m r : ℝ) ∧
      log (P p ((2:ℝ)^(r-1)) (m r)) / (m r : ℝ) ≤ log 2 := by
    filter_upwards [hc, eventually_ge_atTop 5, hm.eventually (eventually_gt_atTop 0)]
      with r h hr hmr
    have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
    obtain ⟨_, h₁, h₂⟩ := crossing_bounds hr h
    rw [log_normalization hw hmr]
    constructor
    · exact add_le_add_left (div_le_div_of_nonneg_right
        (log_le_log (by norm_num) h₁.le) (by positivity)) _
    · exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg
        (log_nonpos (score_pos p hw _).le h₂) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- Larger values of the real argument can only increase the normalized log product. -/
theorem normalized_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (p : ℕ → ℕ) (s : ℕ) :
    log (P p a s) / (s : ℝ) ≤ log (P p b s) / (s : ℝ) := by
  refine div_le_div_of_nonneg_right (log_le_log ?_ ?_) (by positivity)
  · exact prod_pos fun i _ => by positivity
  · apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i _
      exact div_le_div_of_nonneg_right (add_le_add_right hab _) (by positivity)

variable {u : ℕ → ℝ}

/-- Two tests at fixed arguments suffice to trap any moving argument whose
normalized logarithm tends to log 2. No uniformity in d is required. -/
theorem bracket (hlim : ProductLimit p) (hm : Tendsto m atTop atTop)
    (hu : ∀ᶠ r in atTop, 0 < u r)
    (hlog : Tendsto (fun r => log (P p (u r) (m r)) / (m r : ℝ)) atTop (𝓝 (log 2)))
    {a b : ℝ} (ha : 0 < a) (hl : a < dStar) (hh : dStar < b) :
    ∀ᶠ r in atTop, a < u r / ((m r : ℝ) * log (m r)) ∧
      u r / ((m r : ℝ) * log (m r)) < b := by
  have hb := dStar_pos.trans hh
  have h₀ : f a < log 2 := (increasing ha dStar_pos hl).trans_eq f_dStar
  have h₁ : log 2 < f b := f_dStar.symm.trans_lt (increasing dStar_pos hb hh)
  have ht := ((hlim a ha).comp hm).eventually_lt hlog h₀
  have ht' := hlog.eventually_lt ((hlim b hb).comp hm) h₁
  filter_upwards [hu, ht, ht', hm.eventually (eventually_gt_atTop 1)] with r h hlt hlt' hr
  have hs : (1:ℝ) < m r := by exact_mod_cast hr
  have hs' : 0 < (m r : ℝ) * log (m r) := mul_pos (zero_lt_one.trans hs) (log_pos hs)
  rw [lt_div_iff₀ hs', div_lt_iff₀ hs']
  constructor
  · exact lt_of_not_ge fun e => hlt.not_ge (normalized_mono h e p (m r))
  · exact lt_of_not_ge fun e => hlt'.not_ge (normalized_mono (mul_pos hb hs') e p (m r))

/-- General inversion of the product asymptotic at level log 2. -/
theorem locate (hlim : ProductLimit p) (hm : Tendsto m atTop atTop)
    (hu : ∀ᶠ r in atTop, 0 < u r)
    (hlog : Tendsto (fun r => log (P p (u r) (m r)) / (m r : ℝ)) atTop (𝓝 (log 2))) :
    Tendsto (fun r => u r / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (max_lt ha dStar_pos)
    have h := bracket hlim hm hu hlog ((le_max_right _ _).trans_lt hc) hc'
      (show dStar < dStar + 1 by linarith)
    exact h.mono fun _ he => ((le_max_left _ _).trans_lt hc).trans he.1
  · have h := bracket hlim hm hu hlog (half_pos dStar_pos) (half_lt_self dStar_pos) hb
    exact h.mono fun _ he => he.2

/-- The location law for any choice between the first crossings of T and D. -/
theorem location (hp : StrictMono p) (hlim : ProductLimit p)
    (hc : ∀ᶠ r in atTop, Crosses p r (m r)) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) :=
  locate (u := fun r => (2:ℝ)^(r-1)) hlim (crossing_atTop hp hc)
    (Eventually.of_forall fun _ => by positivity) (log_limit hp hc)

/-- For the usual initial entry, there exist first crossings at all orders
r ≥ 5 for both normalizations, and both location ratios have the same limit. -/
theorem both_locations (hp : StrictMono p) (hp0 : p 0 ≤ 3) (hlim : ProductLimit p) :
    ∃ t d : ℕ → ℕ,
      (∀ r : ℕ, 5 ≤ r → IsCrossing (T p ((2:ℝ)^(r-1))) (t r) ∧
        IsCrossing (D p ((2:ℝ)^(r-1)) r) (d r)) ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((t r : ℝ) * log (t r))) atTop (𝓝 dStar) ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((d r : ℝ) * log (d r))) atTop (𝓝 dStar) := by
  have hex : ∀ r : ℕ, ∃ t d : ℕ, 5 ≤ r → IsCrossing (T p ((2:ℝ)^(r-1))) t ∧
      IsCrossing (D p ((2:ℝ)^(r-1)) r) d := by
    intro r
    by_cases hr : 5 ≤ r
    · obtain ⟨ht, hd⟩ := SignFiberCrossing.both hp hp0 hr
      obtain ⟨t, h⟩ := ht.exists
      obtain ⟨d, h'⟩ := hd.exists
      exact ⟨t, d, fun _ => ⟨h, h'⟩⟩
    · exact ⟨0, 0, fun h => (hr h).elim⟩
  choose t d h using hex
  exact ⟨t, d, h, location hp hlim ((eventually_ge_atTop 5).mono fun r hr =>
    Or.inl (h r hr).1), location hp hlim ((eventually_ge_atTop 5).mono fun r hr =>
    Or.inr (h r hr).2)⟩

end GrossCrossings.Directional.SignFiberLocation
