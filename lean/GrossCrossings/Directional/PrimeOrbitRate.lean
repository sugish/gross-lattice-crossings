import GrossCrossings.Directional.PrimeOrbitUnit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The last transfer from a uniform bound per parity

The outer cover and the analytic estimate on its four classes are
hypotheses. The finite orbit argument, the constants, the vanishing
of the relative error and normalization by a dyadic population are
handled here.
-/
namespace GrossCrossings.Directional.PrimeOrbit

open Filter Arrival CubicBox ReturnVolume Real
open scoped Topology

noncomputable section

def primeScale (n : ℕ) : ℝ := (n:ℝ) / log n

def loss (n : ℕ) : ℝ := log (log n) / log n

def cap (t : ℝ) := (42/24 : ℝ) * coefficient * t^(7/2:ℝ)

def share (t : ℝ) (n : ℕ) : ℝ := ((hits n t).card : ℝ) / (population n).card

/-- The bound per parity has already summed all boxes and intervals.
Only the odd-first matrices passing the unit test need to be covered. -/
def Outer (t : ℝ) (E : ℝ) (n : ℕ) : Prop :=
  ∃ T : Finset ZMat,
    (∀ p ∈ population n, ∀ A, Window (threshold t p) p A →
      bit A 0 1 = true → ValidBlock p A → A ∈ T) ∧
    ∀ x y, ((parityClass T x y).card : ℝ) ≤ primeScale n * (42 * perParity 1 t + E)

theorem parity_cap (t : ℝ) : 7 * (42 * perParity 1 t) / 24 = cap t := by
  have hm := main_term 1 t
  simp_rw [← Finset.sum_mul] at hm
  rw [weight_total,one_mul] at hm
  unfold cap
  linarith only [hm]

theorem finite_rate {n : ℕ} {t E : ℝ} (hn : 64 ≤ n)
    (ht : 0 ≤ t) (h1 : 4 * threshold t n ≤ 1) (hB : Outer t E n) :
    ((hits n t).card : ℝ) ≤ primeScale n * (cap t + 7/24*E) := by
  obtain ⟨T,hc,hb⟩ := hB
  refine (dyadic_valid hn ht h1 T hc hb).trans (le_of_eq ?_)
  rw [← parity_cap]
  ring

theorem threshold_zero (t : ℝ) : Tendsto (threshold t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/7)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold threshold
  simpa [Function.comp_def] using h.const_mul t

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  unfold loss
  simpa [Function.comp_def] using h.comp hl

/-- The explicit count bound (1), with error constant 7C/24. -/
theorem count_rate {t C : ℝ} (ht : 0 ≤ t)
    (hB : ∀ᶠ n in atTop, Outer t (C * loss n) n) :
    ∀ᶠ n in atTop, ((hits n t).card : ℝ) ≤
      primeScale n * (cap t + 7/24 * C * loss n) := by
  filter_upwards [eventually_ge_atTop 64,hB,
    (threshold_zero t).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with n hn hb h
  rw [mul_assoc (7/24:ℝ)]
  exact finite_rate hn ht (by linarith only [h]) hb

theorem share_range (t : ℝ) (n : ℕ) : 0 ≤ share t n ∧ share t n ≤ 1 := by
  classical
  unfold share
  refine ⟨by positivity, ?_⟩
  by_cases h : (population n).card = 0
  · simp [h]
  apply (div_le_one (by positivity : 0 < ((population n).card : ℝ))).mpr
  exact_mod_cast Finset.card_le_card (show hits n t ⊆ population n from Finset.filter_subset _ _)

/-- A normalized dyadic population of size one converts the counting
bound into an upper limit for the fraction of successful primes. -/
theorem share_limsup_of_population {t : ℝ} {E : ℕ → ℝ} (ht : 0 ≤ t)
    (hB : ∀ᶠ n in atTop, Outer t (E n) n) (he : Tendsto E atTop (𝓝 0))
    (hpop : Tendsto (fun n => ((population n).card : ℝ) / primeScale n) atTop (𝓝 1)) :
    limsup (share t) atTop ≤ min 1 (cap t) := by
  have hi : ∀ᶠ n in atTop, share t n ≤ 1 := Eventually.of_forall fun n => (share_range t n).2
  have hlo : ∃ᶠ n in atTop, 0 ≤ share t n :=
    (Eventually.of_forall fun n => (share_range t n).1).frequently
  have hc := IsCoboundedUnder.of_frequently_ge hlo
  refine le_min (limsup_le_of_le hc hi)
    ((limsup_le_iff hc (isBoundedUnder_of_eventually_le hi)).mpr ?_)
  intro b hb
  have hlim : Tendsto
      (fun n => (cap t + 7/24 * E n) / (((population n).card : ℝ) / primeScale n))
      atTop (𝓝 (cap t)) := by
    simpa using! ((he.const_mul (7/24:ℝ)).const_add (cap t)).div hpop one_ne_zero
  filter_upwards [eventually_ge_atTop 64,hB,
    (threshold_zero t).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hlim.eventually (gt_mem_nhds hb),hpop.eventually (lt_mem_nhds zero_lt_one)]
    with n hn h ht' hlt hpos
  have hcount := finite_rate hn ht (by linarith only [ht']) h
  have hscale : 0 < primeScale n :=
    div_pos (by exact_mod_cast (show 0 < n by omega)) (log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hcard : 0 < ((population n).card : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ hscale).mp hpos
  refine lt_of_le_of_lt ?_ hlt
  rw [share, div_div_eq_mul_div, mul_comm _ (primeScale n)]
  exact div_le_div_of_nonneg_right hcount hcard.le

end
end GrossCrossings.Directional.PrimeOrbit
