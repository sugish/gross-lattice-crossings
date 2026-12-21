import GrossCrossings.Directional.SignFiberCenter
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First downward crossings with the two normalizations

With zero-based entries, `P p w m` is the product of the first m prime
ratios. For a nonempty list, M = 2^(m-1), T = P/M and D = C_r T.
The unscaled score in SignFiberCenter is P/2^m.
-/

namespace GrossCrossings.Directional.SignFiberCrossing

open Finset Filter Topology Real SignFiberCenter

variable {p : ℕ → ℕ} {w a : ℝ} {r m : ℕ}

noncomputable def P (p : ℕ → ℕ) (w : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, ((p i : ℝ) + w) / ((p i : ℝ) + 1)

noncomputable def T (p : ℕ → ℕ) (w : ℝ) (m : ℕ) : ℝ :=
  2 * score p w m

noncomputable def C (r : ℕ) : ℝ :=
  6 * (r : ℝ) / (π ^ 2 * ((r : ℝ) - 3))

noncomputable def D (p : ℕ → ℕ) (w : ℝ) (r m : ℕ) : ℝ :=
  C r * T p w m

theorem score_eq (p : ℕ → ℕ) (w : ℝ) (m : ℕ) :
    score p w m = P p w m / 2 ^ m := by
  unfold P score factor
  rw [prod_div_distrib, prod_mul_distrib, prod_const, card_range,
      prod_div_distrib, mul_comm ((2:ℝ)^m), div_mul_eq_div_div]

theorem T_eq (p : ℕ → ℕ) (w : ℝ) (hm : 0 < m) :
    T p w m = P p w m / (2:ℝ)^(m - 1) := by
  rw [T, score_eq, ← Nat.sub_add_cancel hm, pow_succ]
  field_simp
  simp

theorem D_eq (p : ℕ → ℕ) (w : ℝ) (r m : ℕ) :
    D p w r m = 2 * C r * score p w m := by
  unfold D T
  ring

/-- Crossing is tested at positive integer sample sizes. -/
structure IsCrossing (U : ℕ → ℝ) (m : ℕ) : Prop where
  two_le : 2 ≤ m
  before : ∀ i : ℕ, 0 < i → i < m → 1 < U i
  previous_lt_two : U (m-1) < 2
  lower : 1 / 2 < U m
  upper : U m ≤ 1
  after : ∀ i : ℕ, m < i → U i < 1

theorem ratio_bounds (hp : StrictMono p) (hw : 1 < w) (ha : 0 < a) (s h : ℕ) :
    factor p w (s + h - 1) ^ h ≤ a * score p w (s + h) / (a * score p w s) ∧
    a * score p w (s + h) / (a * score p w s) ≤ factor p w s ^ h := by
  rw [mul_div_mul_left _ _ ha.ne']
  exact SignFiberCenter.ratio_bounds hp hw s h

private theorem exists_below (hp : StrictMono p) (hw : 1 < w) (ha : 0 < a) :
    ∃ m : ℕ, 0 < m ∧ a * score p w m ≤ 1 := by
  obtain ⟨s, hs, hf⟩ := exists_contraction hp w
  have ht : Tendsto (fun h : ℕ => factor p w s ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos p hw s).le (hf.trans (by norm_num))
  have hpos := mul_pos ha (score_pos p hw s)
  obtain ⟨h, hh⟩ := (ht.eventually (gt_mem_nhds (one_div_pos.mpr hpos))).exists
  exact ⟨s + h, by omega, ((div_lt_div_iff_of_pos_right hpos).mp
    ((ratio_bounds hp hw ha s h).2.trans_lt hh)).le⟩

/-- The exact bound on the observation just before the crossing. -/
theorem previous_bound (hw : 1 < w) (hp : 0 < m)
    (hat : a * score p w m ≤ 1) :
    a * score p w (m - 1) ≤ 2 * ((p (m - 1) : ℝ) + 1) / ((p (m - 1) : ℝ) + w) := by
  have he := score_succ p w (m - 1)
  rw [Nat.sub_add_cancel hp] at he
  rw [he, ← mul_assoc, factor, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hat
  rw [le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) (p (m - 1))])]
  simpa using hat

/-- Any positive multiplier is allowed if the first nonempty score
after scaling exceeds one. -/
theorem existsUnique_scaled (hp : StrictMono p) (hw : 1 < w) (ha : 0 < a)
    (hfirst : 1 < a * score p w 1) :
    ∃! m : ℕ, IsCrossing (fun i => a * score p w i) m := by
  classical
  have hex := exists_below hp hw ha
  let m := Nat.find hex
  have hm : 0 < m ∧ a * score p w m ≤ 1 := Nat.find_spec hex
  have hb : ∀ i : ℕ, 0 < i → i < m → 1 < a * score p w i := by
    intro i hi him
    exact lt_of_not_ge fun h => Nat.find_min hex him ⟨hi, h⟩
  have hne : m ≠ 1 := fun e => hfirst.not_ge (e ▸ hm.2)
  have hm2 : 2 ≤ m := by omega
  have hprev := hb (m - 1) (by omega) (by omega)
  have he := score_succ p w (m - 1)
  rw [Nat.sub_add_cancel hm.1] at he
  have hdec : factor p w (m - 1) < a * score p w m := by
    rw [he, ← mul_assoc]
    exact lt_mul_of_one_lt_left (factor_pos p hw _) hprev
  have htwo : a * score p w (m - 1) < 2 := by
    have h := mul_lt_mul_of_pos_left (half_lt_factor p hw (m - 1))
      (mul_pos ha (score_pos p hw (m - 1)))
    rw [mul_assoc _ _ (factor p w (m - 1)), ← he] at h
    linarith [hm.2]
  have hafter : ∀ i : ℕ, m < i → a * score p w i < 1 := by
    intro i hi
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hi.le
    have hf := ((factor_strictAnti hp hw) (show m-1 < m by omega)).trans
      (hdec.trans_le hm.2)
    have hr := (ratio_bounds hp hw ha m h).2.trans_lt
      (pow_lt_one₀ (factor_pos p hw _).le hf (by omega))
    exact ((div_lt_one (mul_pos ha (score_pos p hw m))).mp hr).trans_le hm.2
  refine ⟨m, ⟨hm2, hb, htwo, (half_lt_factor p hw _).trans hdec, hm.2, hafter⟩, ?_⟩
  intro i hi
  rcases lt_trichotomy i m with h | h | h
  · exact False.elim ((hb i (by have := hi.two_le; omega) h).not_ge hi.upper)
  · exact h
  · exact False.elim ((hi.before m hm.1 h).not_ge hm.2)

theorem half_lt_C (hr : 4 ≤ r) : 1 / 2 < C r := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hr3 : 0 < (r : ℝ) - 3 := by linarith
  have hπ : π ^ 2 < (3.15:ℝ)^2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
  unfold C
  rw [lt_div_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right hπ hr3]

/-- The two normalizations cross once for the first primes or the first
odd primes. Only strict growth and an upper bound on the first entry
are needed. -/
theorem both (hp : StrictMono p) (hp0 : p 0 ≤ 3) (hr : 5 ≤ r) :
    (∃! m : ℕ, IsCrossing (T p ((2:ℝ)^(r-1))) m) ∧
    (∃! m : ℕ, IsCrossing (D p ((2:ℝ)^(r-1)) r) m) := by
  let w := (2:ℝ)^(r-1)
  have h16 : 16 ≤ w := by
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4 ≤ r-1 by omega)
    norm_num at he
    exact he
  have hw : 1 < w := by linarith
  have hp0' : (p 0 : ℝ) ≤ 3 := by exact_mod_cast hp0
  have hfirst : 1 < score p w 1 := by
    simp only [score, prod_range_one, factor]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hC : 1 < 2 * C r := by linarith [half_lt_C (show 4 ≤ r by omega)]
  constructor
  · exact existsUnique_scaled hp hw (by norm_num : (0:ℝ) < 2)
      (one_lt_mul_of_le_of_lt (by norm_num) hfirst)
  · have he : D p w r = fun i => 2 * C r * score p w i := funext (D_eq p w r)
    change ∃! m : ℕ, IsCrossing (D p w r) m
    rw [he]
    exact existsUnique_scaled hp hw (zero_lt_one.trans hC)
      (one_lt_mul_of_le_of_lt hC.le hfirst)

end GrossCrossings.Directional.SignFiberCrossing
