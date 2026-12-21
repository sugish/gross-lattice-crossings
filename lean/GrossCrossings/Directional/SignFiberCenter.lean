import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first downward crossing of the finite prime product

The first entry of the sequence is `p 0`. Strict growth in the natural
numbers suffices, so the result applies in particular to the odd primes.
The empty product equals one and is excluded from the crossing test.
-/

namespace GrossCrossings.Directional.SignFiberCenter

open Finset Filter Topology

noncomputable def factor (p : ℕ → ℕ) (w : ℝ) (i : ℕ) : ℝ :=
  ((p i : ℝ) + w) / (2 * ((p i : ℝ) + 1))

noncomputable def score (p : ℕ → ℕ) (w : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, factor p w i

variable {p : ℕ → ℕ} {w : ℝ}

theorem half_lt_factor (p : ℕ → ℕ) (hw : 1 < w) (i : ℕ) :
    1 / 2 < factor p w i := by
  unfold factor
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem factor_pos (p : ℕ → ℕ) (hw : 1 < w) (i : ℕ) : 0 < factor p w i :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_factor p hw i)

theorem factor_strictAnti (hp : StrictMono p) (hw : 1 < w) :
    StrictAnti (factor p w) := by
  intro i j hij
  have h : (p i : ℝ) < p j := by exact_mod_cast hp hij
  unfold factor
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hw)]

theorem score_pos (p : ℕ → ℕ) (hw : 1 < w) (m : ℕ) : 0 < score p w m :=
  prod_pos fun i _ => factor_pos p hw i

theorem score_succ (p : ℕ → ℕ) (w : ℝ) (m : ℕ) :
    score p w (m + 1) = score p w m * factor p w m :=
  prod_range_succ _ _

theorem score_ratio (p : ℕ → ℕ) (hw : 1 < w) (s h : ℕ) :
    score p w (s + h) / score p w s = ∏ i ∈ range h, factor p w (s + i) := by
  rw [div_eq_iff (score_pos p hw s).ne', mul_comm]
  exact prod_range_add _ _ _

/-- Two-sided bounds on the score ratio across any block, including blocks
ending or beginning at the first crossing. -/
theorem ratio_bounds (hp : StrictMono p) (hw : 1 < w) (s h : ℕ) :
    factor p w (s + h - 1) ^ h ≤ score p w (s + h) / score p w s ∧
    score p w (s + h) / score p w s ≤ factor p w s ^ h := by
  rw [score_ratio p hw]
  have ha := (factor_strictAnti hp hw).antitone
  constructor
  · calc
      _ = ∏ _i ∈ range h, factor p w (s + h - 1) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod (fun _ _ => (factor_pos p hw _).le) fun i hi => by
        have := mem_range.mp hi
        exact ha (by omega)
  · calc
      _ ≤ ∏ _i ∈ range h, factor p w s :=
        prod_le_prod (fun _ _ => (factor_pos p hw _).le) fun i _ => ha (Nat.le_add_right s i)
      _ = _ := by rw [prod_const, card_range]

/-- Every strictly increasing sequence eventually gives a uniformly
contracting factor. -/
theorem exists_contraction (hp : StrictMono p) (w : ℝ) :
    ∃ s : ℕ, 0 < s ∧ factor p w s < 3 / 4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * w)
  have h : (n : ℝ) ≤ p (n + 1) := by
    exact_mod_cast (Nat.le_succ n).trans (hp.id_le (n + 1))
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  unfold factor
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem exists_below (hp : StrictMono p) (hw : 1 < w) :
    ∃ m : ℕ, 0 < m ∧ score p w m ≤ 1 := by
  obtain ⟨s, hs, hf⟩ := exists_contraction hp w
  have ht : Tendsto (fun h : ℕ => factor p w s ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos p hw s).le (hf.trans (by norm_num))
  obtain ⟨h, hh⟩ := (ht.eventually
    (gt_mem_nhds (one_div_pos.mpr (score_pos p hw s)))).exists
  refine ⟨s + h, by omega, ?_⟩
  exact ((div_lt_div_iff_of_pos_right (score_pos p hw s)).mp
    ((ratio_bounds hp hw s h).2.trans_lt hh)).le

/-- The first nonempty product at most one, with strict inequalities
on both sides and a strict lower bound at the crossing. -/
structure IsCenter (p : ℕ → ℕ) (w : ℝ) (m : ℕ) : Prop where
  two_le : 2 ≤ m
  before : ∀ i : ℕ, 0 < i → i < m → 1 < score p w i
  lower : 1 / 2 < score p w m
  upper : score p w m ≤ 1
  after : ∀ i : ℕ, m < i → score p w i < 1

private theorem previous_step {m : ℕ} (hm : 0 < m) (hw : 1 < w)
    (hprev : 1 < score p w (m - 1)) (hat : score p w m ≤ 1) :
    factor p w (m - 1) < score p w m ∧ factor p w (m - 1) < 1 := by
  have h : score p w m = score p w (m - 1) * factor p w (m - 1) := by
    simpa only [Nat.sub_add_cancel hm] using score_succ p w (m - 1)
  have hlt : factor p w (m - 1) < score p w m := by
    rw [h]
    exact lt_mul_of_one_lt_left (factor_pos p hw _) hprev
  exact ⟨hlt, hlt.trans_le hat⟩

theorem existsUnique_center (hp : StrictMono p) (hw : (p 0 : ℝ) + 2 < w) :
    ∃! m : ℕ, IsCenter p w m := by
  classical
  have hw' : 1 < w := by linarith [Nat.cast_nonneg (α := ℝ) (p 0)]
  have hex := exists_below hp hw'
  let m := Nat.find hex
  have hm : 0 < m ∧ score p w m ≤ 1 := Nat.find_spec hex
  have hbefore : ∀ i : ℕ, 0 < i → i < m → 1 < score p w i := by
    intro i hi him
    exact lt_of_not_ge fun h => Nat.find_min hex him ⟨hi, h⟩
  have hfirst : 1 < score p w 1 := by
    simp only [score, prod_range_one, factor]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hne : m ≠ 1 := fun e => hfirst.not_ge (e ▸ hm.2)
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hstep, hdec⟩ := previous_step hm.1 hw' (hbefore (m-1) (by omega) (by omega)) hm.2
  have hafter : ∀ i : ℕ, m < i → score p w i < 1 := by
    intro i hi
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hi.le
    have hf : factor p w m < 1 :=
      ((factor_strictAnti hp hw') (show m-1 < m by omega)).trans hdec
    have hr := (ratio_bounds hp hw' m h).2.trans_lt
      (pow_lt_one₀ (factor_pos p hw' _).le hf (by omega))
    exact ((div_lt_one (score_pos p hw' m)).mp hr).trans_le hm.2
  refine ⟨m, ⟨hm2, hbefore, (half_lt_factor p hw' _).trans hstep, hm.2, hafter⟩, ?_⟩
  intro i hi
  rcases lt_trichotomy i m with h | h | h
  · exact False.elim ((hbefore i (by have := hi.two_le; omega) h).not_ge hi.upper)
  · exact h
  · exact False.elim ((hi.before m hm.1 h).not_ge hm.2)

/-- At the crossing the previous score lies strictly between one and two,
and the last factor lies strictly between one half and the new score. -/
theorem IsCenter.transition {m : ℕ} (hc : IsCenter p w m) (hw : 1 < w) :
    1 < score p w (m - 1) ∧ score p w (m - 1) < 2 ∧
    1 / 2 < factor p w (m - 1) ∧ factor p w (m - 1) < score p w m ∧
    w < (p (m - 1) : ℝ) + 2 := by
  have hm := hc.two_le
  have hp := hc.before (m - 1) (by omega) (by omega)
  have hstep := previous_step (by omega : 0 < m) hw hp hc.upper
  have hhalf := half_lt_factor p hw (m - 1)
  refine ⟨hp, ?_, hhalf, hstep.1, ?_⟩
  · have h := mul_lt_mul_of_pos_left hhalf (score_pos p hw (m - 1))
    have he := score_succ p w (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at he
    linarith [hc.upper]
  · have h := hstep.2
    unfold factor at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith

/-- The left ratio is strictly greater than one for all earlier nonempty
products, even if the endpoint estimate in `left_bounds` is weaker. -/
theorem IsCenter.ratio_left {m : ℕ} (hc : IsCenter p w m)
    (hw : 1 < w) {h : ℕ} (hh : h < m) (hpos : 0 < h) :
    1 < score p w (m - h) / score p w m := by
  exact (one_lt_div (score_pos p hw m)).mpr
    (hc.upper.trans_lt (hc.before (m - h) (by omega) (by omega)))

/-- Quantitative bounds on the left, allowing the empty product. -/
theorem left_bounds (hp : StrictMono p) (hw : 1 < w) {m h : ℕ} (hh : h ≤ m) :
    (1 / factor p w (m - h)) ^ h ≤ score p w (m - h) / score p w m ∧
    score p w (m - h) / score p w m ≤ (1 / factor p w (m - 1)) ^ h := by
  have hb := ratio_bounds hp hw (m - h) h
  rw [Nat.sub_add_cancel hh] at hb
  have hz := div_pos (score_pos p hw m) (score_pos p hw (m - h))
  simp only [one_div, inv_pow]
  rw [← inv_div]
  exact ⟨(inv_le_inv₀ (pow_pos (factor_pos p hw _) h) hz).mpr hb.2,
    (inv_le_inv₀ hz (pow_pos (factor_pos p hw _) h)).mpr hb.1⟩

/-- To the right, the last crossing factor gives a strict geometric upper
bound. The strict lower bound does not depend on the sequence. -/
theorem IsCenter.ratio_right {m : ℕ} (hc : IsCenter p w m) (hp : StrictMono p)
    (hw : 1 < w) {h : ℕ} (hh : 0 < h) :
    (1 / 2 : ℝ) ^ h < score p w (m + h) / score p w m ∧
    score p w (m + h) / score p w m < factor p w (m - 1) ^ h ∧
    factor p w (m - 1) ^ h < 1 := by
  have hb := ratio_bounds hp hw m h
  have hm := hc.two_le
  have hd := (factor_strictAnti hp hw) (show m - 1 < m by omega)
  have hf := (hc.transition hw).2.2.2.1.trans_le hc.upper
  exact ⟨(pow_lt_pow_left₀ (half_lt_factor p hw _) (by norm_num) hh.ne').trans_le hb.1,
    hb.2.trans_lt (pow_lt_pow_left₀ hd (factor_pos p hw _).le hh.ne'),
    pow_lt_one₀ (factor_pos p hw _).le hf hh.ne'⟩

end GrossCrossings.Directional.SignFiberCenter
