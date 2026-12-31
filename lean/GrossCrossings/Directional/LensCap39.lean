import GrossCrossings.Directional.LensSphere31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cap map on the sphere of a complex representation plus a real line

The part at height at most `a` collapses to the south pole. The remaining
heights are rescaled affinely, keeping the direction of the vector.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCap39

open LensSphere31

variable {n : ℕ} {a : ℝ}

private def factor (a h : ℝ) : ℝ :=
  2 / (1 - a) * Real.sqrt (max (h - a) 0 / (1 + max h 0))

/-- The formula is defined on the entire ambient product. -/
def cap (a : ℝ) (z : E n × ℝ) : E n × ℝ :=
  (factor a z.2 • z.1, 2 * max (z.2 - a) 0 / (1 - a) - 1)

theorem continuous_cap (n : ℕ) (a : ℝ) : Continuous (cap (n := n) a) := by
  have hm : Continuous (fun z : E n × ℝ => max (z.2 - a) 0) :=
    (continuous_snd.sub continuous_const).max continuous_const
  have hd : Continuous (fun z : E n × ℝ => 1 + max z.2 0) :=
    continuous_const.add (continuous_snd.max continuous_const)
  have hp (z : E n × ℝ) : 0 < 1 + max z.2 0 :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)
  have hf : Continuous (fun z : E n × ℝ => factor a z.2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (hm.div hd (fun z => (hp z).ne')))
  exact (hf.smul continuous_fst).prodMk
    (((continuous_const.mul hm).div_const _).sub continuous_const)

theorem equiv (a : ℝ) (c : ℂ) (z : E n × ℝ) :
    cap a (c • z.1, z.2) = (c • (cap a z).1, (cap a z).2) :=
  Prod.ext (smul_comm (factor a z.2) c z.1) rfl

theorem south (z : E n × ℝ) (hz : z.2 ≤ a) : cap a z = (0, -1) := by
  simp [cap, factor, max_eq_right (sub_nonpos.mpr hz)]

theorem north (n : ℕ) (ha : a < 1) : cap a ((0 : E n), 1) = (0, 1) := by
  have hp := sub_pos.mpr ha
  simp only [cap, smul_zero, max_eq_left hp.le, mul_div_cancel_right₀ _ hp.ne']
  norm_num

/-- The restriction to the unit sphere again takes values on that sphere. -/
theorem sphere (ha : 0 < a) (ha' : a < 1) (z : E n × ℝ)
    (hz : ‖z.1‖ ^ 2 + z.2 ^ 2 = 1) :
    ‖(cap a z).1‖ ^ 2 + (cap a z).2 ^ 2 = 1 := by
  rcases le_or_gt z.2 a with h | h
  · rw [south z h]
    simp
  have hd : 0 < 1 + z.2 := add_pos zero_lt_one (ha.trans h)
  have hr := sub_pos.mpr h
  have hp := sub_pos.mpr ha'
  have hv : ‖z.1‖ ^ 2 = 1 - z.2 ^ 2 := by linarith
  simp only [cap, factor, max_eq_left hr.le, max_eq_left (ha.trans h).le]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    Real.sq_sqrt (div_nonneg hr.le hd.le), hv]
  field_simp
  ring

/-- The cap and the identity never take antipodal values at the same input. -/
theorem ne_neg (ha : 0 < a) (ha' : a < 1) (z : E n × ℝ)
    (hz : ‖z.1‖ ^ 2 + z.2 ^ 2 = 1) : cap a z ≠ -z := by
  intro he
  rcases le_or_gt z.2 a with h | h
  · rw [south z h] at he
    have hs : (-1 : ℝ) = -z.2 := congrArg Prod.snd he
    linarith
  by_cases hv : z.1 = 0
  · rw [hv, norm_zero] at hz
    have htop : z.2 = 1 := by nlinarith [ha.trans h]
    have ht : z = (0, 1) := Prod.ext hv htop
    rw [ht, north n ha'] at he
    have hs : (1 : ℝ) = -1 := congrArg Prod.snd he
    linarith
  have hsm : factor a z.2 • z.1 = -z.1 := congrArg Prod.fst he
  have hm : factor a z.2 = -1 :=
    smul_left_injective ℝ hv (hsm.trans (neg_one_smul ℝ z.1).symm)
  have hn : 0 ≤ factor a z.2 :=
    mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)) (Real.sqrt_nonneg _)
  linarith

#print axioms continuous_cap
#print axioms equiv
#print axioms south
#print axioms north
#print axioms sphere
#print axioms ne_neg

end GrossCrossings.Directional.LensCap39
