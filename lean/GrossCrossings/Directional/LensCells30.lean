import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contractible carriers for the order-three action on the three-sphere

The carriers need not be cells of a CW structure. At the two even steps
we impose two closed half-space conditions on one complex coordinate.
The next step retains just the first one, so it also contains a translate.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCells30

abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev S := ↥(Metric.sphere (0 : E) 1)

theorem unit_norm (x : S) : ‖x.val‖ = 1 := by
  simp

theorem norm_root (w : ℂ) (hw : w ^ 3 = 1) : ‖w‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← norm_pow, hw, norm_one, one_pow]

/-- Scalar rotation on the unit three-sphere. -/
def g (w : ℂ) (hw : w ^ 3 = 1) (x : S) : S :=
  ⟨w • x.val, by simp [norm_smul, norm_root w hw]⟩

private def height (w : ℂ) (j : Fin 2) (x : E) : ℝ := -(w * x j).re

private def cone (w : ℂ) (j : Fin 2) (b : Prop) (x : E) : Prop :=
  (j = 0 → x 1 = 0) ∧ 0 ≤ height w j x ∧ (b → 0 ≤ height (w ^ 2) j x)

private def cap (w : ℂ) (j : Fin 2) (b : Prop) : Set S :=
  {x | cone w j b x.val}

/-- Four carriers indexed by 0 through 3. -/
def D (w : ℂ) (i : ℕ) : Set S :=
  cap w (if i < 2 then 0 else 1) (i % 2 = 0)

private theorem sq_re (w : ℂ) (hw : w ^ 3 = 1) (hr : w.re = -1/2) :
    (w ^ 2).re = -1/2 := by
  have h : w - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, Complex.one_re] at hr
    norm_num at hr
  have he : w ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by
      linear_combination hw)).resolve_left h
  have h' := congrArg Complex.re he
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
  linarith

private def pole (j : Fin 2) : S :=
  ⟨EuclideanSpace.single j 1, by simp⟩

private theorem pole_height (w : ℂ) (hr : w.re = -1/2) (j : Fin 2) :
    0 < height w j (pole j).val := by
  norm_num [height, pole, hr]

private theorem pole_cone (w : ℂ) (hw : w ^ 3 = 1) (hr : w.re = -1/2)
    (j : Fin 2) (b : Prop) : cone w j b (pole j).val := by
  refine ⟨?_, (pole_height w hr j).le, fun _ => (pole_height _ (sq_re w hw hr) j).le⟩
  rintro rfl
  simp [pole]

private theorem ht_smul (w : ℂ) (j : Fin 2) (a : ℝ) (x : E) :
    height w j (a • x) = a * height w j x := by
  simp [height, Complex.mul_re]
  ring

private theorem ht_add (w : ℂ) (j : Fin 2) (x y : E) :
    height w j (x + y) = height w j x + height w j y := by
  simp [height, mul_add, add_comm]

private theorem cone_smul {w : ℂ} {j : Fin 2} {b : Prop} {x : E}
    {a : ℝ} (ha : 0 ≤ a) (hx : cone w j b x) : cone w j b (a • x) := by
  refine ⟨fun hj => by simp [hx.1 hj], ?_, fun hb => ?_⟩
  · rw [ht_smul]
    exact mul_nonneg ha hx.2.1
  · rw [ht_smul]
    exact mul_nonneg ha (hx.2.2 hb)

private theorem cone_add {w : ℂ} {j : Fin 2} {b : Prop} {x y : E}
    (hx : cone w j b x) (hy : cone w j b y) : cone w j b (x + y) := by
  refine ⟨fun hj => by simp [hx.1 hj, hy.1 hj], ?_, fun hb => ?_⟩
  · rw [ht_add]
    exact add_nonneg hx.2.1 hy.2.1
  · rw [ht_add]
    exact add_nonneg (hx.2.2 hb) (hy.2.2 hb)

private theorem cap_compact (w : ℂ) (j : Fin 2) (b : Prop) :
    IsCompact (cap w j b) := by
  have hm (z : ℂ) : IsClosed {x : S | 0 ≤ height z j x.val} := by
    apply isClosed_le continuous_const
    unfold height
    fun_prop
  have hc : IsClosed {x : S | j = 0 → x.val 1 = 0} := by
    by_cases hj : j = 0
    · simp only [hj, forall_const]
      exact isClosed_eq (by fun_prop) continuous_const
    · simp [hj]
  have hb : IsClosed {x : S | b → 0 ≤ height (w ^ 2) j x.val} := by
    by_cases h : b
    · simpa only [h, forall_const] using hm (w ^ 2)
    · simp [h]
  exact (hc.inter ((hm w).inter hb)).isCompact

private theorem cap_contractible (w : ℂ) (hw : w ^ 3 = 1) (hr : w.re = -1/2)
    (j : Fin 2) (b : Prop) : ContractibleSpace ↥(cap w j b) := by
  let p : ↥(cap w j b) := ⟨pole j, pole_cone w hw hr j b⟩
  let v : unitInterval × ↥(cap w j b) → E :=
    fun z => (1 - z.1.val) • z.2.val.val + z.1.val • p.val.val
  have hv : Continuous v := by
    unfold v
    fun_prop
  have hn (z) : v z ≠ 0 := by
    rcases eq_or_lt_of_le z.1.property.1 with h | h
    · have hz := unit_norm z.2.val
      simpa [v, ← h] using (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))
    · have hp : 0 < height w j (v z) := by
        unfold v
        rw [ht_add, ht_smul, ht_smul]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr z.1.property.2) z.2.property.2.1)
          (mul_pos h (pole_height w hr j))
      intro he
      simp [he, height] at hp
  let F : unitInterval × ↥(cap w j b) → ↥(cap w j b) :=
    fun z => ⟨⟨‖v z‖⁻¹ • v z, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn z))]⟩,
      cone_smul (inv_nonneg.mpr (norm_nonneg _))
        (cone_add (cone_smul (sub_nonneg.mpr z.1.property.2) z.2.property)
          (cone_smul z.1.property.1 p.property))⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨p, ⟨⟨⟨F, ?_⟩, ?_, ?_⟩⟩⟩
  · exact ((hv.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul hv).subtype_mk _
      |>.subtype_mk _
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [F, v]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [F, v]

private theorem step (w : ℂ) (hw : w ^ 3 = 1) (j : Fin 2)
    (x : S) (hx : cone w j True x.val) :
    cone w j False x.val ∧ cone w j False (g w hw x).val := by
  refine ⟨⟨hx.1, hx.2.1, False.elim⟩, fun hj => by simp [g, hx.1 hj], ?_, False.elim⟩
  simpa [height, g, pow_two, mul_assoc] using hx.2.2 trivial

/-- The compact contractible carriers and their translate inclusions. -/
theorem cells (w : ℂ) (hw : w ^ 3 = 1) (hr : w.re = -1/2) :
    (D w 0).Nonempty ∧
    (∀ i : ℕ, i < 3 → ∀ x ∈ D w i,
      x ∈ D w (i+1) ∧ g w hw x ∈ D w (i+1) ∧
        (Odd i → g w hw (g w hw x) ∈ D w (i+1))) ∧
    (∀ i : ℕ, i ≤ 3 → IsCompact (D w i) ∧ ContractibleSpace ↥(D w i)) := by
  refine ⟨⟨pole 0, pole_cone w hw hr 0 _⟩, ?_, fun _ _ =>
    ⟨cap_compact _ _ _, cap_contractible w hw hr _ _⟩⟩
  intro i hi x hx
  interval_cases i
  · have hs := step w hw 0 x (by simpa [D, cap] using hx)
    simpa [D, cap] using hs
  · have h : x.val 1 = 0 := hx.1 rfl
    simp [D, cap, cone, height, g, h]
  · have hs := step w hw 1 x (by simpa [D, cap] using hx)
    simpa [D, cap] using hs

end GrossCrossings.Directional.LensCells30
