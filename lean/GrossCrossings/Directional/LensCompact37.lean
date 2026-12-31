import GrossCrossings.Directional.LensSphere31
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-!
# A relative homotopy to the pole at infinity

Use homogeneous stereographic coordinates so that no division by the
cutoff function is needed on its zero set. The vector section need only
be nonzero on the prescribed sublevel set.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCompact37

open LensSphere31

variable {X G : Type*} {P : ℕ}

def a (v : X → E P) (z : X × unitInterval) : E P :=
  (z.2 : ℝ) • v z.1

def b (c : X → ℝ) (δ : ℝ) (z : X × unitInterval) : ℝ :=
  1 - (z.2 : ℝ) + (z.2 : ℝ) * max (c z.1 - δ) 0

def den (v : X → E P) (c : X → ℝ) (δ : ℝ) (z : X × unitInterval) : ℝ :=
  ‖a v z‖ ^ 2 + b c δ z ^ 2

def V (v : X → E P) (c : X → ℝ) (δ : ℝ) (z : X × unitInterval) : E P :=
  (2 * b c δ z / den v c δ z) • a v z

def H (v : X → E P) (c : X → ℝ) (δ : ℝ) (z : X × unitInterval) : ℝ :=
  (b c δ z ^ 2 - ‖a v z‖ ^ 2) / den v c δ z

variable {v : X → E P} {c : X → ℝ} {δ : ℝ}

theorem den_pos (hne : ∀ x, c x ≤ δ → v x ≠ 0) (z : X × unitInterval) :
    0 < den v c δ z := by
  rcases lt_or_eq_of_le z.2.property.2 with ht | ht
  · have hb : 0 < b c δ z :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (mul_nonneg z.2.property.1 (le_max_right _ _))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb _)
  · rcases le_or_gt (c z.1) δ with h | h
    · have ha : 0 < ‖a v z‖ := by
        rw [a, ht, one_smul]
        exact norm_pos_iff.mpr (hne _ h)
      exact add_pos_of_pos_of_nonneg (pow_pos ha _) (sq_nonneg _)
    · have hb : 0 < b c δ z := by
        rw [b, ht, sub_self, zero_add, one_mul]
        exact lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ _)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb _)

/-- These are coordinates on the Euclidean unit sphere in `E P ⊕ ℝ`. -/
theorem unit (hne : ∀ x, c x ≤ δ → v x ≠ 0) (z : X × unitInterval) :
    ‖V v c δ z‖ ^ 2 + H v c δ z ^ 2 = 1 := by
  rw [V, H, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, div_pow,
    div_mul_eq_mul_div, ← add_div]
  apply (div_eq_iff (pow_ne_zero 2 (den_pos hne z).ne')).mpr
  unfold den
  ring

@[simp] theorem V_zero (v : X → E P) (c : X → ℝ) (δ : ℝ) (x : X) :
    V v c δ (x, 0) = 0 := by simp [V, a]

@[simp] theorem H_zero (v : X → E P) (c : X → ℝ) (δ : ℝ) (x : X) :
    H v c δ (x, 0) = 1 := by simp [H, den, a, b]

theorem V_one (v : X → E P) {x : X} (hx : c x ≤ δ) :
    V v c δ (x, 1) = 0 := by
  simp [V, b, max_eq_right (sub_nonpos.mpr hx)]

theorem H_one (hne : ∀ x, c x ≤ δ → v x ≠ 0) {x : X} (hx : c x ≤ δ) :
    H v c δ (x, 1) = -1 := by
  have hn : ‖v x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hne x hx))
  simp [H, den, b, a, max_eq_right (sub_nonpos.mpr hx), hn]

/-- The parameters may transform by any family of norm-one complex scalars. -/
theorem equivariant (act : G → X → X) (χ : G → ℂ) (hχ : ∀ g, ‖χ g‖ = 1)
    (he : ∀ g x, v (act g x) = χ g • v x) (hi : ∀ g x, c (act g x) = c x)
    (g : G) (x : X) (s : unitInterval) :
    V v c δ (act g x, s) = χ g • V v c δ (x, s) ∧
    H v c δ (act g x, s) = H v c δ (x, s) := by
  have ha : a v (act g x, s) = χ g • a v (x, s) := by
    simp only [a, he, smul_comm (s : ℝ) (χ g)]
  have hb : b c δ (act g x, s) = b c δ (x, s) := by simp only [b, hi]
  simp only [V, H, den, ha, hb, norm_smul, hχ, one_mul, and_true]
  exact smul_comm _ _ _

variable [TopologicalSpace X]

theorem continuous (hv : Continuous v) (hc : Continuous c)
    (hne : ∀ x, c x ≤ δ → v x ≠ 0) : Continuous (V v c δ) ∧ Continuous (H v c δ) := by
  have hs : Continuous (fun z : X × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous (a v) := hs.smul (hv.comp continuous_fst)
  have hb : Continuous (b c δ) := (continuous_const.sub hs).add
    (hs.mul (((hc.comp continuous_fst).sub continuous_const).max continuous_const))
  have hd : Continuous (den v c δ) := (ha.norm.pow 2).add (hb.pow 2)
  have h : ∀ z, den v c δ z ≠ 0 := fun z => (den_pos hne z).ne'
  exact ⟨((continuous_const.mul hb).div hd h).smul ha,
    ((hb.pow 2).sub (ha.norm.pow 2)).div hd h⟩

/-- A pole homotopy whose time-one endpoint is prescribed on the sublevel set. -/
theorem homotopy (act : G → X → X) (χ : G → ℂ) (hχ : ∀ g, ‖χ g‖ = 1)
    (v : X → E P) (c : X → ℝ) (δ : ℝ) (hv : Continuous v) (hc : Continuous c)
    (he : ∀ g x, v (act g x) = χ g • v x) (hi : ∀ g x, c (act g x) = c x)
    (hne : ∀ x, c x ≤ δ → v x ≠ 0) :
    ∃ (W : X × unitInterval → E P) (h : X × unitInterval → ℝ),
      Continuous W ∧ Continuous h ∧
      (∀ g x s, W (act g x, s) = χ g • W (x, s)) ∧
      (∀ g x s, h (act g x, s) = h (x, s)) ∧
      (∀ x, h (x, 0) = 1) ∧ (∀ x, c x ≤ δ → h (x, 1) = -1) ∧
      ∀ z, ‖W z‖ ^ 2 + h z ^ 2 = 1 := by
  obtain ⟨hV, hH⟩ := continuous hv hc hne
  have ht := equivariant (δ := δ) act χ hχ he hi
  exact ⟨V v c δ, H v c δ, hV, hH, fun g x s => (ht g x s).1,
    fun g x s => (ht g x s).2, H_zero v c δ, fun _ h => H_one hne h, unit hne⟩

#print axioms homotopy
#print axioms V_zero
#print axioms V_one

end GrossCrossings.Directional.LensCompact37
