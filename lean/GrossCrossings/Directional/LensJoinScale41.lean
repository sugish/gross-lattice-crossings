import GrossCrossings.Directional.LensJoinClosed41

/-! # A scalar cutoff for a nonvanishing map on a join sublevel

A positive strict lower bound on the compact sublevel suffices for the
cutoff to vanish there. Continuity in the ambient space gives an open
neighborhood on which the same cutoff vanishes.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinScale41

open LensSphere31 LensJoinModel41

variable {k : ℕ} {ε : ℝ} {v : E k}

def scale (ε : ℝ) (v : E k) : ℝ := max 0 (ε - ‖v‖)

theorem continuous_scale (ε : ℝ) : Continuous (scale (k := k) ε) :=
  continuous_const.max (continuous_const.sub continuous_id.norm)

theorem scale_nonneg (ε : ℝ) (v : E k) : 0 ≤ scale ε v := le_max_left _ _

theorem scale_smul (ε : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (v : E k) :
    scale ε (u • v) = scale ε v := by
  rw [scale, scale, norm_smul, hu, one_mul]

theorem scale_equiv {p : ℕ} [NeZero p] (ε : ℝ) (u : C p) (v : E k) :
    scale ε ((u.val : ℂ) • v) = scale ε v :=
  scale_smul ε (norm_scalar u) v

theorem scale_eq_zero_iff : scale ε v = 0 ↔ ε ≤ ‖v‖ := by
  rw [scale, max_eq_left_iff, sub_nonpos]

theorem ne_zero (hε : 0 < ε) (hv : scale ε v = 0) : v ≠ 0 :=
  norm_pos_iff.mp (hε.trans_le (scale_eq_zero_iff.mp hv))

section Compact

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The empty set admits any positive bound. -/
theorem compact_bound (hA : IsCompact A) (c : X → E k) (hc : ContinuousOn c A)
    (h : ∀ x ∈ A, c x ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ε < ‖c x‖ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hA.exists_isMinOn hne hc.norm
  have hp := norm_pos_iff.mpr (h x hx)
  exact ⟨‖c x‖ / 2, half_pos hp, fun y hy => (half_lt_self hp).trans_le (hmin hy)⟩

theorem vanish_near (c : X → E k) (hc : Continuous c)
    (h : ∀ x ∈ A, ε < ‖c x‖) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ ∀ x ∈ U, scale ε (c x) = 0 :=
  ⟨{x | ε < ‖c x‖}, isOpen_lt continuous_const hc.norm, fun x hx => h x hx,
    fun _ hx => scale_eq_zero_iff.mpr (le_of_lt hx)⟩

theorem eventually_zero {c : X → E k} {x : X} (hc : ContinuousAt c x)
    (h : ε < ‖c x‖) : ∀ᶠ y in nhds x, scale ε (c y) = 0 :=
  (continuousAt_const.eventually_lt hc.norm h).mono fun _ hy =>
    scale_eq_zero_iff.mpr hy.le

end Compact

variable {p N m : ℕ} [NeZero p] [Fintype (C p)]

theorem exists_bound (c : Pair p N → E k) (hc : ContinuousOn c (lowSet p N m))
    (h : ∀ x ∈ lowSet p N m, c x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ lowSet p N m, ε < ‖c x‖ :=
  compact_bound (LensJoinClosed41.isCompact_lowSet p N m) c hc h

theorem exists_scale (c : Pair p N → E k) (hc : Continuous c)
    (h : ∀ x ∈ lowSet p N m, c x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ lowSet p N m, ε < ‖c x‖) ∧
      ∃ U : Set (Pair p N), IsOpen U ∧ lowSet p N m ⊆ U ∧ ∀ x ∈ U, scale ε (c x) = 0 := by
  obtain ⟨ε, hε, hb⟩ := exists_bound c hc.continuousOn h
  exact ⟨ε, hε, hb, vanish_near c hc hb⟩

#print axioms continuous_scale
#print axioms scale_smul
#print axioms ne_zero
#print axioms exists_bound
#print axioms exists_scale
#print axioms eventually_zero

end GrossCrossings.Directional.LensJoinScale41
