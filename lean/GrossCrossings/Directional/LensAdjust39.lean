import GrossCrossings.Directional.LensNormalize39

/-! # Small changes to the complex part of a section

Keep the height coordinate and project radially after changing the complex
coordinate by less than one half. This also works in continuous families.
-/

noncomputable section
namespace GrossCrossings.Directional.LensAdjust39

open LensSphere31 LensPoleClass38 LensNormalize39

variable {n : ℕ}

theorem pair_ne_zero {z : E n × ℝ} {v : E n} (hz : normSq z = 1)
    (hc : dist v z.1 < 1 / 2) : (v, z.2) ≠ 0 := by
  intro h
  have hv : v = 0 := congrArg Prod.fst h
  have ht : z.2 = 0 := congrArg Prod.snd h
  rw [hv, dist_zero_left] at hc
  rw [normSq, ht] at hz
  nlinarith [norm_nonneg z.1]

theorem ne_neg {z : E n × ℝ} {v : E n} (hz : normSq z = 1)
    (hc : dist v z.1 < 1 / 2) : normalize (v, z.2) ≠ -z := by
  intro h
  let r := Real.sqrt (normSq (v, z.2))
  have hr : 0 < r := Real.sqrt_pos.2 (normSq_pos (pair_ne_zero hz hc))
  have hraw : (v, z.2) = r • (-z) := by
    rw [← h]
    exact (smul_inv_smul₀ hr.ne' (v, z.2)).symm
  have hv : v = -(r • z.1) := by
    simpa only [Prod.smul_fst, Prod.fst_neg, smul_neg] using congrArg Prod.fst hraw
  have ht : z.2 = -(r * z.2) := by
    simpa only [Prod.smul_snd, Prod.snd_neg, smul_eq_mul, mul_neg] using congrArg Prod.snd hraw
  have ht0 : z.2 = 0 :=
    (mul_eq_zero.mp (show (1 + r) * z.2 = 0 by linarith)).resolve_left (by linarith)
  rw [normSq, ht0] at hz
  have hunit : ‖z.1‖ = 1 := by nlinarith [norm_nonneg z.1]
  have hd : z.1 - v = (1 + r) • z.1 := by
    rw [hv, sub_neg_eq_add, add_smul, one_smul]
  rw [dist_comm, dist_eq_norm_sub, hd, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 + r by linarith), hunit] at hc
  linarith

theorem north_condition {z : E n × ℝ} {v : E n} (hz : normSq z = 1)
    (hc : dist v z.1 < 1 / 2) (h : (normalize (v, z.2)).2 = 1) :
    v = 0 ∧ 1 / 2 ≤ z.2 := by
  let r := Real.sqrt (normSq (v, z.2))
  have hn := normSq_pos (pair_ne_zero hz hc)
  have hr : 0 < r := Real.sqrt_pos.2 hn
  change r⁻¹ * z.2 = 1 at h
  have ht : z.2 = r := calc
    z.2 = (r * r⁻¹) * z.2 := by rw [mul_inv_cancel₀ hr.ne', one_mul]
    _ = r := by rw [mul_assoc, h, mul_one]
  have hr2 : r ^ 2 = ‖v‖ ^ 2 + z.2 ^ 2 := Real.sq_sqrt hn.le
  have hv : v = 0 := norm_eq_zero.mp (by rw [ht] at hr2; nlinarith)
  refine ⟨hv, ?_⟩
  rw [hv, dist_zero_left] at hc
  rw [normSq] at hz
  nlinarith [norm_nonneg z.1]

variable {p q : ℕ} [NeZero p] {Z : Set (S q × S q)}

abbrev Equivariant (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (V : Z → E n) : Prop :=
  ∀ (a b : C p) x y (h : (x,y) ∈ Z), V ⟨(a • x,b • y),hs a b x y h⟩ =
    ((a⁻¹ * b).val : ℂ) • V ⟨(x,y),h⟩

variable {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
    (s : Sections p q n Z hs) (V : Z → E n) (hv : Continuous V) (he : Equivariant hs V)
    (hc : ∀ z, dist (V z) (s.val z).1 < 1 / 2)

/-- Replace the complex coordinate by V and project back to the sphere. -/
def adjust : Sections p q n Z hs := by
  let w (z : Z) := (V z, (s.val z).2)
  have hn : ∀ z, w z ≠ 0 := fun z => pair_ne_zero (s.property.1 z) (hc z)
  have hw : Continuous w := hv.prodMk s.val.continuous.snd
  refine ⟨⟨fun z => normalize (w z), continuous_normalize hw hn⟩,
    fun z => normSq_normalize (hn z), ?_⟩
  intro a b x y h
  let z : Z := ⟨(x,y),h⟩
  let z' : Z := ⟨(a • x,b • y),hs a b x y h⟩
  have hheight := congrArg Prod.snd (s.property.2 a b x y h)
  have hrot : w z' = (((a⁻¹*b).val : ℂ) • (w z).1, (w z).2) :=
    Prod.ext (he a b x y h) hheight
  exact (congrArg LensNormalize39.normalize hrot).trans (normalize_smul (a⁻¹*b) (w z))

theorem adjust_apply (z : Z) :
    (adjust s V hv he hc).val z = normalize (V z, (s.val z).2) := rfl

theorem adjust_class : ZerothHomotopy.mk (adjust s V hv he hc) = ZerothHomotopy.mk s :=
  class_eq _ _ fun z => ne_neg (s.property.1 z) (hc z)

theorem adjust_at_eq (z : Z) (h : V z = (s.val z).1) :
    (adjust s V hv he hc).val z = s.val z := by
  rw [adjust_apply, h, Prod.mk.eta]
  exact normalize_of_unit (s.property.1 z)

theorem adjust_eq (h : ∀ z, V z = (s.val z).1) : adjust s V hv he hc = s :=
  Subtype.ext (ContinuousMap.ext fun z => adjust_at_eq s V hv he hc z (h z))

theorem height_one (z : Z) (h : ((adjust s V hv he hc).val z).2 = 1) :
    V z = 0 ∧ 1 / 2 ≤ (s.val z).2 :=
  north_condition (s.property.1 z) (hc z) h

/-- The compact-open topology on sections is compatible with adjustment. -/
theorem continuous_adjust {A : Type*} [TopologicalSpace A] (hZ : IsClosed Z)
    (f : A → Sections p q n Z hs) (W : A → Z → E n)
    (hf : Continuous f) (hw : Continuous (Function.uncurry W))
    (heq : ∀ a, Equivariant hs (W a))
    (hclose : ∀ a z, dist (W a z) ((f a).val z).1 < 1 / 2) :
    Continuous (fun a => adjust (f a) (W a)
      (hw.comp (continuous_const.prodMk continuous_id)) (heq a) (hclose a)) := by
  let : LocallyCompactSpace ↥Z := hZ.locallyCompactSpace
  have hval : Continuous (fun u : A × Z => (f u.1).val u.2) :=
    (continuous_subtype_val.comp (hf.comp continuous_fst)).eval continuous_snd
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_normalize (hw.prodMk hval.snd) fun u =>
    pair_ne_zero ((f u.1).property.1 u.2) (hclose u.1 u.2)

#print axioms adjust_class
#print axioms adjust_eq
#print axioms height_one
#print axioms continuous_adjust

end GrossCrossings.Directional.LensAdjust39
