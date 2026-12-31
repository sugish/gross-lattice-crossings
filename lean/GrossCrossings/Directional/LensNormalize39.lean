import GrossCrossings.Directional.LensPoleClass38
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalization and straight line homotopies of equivariant sections

The ambient product has the product topology. We use the Euclidean sum of
squares for the equation of the sphere and for radial projection.
-/

noncomputable section
namespace GrossCrossings.Directional.LensNormalize39

open LensSphere31 LensPoleClass38

variable {n : ℕ}

def normSq (z : E n × ℝ) : ℝ := ‖z.1‖ ^ 2 + z.2 ^ 2

theorem continuous_normSq : Continuous (normSq (n := n)) :=
  (continuous_fst.norm.pow 2).add (continuous_snd.pow 2)

theorem normSq_pos {z : E n × ℝ} (hz : z ≠ 0) : 0 < normSq z := by
  unfold normSq
  by_contra! h
  apply hz
  apply Prod.ext
  · exact norm_eq_zero.mp (by nlinarith [sq_nonneg z.2])
  · change z.2 = 0
    nlinarith [sq_nonneg ‖z.1‖]

theorem normSq_smul (t : ℝ) (z : E n × ℝ) : normSq (t • z) = t ^ 2 * normSq z := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    smul_eq_mul, mul_pow, sq_abs]
  ring

@[simp] theorem normSq_neg (z : E n × ℝ) : normSq (-z) = normSq z := by
  simp [normSq]

def normalize (z : E n × ℝ) : E n × ℝ := (Real.sqrt (normSq z))⁻¹ • z

theorem normSq_normalize {z : E n × ℝ} (hz : z ≠ 0) : normSq (normalize z) = 1 := by
  have h := normSq_pos hz
  rw [normalize, normSq_smul, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem normalize_of_unit {z : E n × ℝ} (h : normSq z = 1) : normalize z = z := by
  simp [normalize, h]

theorem continuous_normalize {A : Type*} [TopologicalSpace A] {f : A → E n × ℝ}
    (hf : Continuous f) (hne : ∀ a, f a ≠ 0) : Continuous (fun a => normalize (f a)) :=
  (((continuous_normSq.comp hf).sqrt).inv₀
    (fun a => (Real.sqrt_pos.2 (normSq_pos (hne a))).ne')).smul hf

theorem normalize_smul {p : ℕ} [NeZero p] (c : C p) (z : E n × ℝ) :
    normalize ((c.val : ℂ) • z.1, z.2) = ((c.val : ℂ) • (normalize z).1, (normalize z).2) := by
  have he : normSq ((c.val : ℂ) • z.1, z.2) = normSq z := by
    simp [normSq, norm_smul, norm_scalar]
  unfold normalize
  rw [he]
  exact Prod.ext (smul_comm _ _ _) rfl

def interp (x y : E n × ℝ) (t : unitInterval) : E n × ℝ :=
  (1 - (t : ℝ)) • x + (t : ℝ) • y

@[simp] theorem interp_zero (x y : E n × ℝ) : interp x y 0 = x := by simp [interp]

@[simp] theorem interp_one (x y : E n × ℝ) : interp x y 1 = y := by simp [interp]

theorem interp_ne_zero {x y : E n × ℝ} (hx : normSq x = 1) (hy : normSq y = 1)
    (hne : x ≠ -y) (t : unitInterval) : interp x y t ≠ 0 := by
  intro h
  unfold interp at h
  have he := congrArg normSq (eq_neg_of_add_eq_zero_left h)
  rw [normSq_smul, normSq_neg, normSq_smul, hx, hy] at he
  have ht : 1 - (t : ℝ) = (t : ℝ) := by nlinarith
  rw [ht, ← smul_add] at h
  exact hne (eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left (by linarith)))

theorem interp_smul (c : ℂ) (x y : E n × ℝ) (t : unitInterval) :
    interp (c • x.1, x.2) (c • y.1, y.2) t =
      (c • (interp x y t).1, (interp x y t).2) := by
  apply Prod.ext
  · simp only [interp, Prod.fst_add, Prod.smul_fst, smul_add]
    rw [smul_comm (1 - (t : ℝ)) c, smul_comm (t : ℝ) c]
  · rfl

variable {p q : ℕ} [NeZero p] {Z : Set (S q × S q)}
    {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- Non-antipodal sections admit a path through actual equivariant sections.
Currying into the compact-open topology needs no closedness assumption. -/
theorem class_eq (f g : Sections p q n Z hs) (h : ∀ z, f.val z ≠ -(g.val z)) :
    ZerothHomotopy.mk f = ZerothHomotopy.mk g := by
  let u (w : unitInterval × Z) := interp (f.val w.2) (g.val w.2) w.1
  have hu : Continuous u := by
    have ht : Continuous (fun w : unitInterval × Z => (w.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (f.val.continuous.comp continuous_snd)).add
      (ht.smul (g.val.continuous.comp continuous_snd))
  have hn : ∀ w, u w ≠ 0 := fun w =>
    interp_ne_zero (f.property.1 w.2) (g.property.1 w.2) (h w.2) w.1
  let H : ContinuousMap (unitInterval × Z) (E n × ℝ) :=
    ⟨fun w => normalize (u w), continuous_normalize hu hn⟩
  have hm (t : unitInterval) : ∀ (a b : C p) x y (hz : (x,y) ∈ Z),
      H.curry t ⟨(a • x,b • y),hs a b x y hz⟩ =
        (((a⁻¹*b).val : ℂ) • (H.curry t ⟨(x,y),hz⟩).1, (H.curry t ⟨(x,y),hz⟩).2) := by
    intro a b x y hz
    let z : Z := ⟨(x,y),hz⟩
    let z' : Z := ⟨(a • x,b • y),hs a b x y hz⟩
    change normalize (interp (f.val z') (g.val z') t) =
      (((a⁻¹*b).val : ℂ) • (normalize (u (t,z))).1, (normalize (u (t,z))).2)
    have hf : f.val z' = (((a⁻¹*b).val : ℂ) • (f.val z).1, (f.val z).2) :=
      f.property.2 a b x y hz
    have hg : g.val z' = (((a⁻¹*b).val : ℂ) • (g.val z).1, (g.val z).2) :=
      g.property.2 a b x y hz
    rw [hf, hg, interp_smul, normalize_smul]
  let γ : unitInterval → Sections p q n Z hs := fun t =>
    ⟨H.curry t, fun z => normSq_normalize (hn (t,z)), hm t⟩
  apply ZerothHomotopy.sound
  refine ⟨⟨γ, H.curry.continuous.subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change normalize (interp (f.val z) (g.val z) 0) = f.val z
    rw [interp_zero, normalize_of_unit (f.property.1 z)]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change normalize (interp (f.val z) (g.val z) 1) = g.val z
    rw [interp_one, normalize_of_unit (g.property.1 z)]

#print axioms normSq_normalize
#print axioms continuous_normalize
#print axioms normalize_smul
#print axioms interp_ne_zero
#print axioms class_eq

end GrossCrossings.Directional.LensNormalize39
