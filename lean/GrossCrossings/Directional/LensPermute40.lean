import GrossCrossings.Directional.LensNormalize39
import Mathlib.GroupTheory.Perm.Sign

/-!
# Coordinate permutations preserve classes of sections

For a complex linear isometric involution `T`, the images `T v` and
`I • v` can be opposite only when `v = 0`. Keeping the height fixed
therefore gives a common intermediate section for `T` and the identity.
Transpositions generate all permutations of the complex coordinates.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPermute40

open LensSphere31 LensPoleClass38

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
    {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- Transform the vector coordinate, keeping the height unchanged. -/
def transform (T : E n →ₗᵢ[ℂ] E n) (f : Sections p q n Z hs) : Sections p q n Z hs := by
  refine ⟨⟨fun z => (T (f.val z).1, (f.val z).2),
    (T.continuous.comp f.val.continuous.fst).prodMk f.val.continuous.snd⟩, ?_, ?_⟩
  · intro z
    simpa only [ContinuousMap.coe_mk, LinearIsometry.norm_map] using f.property.1 z
  · intro a b x y h
    simp only [ContinuousMap.coe_mk, f.property.2 a b x y h, map_smul]

private def quarter (n : ℕ) : E n →ₗᵢ[ℂ] E n where
  toLinearMap := Complex.I • LinearMap.id
  norm_map' v := by
    change ‖Complex.I • v‖ = ‖v‖
    rw [norm_smul, Complex.norm_I, one_mul]

private theorem ne_opposite (T : E n →ₗᵢ[ℂ] E n) (ht : Function.Involutive T)
    (v : E n) (r : ℝ) (hu : ‖v‖ ^ 2 + r ^ 2 = 1) :
    (T v, r) ≠ -(Complex.I • v, r) := by
  intro h
  have hr : r = -r := congrArg Prod.snd h
  have hv : T v = -(Complex.I • v) := congrArg Prod.fst h
  have he : v = -v := by
    calc
      v = T (T v) := (ht v).symm
      _ = -v := by
        rw [hv, map_neg, map_smul, hv, smul_neg, neg_neg, ← mul_smul,
          Complex.I_mul_I, neg_one_smul]
  have hn : v ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hu
    have h0 : r = 0 := by linarith
    norm_num [h0] at hu
  have hc : (1 : ℂ) = -1 := smul_left_injective ℂ hn (by
    change (1 : ℂ) • v = (-1 : ℂ) • v
    rw [one_smul, neg_one_smul]
    exact he)
  norm_num at hc

theorem class_eq_of_involutive (T : E n →ₗᵢ[ℂ] E n) (ht : Function.Involutive T)
    (f : Sections p q n Z hs) : ZerothHomotopy.mk (transform T f) = ZerothHomotopy.mk f := by
  have h (A : E n →ₗᵢ[ℂ] E n) (hA : Function.Involutive A) :
      ZerothHomotopy.mk (transform A f) = ZerothHomotopy.mk (transform (quarter n) f) :=
    LensNormalize39.class_eq _ _ fun z =>
      ne_opposite A hA (f.val z).1 (f.val z).2 (f.property.1 z)
  exact (h T ht).trans
    (h (LinearIsometryEquiv.refl ℂ (E n)).toLinearIsometry (fun _ => rfl)).symm

private def reindex (e : Equiv.Perm (Fin n)) : E n →ₗᵢ[ℂ] E n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).toLinearIsometry

/-- The new coordinate at `i` is the old coordinate at `e i`. -/
def permute (e : Equiv.Perm (Fin n)) (f : Sections p q n Z hs) : Sections p q n Z hs :=
  transform (reindex e) f

@[simp] theorem permute_apply (e : Equiv.Perm (Fin n)) (f : Sections p q n Z hs)
    (z : Z) (i : Fin n) : ((permute e f).val z).1 i = (f.val z).1 (e i) := rfl

@[simp] theorem permute_height (e : Equiv.Perm (Fin n)) (f : Sections p q n Z hs)
    (z : Z) : ((permute e f).val z).2 = (f.val z).2 := rfl

theorem class_eq (e : Equiv.Perm (Fin n)) (f : Sections p q n Z hs) :
    ZerothHomotopy.mk (permute e f) = ZerothHomotopy.mk f := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap e i j _ ih =>
    have hinv : Function.Involutive (reindex (Equiv.swap i j)) := by
      intro v
      apply PiLp.ext
      intro k
      change v (Equiv.swap i j (Equiv.swap i j k)) = v k
      rw [Equiv.swap_apply_self]
    exact (class_eq_of_involutive _ hinv (permute e f)).trans ih

/-- This form applies directly to block permutations after flattening. -/
theorem class_eq_of_coords (f g : Sections p q n Z hs) (e : Equiv.Perm (Fin n))
    (hv : ∀ z i, (f.val z).1 i = (g.val z).1 (e i))
    (hh : ∀ z, (f.val z).2 = (g.val z).2) :
    ZerothHomotopy.mk f = ZerothHomotopy.mk g := by
  have h : f = permute e g :=
    Subtype.ext (ContinuousMap.ext fun z => Prod.ext (PiLp.ext (hv z)) (hh z))
  rw [h, class_eq]

#print axioms class_eq_of_involutive
#print axioms class_eq
#print axioms class_eq_of_coords

end GrossCrossings.Directional.LensPermute40
