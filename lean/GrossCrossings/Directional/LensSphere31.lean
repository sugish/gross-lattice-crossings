import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Covering.Quotient

/-!
# Scalar lens spaces and zero padding

The roots of unity of any positive order act on the unit sphere in complex n-space.
Every point has trivial stabilizer, so the orbit projection is a covering.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSphere31

abbrev C (p : ℕ) := rootsOfUnity p ℂ
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev S (n : ℕ) := ↥(Metric.sphere (0 : E n) 1)

variable {p n : ℕ} [NeZero p]

theorem norm_scalar (c : C p) : ‖(c.val : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity c.property

/-- The ambient real-linear isometry inducing the action. -/
def scalarIso (c : C p) : E n ≃ₗᵢ[ℝ] E n where
  toLinearEquiv := (c.val • LinearEquiv.refl ℂ (E n)).restrictScalars ℝ
  norm_map' x := by
    change ‖(c.val : ℂ) • x‖ = ‖x‖
    rw [norm_smul, norm_scalar, one_mul]

@[simp] theorem scalarIso_apply (c : C p) (x : E n) :
    scalarIso c x = (c.val : ℂ) • x := rfl

instance : MulAction (C p) (S n) where
  smul c x := ⟨scalarIso c (x : E n), mem_sphere_zero_iff_norm.mpr (by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property)⟩
  one_smul x := by
    apply Subtype.ext
    exact one_smul ℂ (x : E n)
  mul_smul c d x := by
    apply Subtype.ext
    exact mul_smul (c.val : ℂ) (d.val : ℂ) (x : E n)

@[simp] theorem smul_val (c : C p) (x : S n) :
    (↑(c • x) : E n) = (c.val : ℂ) • (x : E n) := rfl

instance : ContinuousConstSMul (C p) (S n) where
  continuous_const_smul c :=
    ((scalarIso (n := n) c).continuous.comp continuous_subtype_val).subtype_mk _

instance : IsCancelSMul (C p) (S n) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro c x h
  have hx : (x : E n) ≠ 0 := by
    have hn : ‖(x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  apply Subtype.ext
  apply Units.ext
  apply smul_left_injective ℂ hx
  change (c.val : ℂ) • (x : E n) = (1 : ℂ) • (x : E n)
  rw [← smul_val, h, one_smul]

/-- For n positive this is the scalar lens space of real dimension 2n−1. -/
abbrev L (p n : ℕ) [NeZero p] := Quotient (MulAction.orbitRel (C p) (S n))

theorem covering (p n : ℕ) [NeZero p] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (C p) (S n))) (C p) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

variable {m : ℕ}

/-- Embed the first `n` complex coordinates isometrically, padding the rest with zeros. -/
def padIso (h : n ≤ m) : E n →ₗᵢ[ℂ] E m where
  toFun x := WithLp.toLp 2 (fun j : Fin m => if hj : j.val < n then x ⟨j.val, hj⟩ else 0)
  map_add' x y := by
    apply PiLp.ext
    intro j
    by_cases hj : j.val < n <;> simp [hj]
  map_smul' a x := by
    apply PiLp.ext
    intro j
    by_cases hj : j.val < n <;> simp [hj]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    symm
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
    · intro j hj
      have hn : ¬j.val < n := fun hj' => hj ⟨⟨j.val, hj'⟩, rfl⟩
      simp [PiLp.toLp_apply, hn]
    · intro i
      simp [PiLp.toLp_apply]

/-- Restrict zero padding to the unit sphere. -/
def pad (h : n ≤ m) (x : S n) : S m :=
  ⟨padIso h x, mem_sphere_zero_iff_norm.mpr
    (((padIso h).norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩

theorem pad_apply (h : n ≤ m) (x : S n) (j : Fin m) :
    (pad h x : E m) j = if hj : j.val < n then (x : E n) ⟨j.val, hj⟩ else 0 := rfl

theorem continuous_pad (h : n ≤ m) : Continuous (pad h) :=
  ((padIso h).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem pad_neg (h : n ≤ m) (x : S n) : pad h (-x) = -pad h x :=
  Subtype.ext (map_neg (padIso h) (x : E n))

@[simp] theorem pad_smul (h : n ≤ m) (c : C p) (x : S n) : pad h (c • x) = c • pad h x :=
  Subtype.ext (map_smul (padIso h) (c.val : ℂ) (x : E n))

/-- An odd equivariant sphere map exists for every increase of dimension. -/
theorem exists_padding (p : ℕ) [NeZero p] {n m : ℕ} (h : n ≤ m) :
    ∃ f : S n → S m, Continuous f ∧ (∀ x, f (-x) = -f x) ∧
      (∀ (c : C p) x, f (c • x) = c • f x) :=
  ⟨pad h, continuous_pad h, pad_neg h, pad_smul h⟩

#print axioms scalarIso
#print axioms smul_val
#print axioms covering
#print axioms exists_padding

end GrossCrossings.Directional.LensSphere31
