import GrossCrossings.Directional.LensApprox31
import GrossCrossings.Directional.LensAverage31
import GrossCrossings.Directional.LensAvoid31
import GrossCrossings.Directional.LensShort31
import GrossCrossings.Directional.LensPaths31

/-! # Invariant contraction into a larger complex sphere

Average an ambient differentiable approximation before normalizing it.
The real lines through the image of the average miss a unit vector because
their parameter space has real dimension `2 * n + 1 < 2 * k`. This gives
a common intermediate endpoint for the second family of paths.
-/

namespace GrossCrossings.Directional.LensNull31

open LensSphere31

variable {p n k : ℕ} [NeZero p]

/-- Contract an invariant sphere map through invariant maps to a prescribed point. -/
theorem exists_homotopy (hnk : n < k) (f : S n → S k) (hf : Continuous f)
    (hi : ∀ (a : C p) x, f (a • x) = f x) (v : S k) :
    ∃ H : S n × unitInterval → S k, Continuous H ∧
      (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = v) ∧
      ∀ (a : C p) x t, H (a • x, t) = H (x, t) := by
  let F : S n → E k := fun x => (f x : E k)
  have hF : Continuous F := continuous_subtype_val.comp hf
  have hFi : ∀ (a : C p) x, F (a • x) = F x :=
    fun a x => congrArg (fun y : S k => (y : E k)) (hi a x)
  obtain ⟨g, hg, hclose⟩ := LensApprox31.exists_contDiff_approx (E := E n) F hF
  obtain ⟨G, hG, hnear, hGi⟩ := LensAverage31.average hFi hg hclose
  have hne : ∀ x : S n, G x ≠ 0 :=
    fun x => (LensShort31.short (u := f x) (hnear x)).1
  let r : S n → S k := fun x => LensShort31.toSphere (G x) (hne x)
  have hr : Continuous r :=
    LensShort31.continuous_toSphere (hG.continuous.comp continuous_subtype_val) hne
  have hri : ∀ (a : C p) x, r (a • x) = r x := by
    intro a x
    apply Subtype.ext
    exact congrArg NormedSpace.normalize (hGi a x)
  have hfr : ∀ x, (f x : E k) ≠ -(r x : E k) :=
    fun x => (LensShort31.short (u := f x) (hnear x)).2
  have hdim : Module.finrank ℝ (E n) + 1 < Module.finrank ℝ (E k) := by
    simp only [E, finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  obtain ⟨y, hy, havoid⟩ := LensAvoid31.exists_unit_avoiding_smul hdim G hG
  let w : S k := ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩
  have hrw : ∀ x, (r x : E k) ≠ -(w : E k) :=
    fun x => LensShort31.avoid (v := w) (z := G x) (havoid x)
  exact LensPaths31.exists_homotopy f r hf hr hi hri hfr w hrw v

#print axioms exists_homotopy

end GrossCrossings.Directional.LensNull31
