import GrossCrossings.Directional.GrossConjugacy
import GrossCrossings.Directional.PairConjugacySubring

/-!
# Conjugacy inside a common rational algebra

Two noncommuting quaternions determine an inner automorphism. This
allows an intertwiner built inside a common subring to replace the
Hamilton unit used in an ambient conjugacy.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring
open Orders (innerConjugation)
noncomputable section

variable {p : ℕ} {S T : Subring H} {x y r : H}

private def im (x : H) : Fin 3 → ℝ := ![x.imI, x.imJ, x.imK]

private theorem minor_zero (h : r*x = x*r) (i j : Fin 3) :
    im r i * im x j = im r j * im x i := by
  have h₁ := congrArg (fun a : H => a.imI) h
  have h₂ := congrArg (fun a : H => a.imJ) h
  have h₃ := congrArg (fun a : H => a.imK) h
  simp only [Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] at h₁ h₂ h₃
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [im,Matrix.cons_val] <;>
    linarith only [h₁,h₂,h₃]

/-- The common centralizer of two noncommuting Hamilton quaternions
is the real scalar axis. -/
theorem common_centralizer (hne : x*y ≠ y*x) (hx : r*x = x*r) (hy : r*y = y*r) :
    r = (r.re : H) := by
  have hi (k : Fin 3) : im r k = 0 := by
    by_contra hk
    have hh (i j : Fin 3) : im x i * im y j = im x j * im y i := by
      apply mul_left_cancel₀ hk
      calc
        im r k * (im x i * im y j) = im x k * (im r i * im y j) := by
          rw [← mul_assoc,minor_zero hx k i]
          ring
        _ = im x k * (im r j * im y i) := by rw [minor_zero hy i j]
        _ = im r k * (im x j * im y i) := by
          rw [← mul_assoc (im r k), minor_zero hx k j]
          ring
    have h₁ := hh 1 2
    have h₂ := hh 2 0
    have h₃ := hh 0 1
    simp only [im, Matrix.cons_val] at h₁ h₂ h₃
    apply hne
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
      linarith only [h₁,h₂,h₃]
  apply Quaternion.ext
  · rfl
  · exact hi 0
  · exact hi 1
  · exact hi 2

private theorem inner_iff {q : Hˣ} :
    innerConjugation q x = y ↔ (q:H)*x = y*(q:H) := by
  change (q:H)*x*(↑q⁻¹:H) = y ↔ _
  constructor
  · intro he
    rw [← he,mul_assoc ((q:H)*x), Units.inv_mul,mul_one]
  intro he
  rw [he,mul_assoc,Units.mul_inv,mul_one]

private theorem compare_inner {q s : Hˣ} {z : H} :
    innerConjugation q z = innerConjugation s z ↔
    (↑(s⁻¹*q):H) * z = z * (↑(s⁻¹*q):H) := by
  have hh : innerConjugation (s⁻¹*q) z =
      (innerConjugation s).symm (innerConjugation q z) := by
    change (↑(s⁻¹*q):H) * z * (↑(s⁻¹*q)⁻¹:H) = (↑s⁻¹:H) * ((q:H)*z*(↑q⁻¹:H)) * (s:H)
    simp [mul_assoc]
  rw [← inner_iff, hh, RingEquiv.symm_apply_eq]

theorem inner_ext {q s : Hˣ} (hne : x*y ≠ y*x)
    (hx : innerConjugation q x = innerConjugation s x)
    (hy : innerConjugation q y = innerConjugation s y) :
    innerConjugation q = innerConjugation s := by
  have hr := common_centralizer hne (compare_inner.mp hx) (compare_inner.mp hy)
  apply RingEquiv.ext
  intro z
  rw [compare_inner,hr,Quaternion.coe_commutes]

theorem lattice_in_order (O : TraceBasis p S) :
    lattice S ≤ S.toAddSubgroup := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (lattice_mem S z).mp hz
  have hstar : star a ∈ S := by
    apply trace_lift O O ha (Quaternion.re_star a) (Quaternion.normSq_star a)
    refine ⟨-a,S.neg_mem ha,?_⟩
    erw [gross,gross,star_neg,star_star]
    erw [sub_neg_eq_add,sub_eq_add_neg,add_comm]
    rfl
  exact S.sub_mem ha hstar

private theorem inner_pair (q : Hˣ) (x y : H) :
    (x*star y).re = ((innerConjugation q x)*star (innerConjugation q y)).re := by
  have h := inner_re q (x * star y)
  have hs : innerConjugation q (star y) = star (innerConjugation q y) := by
    have hg := inner_gross q y
    rw [gross,gross,map_sub] at hg
    exact sub_right_inj.mp hg
  rw [map_mul,hs] at h
  exact h.symm

/-- For any common subring, there is an intertwiner in it.
The inverse need not lie in that subring. -/
theorem choose_conjugator (hp : 0 < p) (O : TraceBasis p S)
    (A : Subring H) (hS : S ≤ A) (hT : T ≤ A) (h : Conjugate S T) :
    ∃ q : Hˣ, (q:H) ∈ A ∧ S.map (innerConjugation q).toRingHom = T := by
  obtain ⟨u,hu⟩ := h
  let J := innerConjugation u
  have hI (z : H) (hz : z ∈ S) : J z ∈ T := by
    rw [← hu]
    exact Subring.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨x,y,hne⟩ : ∃ x y : lattice S, x.val*y.val ≠ y.val*x.val :=
    ⟨_,_,noncommuting hp O⟩
  have hx : x.val ∈ S := lattice_in_order O x.property
  have hy : y.val ∈ S := lattice_in_order O y.property
  have hx₀ : x.val ≠ 0 := by intro he; exact hne (by rw [he,zero_mul,mul_zero])
  obtain ⟨q,hA,hq,hqx,hqy⟩ := pair_conjugacy_subring (point_pure x) (point_pure y)
    ((inner_re u _).trans (point_pure x)) ((inner_re u _).trans (point_pure y))
    (inner_norm u _).symm (inner_norm u _).symm (inner_pair u _ _) hx₀ hne A
    (hS hx) (hS hy) (hT (hI _ hx)) (hT (hI _ hy))
  let v : Hˣ := Units.mk0 q hq
  have he : innerConjugation v = innerConjugation u :=
    inner_ext hne (inner_iff.mpr hqx) (inner_iff.mpr hqy)
  exact ⟨v,hA,by rwa [he]⟩

private theorem unit_in (A : Subalgebra ℚ H) [FiniteDimensional ℚ A]
    (q : Hˣ) (hq : (q:H) ∈ A) :
    ∃ v : Aˣ, Units.map A.val.toMonoidHom v = q := by
  let x : A := ⟨q,hq⟩
  have hi : Function.Injective (LinearMap.mulLeft ℚ x) := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ q.ne_zero (congrArg Subtype.val he))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi 1
  change x*y=1 at hy
  let u : Aˣ := ⟨x,y,hy,hi (show x*(y*x)=x*1 by rw [←mul_assoc,hy,one_mul,mul_one])⟩
  exact ⟨u, Units.ext rfl⟩

/-- Conjugacy by a unit of a specified rational subalgebra. -/
def InAlgebraConjugate (A : Subalgebra ℚ H) (S T : Subring H) : Prop :=
  ∃ v : Aˣ, S.map (innerConjugation (Units.map A.val.toMonoidHom v)).toRingHom = T

theorem rational_conjugate_iff (hp : 0 < p) (O : TraceBasis p S)
    (A : Subalgebra ℚ H) [FiniteDimensional ℚ A]
    (hS : S ≤ A.toSubring) (hT : T ≤ A.toSubring) :
    InAlgebraConjugate A S T ↔ Conjugate S T := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,hu⟩
  intro h
  obtain ⟨q,hq,ht⟩ := choose_conjugator hp O A.toSubring hS hT h
  obtain ⟨v,hv⟩ := unit_in A q hq
  exact ⟨v,by rwa [hv]⟩

/-- In a fixed finite-dimensional rational algebra of Hamilton
quaternions, the integral isometry detects rational conjugacy. -/
theorem rational_isometric_iff (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    (A : Subalgebra ℚ H) [FiniteDimensional ℚ A]
    (hS : S ≤ A.toSubring) (hT : T ≤ A.toSubring) :
    InAlgebraConjugate A S T ↔ Isometric S T :=
  (rational_conjugate_iff hp O A hS hT).trans (conjugate_iff hp O U)

end
end GrossCrossings.Directional.GrossBridge
