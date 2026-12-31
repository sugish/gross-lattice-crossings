import GrossCrossings.Directional.LensSphere31
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Annihilation of positive-degree cohomology by the group order

The composite of the norm inclusion into the regular representation and
the augmentation is multiplication by the group order. Applying Ext in
positive degree makes this composite zero, since the regular representation
is projective. This works for arbitrary coefficient actions.
-/

namespace GrossCrossings.Directional.LensCyclic36

open CategoryTheory CategoryTheory.Limits LensSphere31

universe u

private theorem derived_nsmul_id {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive] (n s : ℕ) (X : B) :
    (F.leftDerived n).map (s • 𝟙 X) = s • 𝟙 ((F.leftDerived n).obj X) := by
  let P := projectiveResolution X
  rw [F.leftDerived_map_eq (P := P) (Q := P) n (s • 𝟙 X) (s • 𝟙 P.complex)]
  · rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp]
    erw [Category.id_comp, Preadditive.comp_nsmul, CategoryTheory.Iso.hom_inv_id]
  · rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Category.comp_id]

private theorem factor_zero {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive] (n : ℕ) {s : ℕ} {X P : B} (i : X ⟶ P) (a : P ⟶ X)
    (ha : i ≫ a = s • 𝟙 X) (hp : IsZero ((F.leftDerived n).obj P)) :
    s • 𝟙 ((F.leftDerived n).obj X) = 0 := by
  rw [← derived_nsmul_id, ← ha, Functor.map_comp, hp.eq_of_tgt ((F.leftDerived n).map i) 0,
    zero_comp]

variable {k G : Type u} [CommRing k] [Group G]

private theorem regular_factor (k G : Type u) [CommRing k] [Group G] [Fintype G] :
    ∃ (i : Rep.trivial k G k ⟶ Rep.leftRegular k G)
      (a : Rep.leftRegular k G ⟶ Rep.trivial k G k),
      i ≫ a = (Fintype.card G) • 𝟙 (Rep.trivial k G k) := by
  let i : Rep.trivial k G k ⟶ Rep.leftRegular k G := Rep.ofHom
    ⟨(Rep.leftRegular k G).ρ.norm ∘ₗ MonoidAlgebra.lsingle 1, fun g => by
      apply LinearMap.ext
      intro x
      exact (Representation.self_norm_apply _ g _).symm⟩
  let a := Rep.leftRegularHom (Rep.trivial k G k) (1 : k)
  refine ⟨i, a, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f : Rep.leftRegular k G ⟶ Rep.trivial k G k =>
    f.hom (.single 1 x)) (Rep.norm_comm a)
  change (Rep.trivial k G k).ρ.norm (a.hom (.single 1 x)) =
    a.hom ((Rep.leftRegular k G).ρ.norm (.single 1 x)) at h
  change a.hom ((Rep.leftRegular k G).ρ.norm (.single 1 x)) = Fintype.card G • x
  rw [← h]
  simp [a, Representation.norm]

private theorem smul_of_iso {M N : ModuleCat k} {s : ℕ} (e : M ≅ N) (h : s • 𝟙 N = 0)
    (x : M) : s • x = 0 := by
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_nsmul, map_zero]
  exact congrArg (fun f : N ⟶ N => f.hom (e.hom x)) h

/-- The order of a finite group kills its positive-degree cohomology. -/
theorem card_smul_eq_zero [Finite G] {A : Rep k G} {i : ℕ} (hi : 0 < i)
    (x : groupCohomology A i) : Nat.card G • x = 0 := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  obtain _ | n := i
  · exact (Nat.not_lt_zero 0 hi).elim
  obtain ⟨j, a, h⟩ := regular_factor k G
  let F := ((linearYoneda k (Rep k G)).obj A).rightOp
  have hp : IsZero ((F.leftDerived (n + 1)).obj (Rep.leftRegular k G)) :=
    (isZero_Ext_succ_of_projective (R := k) (Rep.leftRegular k G) A n).op
  have hz := factor_zero F (n + 1) j a h hp
  refine smul_of_iso (groupCohomologyIsoExt A (n + 1)) ?_ x
  exact congrArg Quiver.Hom.unop hz

/-- Specialization to the group acting on the scalar lens-space cover. -/
theorem order_smul_eq_zero {p : ℕ} [NeZero p] {k : Type} [CommRing k]
    {A : Rep k (C p)} {i : ℕ} (hi : 0 < i) (x : groupCohomology A i) : p • x = 0 := by
  simpa only [C, Complex.card_rootsOfUnity] using card_smul_eq_zero hi x

/-- Trivial integral action on an arbitrary abelian group. -/
theorem trivial_smul_eq_zero {p : ℕ} [NeZero p] {M : Type} [AddCommGroup M]
    {i : ℕ} (hi : 0 < i) (x : groupCohomology (Rep.trivial ℤ (C p) M) i) :
    p • x = 0 := order_smul_eq_zero hi x

/-- Every positive power of the order annihilates the same cohomology. -/
theorem pow_smul_eq_zero {p : ℕ} [NeZero p] {k : Type} [CommRing k]
    {A : Rep k (C p)} {i d : ℕ} (hi : 0 < i) (hd : 0 < d)
    (x : groupCohomology A i) : p ^ d • x = 0 := by
  obtain ⟨r, hr⟩ := dvd_pow_self p hd.ne'
  rw [hr, mul_comm, mul_smul, order_smul_eq_zero hi x, smul_zero]

#print axioms card_smul_eq_zero
#print axioms order_smul_eq_zero
#print axioms trivial_smul_eq_zero
#print axioms pow_smul_eq_zero

end GrossCrossings.Directional.LensCyclic36
