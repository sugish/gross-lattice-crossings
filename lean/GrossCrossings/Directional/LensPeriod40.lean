import GrossCrossings.Directional.LensRaise37
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Realizing multiplication steps by trivial cyclic coefficients

The cyclic resolution has alternating maps g - 1 and norm. Both vanish
on a trivial module killed by the group order, so every element defines
a distinct cohomology class in each degree. Applying this to the quotient
of a filtration stage by its intersection with the next stage constructs
the data of `LensRaise37.Steps`.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPeriod40

open CategoryTheory Rep.FiniteCyclicGroup LensSphere31

variable {p : ℕ} [NeZero p] {M : Type} [AddCommGroup M]

private theorem of_cycles {B : ModuleCat ℤ} (d : M →ₗ[ℤ] M) (hd : ∀ x, d x = 0)
    (π : ModuleCat.of ℤ d.ker ⟶ B)
    (hq : ∀ x : d.ker, π x = 0 → x.val = 0) :
    ∃ f : M →+ B, Function.Injective f := by
  let u : M →ₗ[ℤ] d.ker := LinearMap.id.codRestrict _ (fun x => LinearMap.mem_ker.mpr (hd x))
  refine ⟨(π.hom.comp u).toAddMonoidHom, ?_⟩
  intro x y he
  apply sub_eq_zero.mp
  change π (u x) = π (u y) at he
  apply hq (u (x - y))
  rw [map_sub, map_sub, he, sub_self]

/-- All elements of a trivial module killed by p survive in every degree. -/
theorem embedding (hM : ∀ x : M, p • x = 0) (k : ℕ) :
    ∃ f : M →+ groupCohomology (Rep.trivial ℤ (C p) M) k, Function.Injective f := by
  let := Fintype.ofFinite (C p)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C p)
  let A := Rep.trivial ℤ (C p) M
  let diff : M →ₗ[ℤ] M := (A.applyAsHom g - 𝟙 A).hom.toLinearMap
  let norm : M →ₗ[ℤ] M := A.norm.hom.toLinearMap
  have hd (x : M) : diff x = 0 := by
    change x - x = 0
    exact sub_self x
  have hn (x : M) : norm x = 0 := by
    have hc : Fintype.card (C p) = p := by
      rw [← Nat.card_eq_fintype_card]
      exact Complex.card_rootsOfUnity p
    change A.ρ.norm x = 0
    simp [A, Representation.norm, hc, hM]
  by_cases hk : k = 0
  · subst k
    let e := groupCohomologyIso₀ A g hg
    apply of_cycles diff hd e.inv
    intro x hx
    have he := (ModuleCat.mono_iff_injective e.inv).mp inferInstance
    have hz := he (hx.trans (map_zero e.inv.hom).symm)
    exact congrArg Subtype.val hz
  let : NeZero k := ⟨hk⟩
  rcases Nat.even_or_odd k with he | ho
  · apply of_cycles diff hd (groupCohomologyπEven A g hg k he)
    intro x hx
    obtain ⟨y, hy⟩ := (groupCohomologyπEven_eq_zero_iff A g hg k he x).mp hx
    exact hy.symm.trans (hn y)
  · apply of_cycles norm hn (groupCohomologyπOdd A g hg k ho)
    intro x hx
    obtain ⟨y, hy⟩ := (groupCohomologyπOdd_eq_zero_iff A g hg k ho x).mp hx
    exact hy.symm.trans (hd y)

/-- A copy of the cyclic group inside cohomology, described by an integral
homomorphism with kernel exactly the multiples of p. -/
theorem period (p : ℕ) [NeZero p] (k : ℕ) :
    ∃ f : ℤ →+ groupCohomology (Rep.trivial ℤ (C p) (ZMod p)) k,
      f.ker = AddSubgroup.zmultiples (p : ℤ) ∧ addOrderOf (f 1) = p := by
  have hp (x : ZMod p) : p • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨u, hu⟩ := embedding hp k
  refine ⟨u.comp (Int.castAddHom (ZMod p)), ?_, ?_⟩
  · ext z
    rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
    change u (z : ZMod p) = 0 ↔ (p : ℤ) ∣ z
    rw [← map_zero u, hu.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · change addOrderOf (u ((1 : ℤ) : ZMod p)) = p
    rw [Int.cast_one, addOrderOf_injective u hu, ZMod.addOrderOf_one]

/-- The relative subgroup consists precisely of the current-stage elements
whose image in the ambient group already lies in the next stage. -/
def next {A : Type} [AddCommGroup A] (F : ℕ → AddSubgroup A) (i : ℕ) :
    AddSubgroup (F i) := (F (i + 1)).comap (F i).subtype

omit [NeZero p] in
private theorem quotient_killed {A : Type} [AddCommGroup A]
    (F : ℕ → AddSubgroup A) (i : ℕ) (h : ∀ x ∈ F i, p • x ∈ F (i + 1)) :
    ∀ z : (F i) ⧸ next F i, p • z = 0 := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | _ x =>
    change p • QuotientAddGroup.mk' (next F i) x = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (N := next F i) _).mpr (h x x.property)

/-- A scaling rule alone suffices to construct all relative representatives.
The quotient at each stage is used as a trivial coefficient module. -/
def steps (p n w : ℕ) [NeZero p] {A : Type} [AddCommGroup A]
    (F : ℕ → AddSubgroup A) (h : ∀ i, i ≤ w → ∀ x ∈ F i, p • x ∈ F (i+1)) :
    LensRaise37.Steps p n w F := by
  have em (i : Fin (w + 1)) := embedding
    (quotient_killed F i.val (h i.val (Nat.le_of_lt_succ i.isLt))) (n + i.val)
  let f := fun i => Classical.choose (em i)
  refine {
    B := fun i => F i.val
    coeff := fun i => Rep.trivial ℤ (C p) ((F i.val) ⧸ next F i.val)
    toA := fun i => (F i.val).subtype
    toH := fun i => (f i).comp (QuotientAddGroup.mk' (next F i.val))
    lift := fun _ x hx => ⟨⟨x, hx⟩, rfl⟩
    kernel := ?_
  }
  intro i b hb
  have hi : Function.Injective (f i) := Classical.choose_spec (em i)
  have hz := hi (hb.trans (map_zero (f i)).symm)
  exact (QuotientAddGroup.eq_zero_iff (N := next F i.val) b).mp hz

/-- In positive starting degree the existence of the relative data is
equivalent to the elementary multiplication rule. -/
theorem nonempty_steps_iff (p n w : ℕ) [NeZero p] {A : Type} [AddCommGroup A]
    (F : ℕ → AddSubgroup A) (hn : 0 < n) :
    Nonempty (LensRaise37.Steps p n w F) ↔ ∀ i, i ≤ w → ∀ x ∈ F i, p • x ∈ F (i+1) := by
  constructor
  · rintro ⟨D⟩ i hi x hx
    exact D.step hn hi hx
  · exact fun h => ⟨steps p n w F h⟩

#print axioms steps
#print axioms nonempty_steps_iff
#print axioms embedding
#print axioms period

end GrossCrossings.Directional.LensPeriod40
