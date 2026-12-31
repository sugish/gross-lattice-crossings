import GrossCrossings.Directional.LensFusion40
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Equivariant maps on cosets of a diagonal subgroup

A subgroup in which ambient conjugacy implies equality gives an equivariant
map on the two coset spaces, normalized on the distinguished orbit. The index
type can be empty or infinite. Finiteness will only be needed to obtain the
conjugacy hypothesis arithmetically.

The orbit representative argument adapts `LensFlag37.orbit_labels` to a
target homogeneous space and makes the choice on one orbit explicit.
-/

namespace GrossCrossings.Directional.LensOrbit40

section Orbit

variable {K X Y : Type*} [Group K] [MulAction K X] [MulAction K Y]

/-- If all stabilizers fix y₀, choose an equivariant map sending x₀ to y₀. -/
theorem orbit_map (x₀ : X) (y₀ : Y)
    (hfix : ∀ g : K, ∀ x : X, g • x = x → g • y₀ = y₀) :
    ∃ F : X → Y, F x₀ = y₀ ∧ ∀ (g : K) (x : X), F (g • x) = g • F x := by
  classical
  let q := Quotient.mk (MulAction.orbitRel K X)
  let rep : Quotient (MulAction.orbitRel K X) → X :=
    fun z => if z = q x₀ then x₀ else z.out
  have hrep : ∀ x : X, ∃ g : K, g • rep (q x) = x := by
    intro x
    have he : q x = q (rep (q x)) := by
      by_cases h : q x = q x₀
      · simpa only [rep, if_pos h] using h
      · simp only [rep, if_neg h]
        exact (Quotient.out_eq (q x)).symm
    exact Quotient.exact he
  choose t ht using hrep
  refine ⟨fun x => t x • y₀, ?_, ?_⟩
  · apply hfix _ x₀
    simpa only [rep, if_pos rfl] using ht x₀
  intro g x
  have hq : q (g • x) = q x := Quotient.sound ⟨g, rfl⟩
  have hy : t (g • x) • rep (q x) = g • x := by
    simpa only [hq] using ht (g • x)
  have hs : ((t (g • x))⁻¹ * (g * t x)) • rep (q x) = rep (q x) := by
    rw [mul_smul, mul_smul, ht, inv_smul_eq_iff]
    exact hy.symm
  have he := hfix _ _ hs
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at he
  exact he.symm

end Orbit

variable {G : Type*} [Group G]

/-- Constant tuples. No normality assumption on the diagonal is used. -/
def diagonal (I G : Type*) [Group G] : Subgroup (I → G) where
  carrier := {a | ∀ i j, a i = a j}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb i j
    exact congrArg₂ (· * ·) (ha i j) (hb i j)
  inv_mem' := by
    intro a ha i j
    exact congrArg Inv.inv (ha i j)

abbrev Cosets (I G : Type*) [Group G] := (I → G) ⧸ diagonal I G

def embed (H : Subgroup G) (I : Type*) : (I → H) →* (I → G) where
  toFun h i := (h i : G)
  map_one' := rfl
  map_mul' _ _ := rfl

variable (H : Subgroup G) (I : Type*)

/-- A tuple in the stabilizer has pairwise conjugate coordinates in G. -/
theorem stabilizer_conj (h : I → H) (x : Cosets I G)
    (hx : embed H I h • x = x) (i j : I) :
    IsConj (h i : G) (h j : G) := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change (↑(embed H I h * g) : Cosets I G) = ↑g at hx
    have hd : g⁻¹ * (embed H I h * g) ∈ diagonal I G :=
      QuotientGroup.eq.mp hx.symm
    have he : (g i)⁻¹ * ((h i : G) * g i) = (g j)⁻¹ * ((h j : G) * g j) := hd i j
    apply isConj_iff.mpr
    refine ⟨g j * (g i)⁻¹, ?_⟩
    calc
      _ = g j * ((g i)⁻¹ * ((h i : G) * g i)) * (g j)⁻¹ := by group
      _ = (h j : G) := by rw [he]; group

/-- The left action on G-cosets is by the tuple of inclusions.
The map restricts on tuples in H to their own right-diagonal coset. -/
theorem exists_retraction (hf : ∀ x y : H, IsConj (x : G) (y : G) → x = y) :
    ∃ F : Cosets I G → Cosets I H,
      (∀ h : I → H, F ↑(embed H I h) = ↑h) ∧
      ∀ (h : I → H) (x : Cosets I G), F (embed H I h • x) = h • F x := by
  let _ := MulAction.compHom (Cosets I G) (embed H I)
  have hfix (h : I → H) (x : Cosets I G) (hx : h • x = x) :
      h • (↑(1 : I → H) : Cosets I H) = ↑(1 : I → H) := by
    change (↑(h * 1) : Cosets I H) = ↑(1 : I → H)
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_one, one_mul, mul_one]
    exact fun i j => hf _ _ (stabilizer_conj H I h x hx i j)
  obtain ⟨F, h0, hF⟩ := orbit_map (↑(1 : I → G) : Cosets I G)
    (↑(1 : I → H) : Cosets I H) hfix
  refine ⟨F, ?_, hF⟩
  intro h
  have he := hF h (↑(1 : I → G) : Cosets I G)
  rw [h0] at he
  change F ↑(embed H I h * 1) = ↑(h * 1) at he
  simpa only [mul_one] using he

/-- Relative coordinates with respect to a chosen input. They are independent
of the right-diagonal representative, even for a nonabelian group. -/
def relative (i₀ : I) (x : Cosets I G) : I → G :=
  Quotient.liftOn x (fun g : I → G => fun i => g i * (g i₀)⁻¹) (by
    intro f g h
    have hd : f⁻¹ * g ∈ diagonal I G :=
      QuotientGroup.eq.mp (show (↑f : Cosets I G) = ↑g from Quotient.sound h)
    funext i
    have he : (f i)⁻¹ * g i = (f i₀)⁻¹ * g i₀ := hd i i₀
    calc
      _ = f i * ((f i₀)⁻¹ * g i₀) * (g i₀)⁻¹ := by group
      _ = g i * (g i₀)⁻¹ := by rw [← he]; group)

/-- The difference-label formulation, with the distinguished coordinate
kept equal to 1. Conjugacy detection already forces H to be abelian. -/
theorem exists_labels (i₀ : I)
    (hf : ∀ x y : H, IsConj (x : G) (y : G) → x = y) :
    ∃ L : Cosets I G → I → H,
      (∀ x, L x i₀ = 1) ∧
      (∀ (h : I → H) i, L ↑(embed H I h) i = h i * (h i₀)⁻¹) ∧
      ∀ (h : I → H) x i, L (embed H I h • x) i = (h i * (h i₀)⁻¹) * L x i := by
  obtain ⟨F, h0, hF⟩ := exists_retraction H I hf
  have hcomm (x y : H) : x * y = y * x := by
    apply hf
    apply isConj_iff.mpr
    refine ⟨(y : G), ?_⟩
    change (y : G) * ((x : G) * (y : G)) * (y : G)⁻¹ = (y : G) * (x : G)
    group
  have hone (x : Cosets I H) : relative I i₀ x i₀ = 1 := by
    induction x using QuotientGroup.induction_on with
    | _ g => exact mul_inv_cancel (g i₀)
  have hmul (h : I → H) (x : Cosets I H) (i : I) :
      relative I i₀ (h • x) i = (h i * (h i₀)⁻¹) * relative I i₀ x i := by
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change (h i * g i) * (h i₀ * g i₀)⁻¹ = (h i * (h i₀)⁻¹) * (g i * (g i₀)⁻¹)
      calc
        _ = h i * ((g i * (g i₀)⁻¹) * (h i₀)⁻¹) := by group
        _ = _ := by rw [hcomm (g i * (g i₀)⁻¹), mul_assoc (h i)]
  refine ⟨fun x => relative I i₀ (F x), fun x => hone (F x), ?_, ?_⟩
  · intro h i
    dsimp only
    rw [h0]
    rfl
  · intro h x i
    dsimp only
    rw [hF]
    exact hmul h (F x) i

section LeastPrime

variable [Finite G] {p : ℕ}

/-- Equivariance for a subgroup of order the least prime dividing |G|. -/
theorem least_prime_retraction (hH : Nat.card H = p) (hp : p.Prime)
    (hmin : p = (Nat.card G).minFac) :
    ∃ F : Cosets I G → Cosets I H,
      (∀ h : I → H, F ↑(embed H I h) = ↑h) ∧
      ∀ (h : I → H) (x : Cosets I G), F (embed H I h • x) = h • F x :=
  exists_retraction H I (LensFusion40.fusion H hH hp hmin)

/-- In particular, the last-input difference coordinates used in the
Milnor comparison can be taken relative to any distinguished input. -/
theorem least_prime_labels (i₀ : I) (hH : Nat.card H = p) (hp : p.Prime)
    (hmin : p = (Nat.card G).minFac) :
    ∃ L : Cosets I G → I → H,
      (∀ x, L x i₀ = 1) ∧
      (∀ (h : I → H) i, L ↑(embed H I h) i = h i * (h i₀)⁻¹) ∧
      ∀ (h : I → H) x i, L (embed H I h • x) i = (h i * (h i₀)⁻¹) * L x i :=
  exists_labels H I i₀ (LensFusion40.fusion H hH hp hmin)

end LeastPrime

#print axioms least_prime_retraction
#print axioms least_prime_labels
#print axioms exists_retraction
#print axioms exists_labels

end GrossCrossings.Directional.LensOrbit40
