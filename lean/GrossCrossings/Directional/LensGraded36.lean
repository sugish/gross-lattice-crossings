import GrossCrossings.Directional.LensCyclic36
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
# Torsion in the positive-degree filtration quotients

Fix one positive cohomological degree, represented by the additive subgroup
`I`. Only representatives of classes in this component need to lift to the
groups `B i`. In particular no torsion assumption is made on the unit of the
filtered ring.
-/

namespace GrossCrossings.Directional.LensGraded36

variable {R : Type*} [CommRing R]

/-- Representatives in filtration degree `i` have an additive image in
`A i`. A representative with zero image gives a class in the next step.
Thus the quotient for this component is a subquotient of `A i`. -/
structure Subquotients (F : ℕ → Ideal R) (I : AddSubgroup R)
    (A : ℕ → Type*) (B : ℕ → Type*) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] where
  repr : ∀ i, B i →+ R
  edge : ∀ i, B i →+ A i
  lift : ∀ i x, x ∈ I → x ∈ F i → ∃ y, repr i y = x
  kernel : ∀ i y, edge i y = 0 → repr i y ∈ F (i + 1)

variable {F : ℕ → Ideal R} {I : AddSubgroup R}
  {A : ℕ → Type*} {B : ℕ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  {p : ℕ} {X : R}

/-- Consecutive covers with an exact sequence give the subquotient data.
The range of the forgetful map is the filtered part of the fixed degree. -/
def Subquotients.of_exact (repr : ∀ i, B i →+ R) (edge : ∀ i, B i →+ A i)
    (next : ∀ i, B (i + 1) →+ B i)
    (hex : ∀ i, Function.Exact (next i) (edge i))
    (hcomp : ∀ i y, repr i (next i y) = repr (i + 1) y)
    (hrange : ∀ i x, x ∈ Set.range (repr i) ↔ x ∈ I ∧ x ∈ F i) :
    Subquotients F I A B where
  repr := repr
  edge := edge
  lift i x hx hF := (hrange i x).mpr ⟨hx, hF⟩
  kernel i y hy := by
    obtain ⟨z, rfl⟩ := (hex i y).mp hy
    rw [hcomp]
    exact ((hrange _ _).mp ⟨z, rfl⟩).2

/-- Multiplication by the order raises filtration on the selected component. -/
theorem Subquotients.raise (D : Subquotients F I A B)
    (hk : ∀ i (x : A i), p • x = 0) {i : ℕ} (hX : X ∈ I) (hf : X ∈ F i) :
    (p : R) * X ∈ F (i + 1) := by
  obtain ⟨y, rfl⟩ := D.lift i X hX hf
  have hy : D.edge i (p • y) = 0 := by rw [map_nsmul, hk]
  simpa only [map_nsmul, nsmul_eq_mul] using D.kernel i _ hy

/-- The same component can be used at every iteration since it is additive. -/
theorem Subquotients.linear (D : Subquotients F I A B)
    (hk : ∀ i (x : A i), p • x = 0) (hX : X ∈ I) (h0 : X ∈ F 0) (s : ℕ) :
    (p : R) ^ s * X ∈ F s := by
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    apply D.raise hk _ ih
    simpa only [nsmul_eq_mul, Nat.cast_pow] using I.nsmul_mem hX (p ^ s)

/-- One may prove the estimate on a single factor before pulling back to a product. -/
theorem Subquotients.linear_image {S : Type*} [CommRing S] {G : ℕ → Ideal S}
    (D : Subquotients F I A B) (hk : ∀ i (x : A i), p • x = 0)
    (hX : X ∈ I) (h0 : X ∈ F 0)
    (φ : R →+* S) (hφ : ∀ i x, x ∈ F i → φ x ∈ G i) (s : ℕ) :
    (p : S) ^ s * φ X ∈ G s := by
  simpa only [map_mul, map_pow, map_natCast] using hφ s _ (D.linear hk hX h0 s)

/-- When a full block of `e` factors is needed, the remaining scalar factors
preserve the filtration level already reached. -/
theorem Subquotients.linear_pow {e : ℕ} (D : Subquotients F I A B)
    (hk : ∀ i (x : A i), (p ^ e : ℕ) • x = 0)
    (hX : X ∈ I) (h0 : X ∈ F 0) (s : ℕ) :
    (p : R) ^ s * X ∈ F (s / e) := by
  have h := D.linear hk hX h0 (s / e)
  rw [Nat.cast_pow, ← pow_mul] at h
  have h' := (F (s / e)).mul_mem_left ((p : R) ^ (s % e)) h
  rwa [← mul_assoc, ← pow_add, Nat.mod_add_div] at h'

open LensSphere31

/-- The layers in degree `b` are subquotients of the actual cyclic group
cohomology in degrees `b + i`. The assumption `0 < b` includes the first layer. -/
theorem cyclic_linear [NeZero p] {k : Type} [CommRing k] {b : ℕ} (hb : 0 < b)
    (M : ℕ → Rep k (C p))
    (D : Subquotients F I (fun i => ↥(groupCohomology (M i) (b + i))) B)
    (hX : X ∈ I) (h0 : X ∈ F 0) (s : ℕ) : (p : R) ^ s * X ∈ F s :=
  D.linear (fun i x => LensCyclic36.order_smul_eq_zero (Nat.add_pos_left hb i) x) hX h0 s

/-- For order `p ^ e`, each run of `e` scalar factors suffices for one step. -/
theorem cyclic_linear_pow [NeZero p] {e : ℕ} {k : Type} [CommRing k] {b : ℕ}
    (hb : 0 < b) (M : ℕ → Rep k (C (p ^ e)))
    (D : Subquotients F I (fun i => ↥(groupCohomology (M i) (b + i))) B)
    (hX : X ∈ I) (h0 : X ∈ F 0) (s : ℕ) : (p : R) ^ s * X ∈ F (s / e) :=
  D.linear_pow (fun i x => LensCyclic36.order_smul_eq_zero (Nat.add_pos_left hb i) x) hX h0 s

#print axioms cyclic_linear
#print axioms cyclic_linear_pow

end GrossCrossings.Directional.LensGraded36
