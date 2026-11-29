import GrossCrossings.Orders
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.StdBasis

/-! Explicit embeddings of the four integral orders into the same rational
quaternion algebra with Hilbert symbol `(-15,-p)`. -/

namespace GrossCrossings.Ambient

open Orders

/-- The generators square to `-15` and `-p`, and anticommute. -/
abbrev AlgebraAt (p : ℤ) := QuaternionAlgebra ℚ (-15) 0 (-(p : ℚ))

/-- Completing squares in the ternary Clifford input, before taking its even part. -/
theorem ternary_diagonalization (c u v : ℤ) (x y z : ℚ) :
    x^2 + 4*y^2 + c*z^2 + u*y*z + v*z*x + x*y =
      (x + y/2 + v*z/2)^2 + (15/4)*(y+(2*(u:ℚ)-v)*z/15)^2 +
      (redDisc c u v : ℚ)/15*z^2 := by
  simp [redDisc]
  ring

/-- Rational change from the even Clifford basis to the basis `1,I,J,IJ`.
The Gram--Schmidt diagonal of the ternary form is `1,15/4,p/15`. -/
def coordinates (p u v : ℤ) (a : Fin 4 → ℚ) : AlgebraAt p :=
  ⟨a 0 + (u*a 1 + v*a 2 + a 3)/2,
   ((u-8*(v:ℚ))*a 1 + (v-2*(u:ℚ))*a 2 + 15*a 3)/30,
   a 1/2, (a 1-2*a 2)/30⟩

private def recover {p : ℤ} (u v : ℤ) (q : AlgebraAt p) : Fin 4 → ℚ :=
  let i := 2*q.imJ
  let j := q.imJ-15*q.imK
  let k := 2*q.imI-((u-8*(v:ℚ))*i + (v-2*(u:ℚ))*j)/15
  ![q.re-(u*i+v*j+k)/2, i, j, k]

/-- Every ambient rational quaternion has unique rational Clifford coordinates. -/
def coordinateEquiv (p u v : ℤ) : (Fin 4 → ℚ) ≃ₗ[ℚ] AlgebraAt p where
  toFun := coordinates p u v
  invFun := recover u v
  left_inv a := by
    ext j
    fin_cases j <;> simp [coordinates, recover] <;> ring
  right_inv q := by
    apply QuaternionAlgebra.ext <;> simp [coordinates, recover] <;> ring
  map_add' a b := by
    apply QuaternionAlgebra.ext <;> simp [coordinates] <;> ring
  map_smul' t a := by
    apply QuaternionAlgebra.ext <;> simp [coordinates, smul_eq_mul] <;> ring

@[simp] theorem coordinateEquiv_apply (p u v : ℤ) (a : Fin 4 → ℚ) :
    coordinateEquiv p u v a = coordinates p u v a := rfl

def integralCoordinates (a : Elem) : Fin 4 → ℚ := ![(a.s:ℚ), a.i, a.j, a.k]

def embed (p u v : ℤ) (a : Elem) : AlgebraAt p :=
  coordinates p u v (integralCoordinates a)

theorem embed_injective (p u v : ℤ) : Function.Injective (embed p u v) := by
  intro a b hab
  have h := (coordinateEquiv p u v).injective hab
  have hs := congrFun h 0
  have hi := congrFun h 1
  have hj := congrFun h 2
  have hk := congrFun h 3
  exact Elem.ext (by simpa [integralCoordinates] using hs)
    (by simpa [integralCoordinates] using hi)
    (by simpa [integralCoordinates] using hj)
    (by simpa [integralCoordinates] using hk)

theorem embed_scalar (p u v t : ℤ) :
    embed p u v (scalar t) = algebraMap ℚ (AlgebraAt p) (t : ℚ) := by
  apply QuaternionAlgebra.ext <;> simp [embed, coordinates, integralCoordinates, scalar]

theorem embed_add (p u v : ℤ) (a b : Elem) :
    embed p u v (add a b) = embed p u v a + embed p u v b := by
  apply QuaternionAlgebra.ext <;> simp [embed, coordinates, integralCoordinates, add] <;> ring

theorem embed_scale (p u v t : ℤ) (a : Elem) :
    embed p u v (scale t a) = (t : ℚ) • embed p u v a := by
  apply QuaternionAlgebra.ext <;>
    simp [embed, coordinates, integralCoordinates, scale, smul_eq_mul] <;> ring

set_option maxHeartbeats 1500000 in
theorem embed_mul {p c u v : ℤ} (hp : redDisc c u v = p) (a b : Elem) :
    embed p u v (mul c u v a b) = embed p u v a * embed p u v b := by
  subst p
  apply QuaternionAlgebra.ext
  all_goals first
    | rw [QuaternionAlgebra.re_mul]
    | rw [QuaternionAlgebra.imI_mul]
    | rw [QuaternionAlgebra.imJ_mul]
    | rw [QuaternionAlgebra.imK_mul]
  all_goals
    simp [embed, coordinates, integralCoordinates, mul, redDisc]
    ring

theorem embed_conj (p u v : ℤ) (a : Elem) :
    embed p u v (conj u v a) = star (embed p u v a) := by
  apply QuaternionAlgebra.ext <;>
    simp [embed, coordinates, integralCoordinates, conj] <;> ring

theorem embed_norm {p c u v : ℤ} (hp : redDisc c u v = p) (a : Elem) :
    ((embed p u v a) * star (embed p u v a)).re = (norm c u v a : ℚ) := by
  rw [← embed_conj, ← embed_mul hp, mul_conj_self, embed_scalar]
  rfl

/-- The image is a subring of the ambient quaternion algebra. -/
def orderImage {p c u v : ℤ} (hp : redDisc c u v = p) : Subring (AlgebraAt p) where
  carrier := Set.range (embed p u v)
  zero_mem' := ⟨scalar 0, by simpa using embed_scalar p u v 0⟩
  one_mem' := ⟨scalar 1, by simpa using embed_scalar p u v 1⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, embed_add _ _ _ a b⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, embed_mul hp a b⟩
  neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨_, by simpa using embed_scale p u v (-1) a⟩

theorem span_integralRange (p u v : ℤ) :
    Submodule.span ℚ (Set.range (embed p u v)) = ⊤ := by
  let b := (Pi.basisFun ℚ (Fin 4)).map (coordinateEquiv p u v)
  rw [← b.span_eq]
  apply le_antisymm (le_top.trans_eq b.span_eq.symm)
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨if i=0 then 1 else 0, if i=1 then 1 else 0,
            if i=2 then 1 else 0, if i=3 then 1 else 0⟩, ?_⟩
  change coordinates p u v _ = coordinates p u v ((Pi.basisFun ℚ (Fin 4)) i)
  congr 1
  ext j
  fin_cases i <;> fin_cases j <;> simp [integralCoordinates, Pi.basisFun_apply]

/-- Each pair of rows with a common prime parameter lives in one rational algebra.
The conclusion records the two actual subrings in the same type. -/
def familyOrder {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) : Subring (AlgebraAt p) :=
  orderImage ((family_redDisc f k).trans hp)

theorem familyOrder_span {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    Submodule.span ℚ (familyOrder f k hp : Set (AlgebraAt p)) = ⊤ :=
  span_integralRange p f.u f.v

theorem mem_familyOrder_iff {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p)
    (q : AlgebraAt p) :
    q ∈ familyOrder f k hp ↔ ∃ a : Elem, embed p f.u f.v a = q := Iff.rfl

theorem coordinates_mem_familyOrder_iff {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p)
    (a : Fin 4 → ℚ) : coordinates p f.u f.v a ∈ familyOrder f k hp ↔
      ∀ i, ∃ n : ℤ, a i = n := by
  rw [mem_familyOrder_iff]
  constructor
  · rintro ⟨e, he⟩
    have h := (coordinateEquiv p f.u f.v).injective he
    intro i
    refine ⟨(![e.s, e.i, e.j, e.k] : Fin 4 → ℤ) i, ?_⟩
    rw [← h]
    fin_cases i <;> rfl
  · intro h
    obtain ⟨a0,h0⟩ := h 0
    obtain ⟨a1,h1⟩ := h 1
    obtain ⟨a2,h2⟩ := h 2
    obtain ⟨a3,h3⟩ := h 3
    refine ⟨⟨a0,a1,a2,a3⟩, congrArg (coordinates p f.u f.v) ?_⟩
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm

/-- Ring equivalence from integral Clifford coordinates to the embedded order. -/
noncomputable def familyOrderEquiv {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    RingModel (f.c k) f.u f.v ≃+* familyOrder f k hp where
  toEquiv := Equiv.ofInjective (embed p f.u f.v) (embed_injective p f.u f.v)
  map_add' a b := Subtype.ext (embed_add p f.u f.v a b)
  map_mul' a b := Subtype.ext (embed_mul ((family_redDisc f k).trans hp) a b)

@[simp] theorem familyOrderEquiv_apply {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p)
    (a : RingModel (f.c k) f.u f.v) :
    ((familyOrderEquiv f k hp a : familyOrder f k hp) : AlgebraAt p) = embed p f.u f.v a := rfl

end GrossCrossings.Ambient
