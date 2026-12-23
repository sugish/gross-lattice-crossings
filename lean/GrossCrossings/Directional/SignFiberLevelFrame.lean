import GrossCrossings.Directional.SignFiberLevelIndex
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# The finite adelic frame

The finite adele ring of ℚ is represented explicitly as the restricted
product of ℚₚ with respect to ℤₚ. The same rational P is used at all
finite places. This removes the choice of an invertible representative
from the level estimate for the translated test.
-/

namespace GrossCrossings.Directional.SignFiberLevelFrame

open GrossCrossings.Directional.SignFiberLevel
open GrossCrossings.Directional.SignFiberLevelIndex

section RationalFrame

/-- In the second content the rational representative is half the integral one. -/
def rationalFrame (four : Bool) (s : ℕ) : Mat ℚ :=
  if four then P (1/2) ((s : ℚ)/2) else P 0 (2*(s : ℚ))

def scale (four : Bool) : ℚ := if four then 2⁻¹ else 1

theorem rationalFrame_unit (four : Bool) {s : ℕ} (hs : s ≠ 0) :
    IsUnit (rationalFrame four s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  cases four <;> simp only [rationalFrame, Bool.false_eq_true, if_false, if_true, det_P] <;>
    positivity

variable {S : Type*} [CommRing S]

/-- Scalar changes are compatible with the two maps into a common ring. -/
theorem frame_image (f : Integral →+* S) (j : ℚ →+* S) (four : Bool) (s : ℕ) :
    j.mapMatrix (rationalFrame four s) =
      j (scale four) • f.mapMatrix (frame four (s : Integral)) := by
  have he : j.mapMatrix (frame four (s : ℚ)) = f.mapMatrix (frame four (s : Integral)) := by
    ext i l
    change j (frame four (s : ℚ) i l) = f (frame four (s : Integral) i l)
    cases four <;> fin_cases i <;> fin_cases l <;> simp [frame, P, map_ofNat]
  have h : rationalFrame four s = scale four • frame four (s : ℚ) :=
    order_scale (RingHom.id ℚ) four s (by norm_num)
  rw [h, ← he]
  ext i l
  exact map_mul j _ _

noncomputable def frameUnit (j : ℚ →+* S) (four : Bool) (s : ℕ) (hs : s ≠ 0) : (Mat S)ˣ :=
  ((rationalFrame_unit four hs).map j.mapMatrix).unit

end RationalFrame

section FiniteAdeles

open scoped RestrictedProduct

abbrev Completion (p : Nat.Primes) := @Padic p.val ⟨p.property⟩

noncomputable abbrev localRing (p : Nat.Primes) : Subring (Completion p) :=
  @PadicInt.subring p.val ⟨p.property⟩

noncomputable abbrev Adeles := Πʳ p : Nat.Primes, [Completion p, localRing p]

noncomputable def localInclusion (p : Nat.Primes) : Local p →+* Completion p :=
  @PadicInt.Coe.ringHom p.val ⟨p.property⟩

/-- The integral lattice of the finite adele ring. -/
noncomputable def integralMap : Integral →+* Adeles where
  toFun x := ⟨fun p => localInclusion p (x p), .of_forall fun p => (x p).property⟩
  map_one' := DFunLike.ext _ _ fun p => map_one (localInclusion p)
  map_mul' x y := DFunLike.ext _ _ fun p => map_mul (localInclusion p) (x p) (y p)
  map_zero' := DFunLike.ext _ _ fun p => map_zero (localInclusion p)
  map_add' x y := DFunLike.ext _ _ fun p => map_add (localInclusion p) (x p) (y p)

theorem integralMap_injective : Function.Injective integralMap := by
  intro x y h
  funext p
  exact Subtype.ext (DFunLike.congr_fun h p)

/-- A rational scalar has only finitely many nonintegral components. -/
theorem rational_integral (q : ℚ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, (q : Completion p) ∈ localRing p := by
  rw [Filter.eventually_cofinite]
  have h : {p : Nat.Primes | p.val ∈ q.den.primeFactors}.Finite :=
    q.den.primeFactors.finite_toSet.preimage (f := fun p : Nat.Primes => p.val)
      Subtype.val_injective.injOn
  refine h.subset ?_
  intro p hp
  by_contra hn
  have hd : ¬ p.val ∣ q.den := fun hdiv =>
    hn (Nat.mem_primeFactors.mpr ⟨p.property, hdiv, q.den_ne_zero⟩)
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact hp (Padic.norm_rat_le_one (p := p.val) (q := q) hd)

/-- The diagonal rational embedding into the restricted product. -/
noncomputable def diagonal : ℚ →+* Adeles where
  toFun q := ⟨fun p => (q : Completion p), rational_integral q⟩
  map_one' := DFunLike.ext _ _ fun p => map_one (Rat.castHom (Completion p))
  map_mul' x y := DFunLike.ext _ _ fun p => map_mul (Rat.castHom (Completion p)) x y
  map_zero' := DFunLike.ext _ _ fun p => map_zero (Rat.castHom (Completion p))
  map_add' x y := DFunLike.ext _ _ fun p => map_add (Rat.castHom (Completion p)) x y

end FiniteAdeles

/-- The finite adelic component of P is a unit in both contents. -/
noncomputable def adelicFrame (four : Bool) (s : ℕ) (hs : s ≠ 0) : (Mat Adeles)ˣ :=
  frameUnit diagonal four s hs

theorem adelicFrame_scale (four : Bool) (s : ℕ) (hs : s ≠ 0) :
    (adelicFrame four s hs : Mat Adeles) =
      diagonal (scale four) • integralMap.mapMatrix (frame four (s : Integral)) :=
  frame_image integralMap diagonal four s

/-- Conjugation by the actual rational matrix at all finite places, including 2. -/
theorem adelic_conjugate (four : Bool) {s k : ℕ} (hs : s ≠ 0)
    (u : (Mat Integral)ˣ) (hu : AtLevel (8*(k : Integral)*s) u) :
    ∃ v : (Mat Integral)ˣ, AtLevel (4*(k : Integral)) v ∧
      (adelicFrame four s hs)⁻¹ * ambient integralMap u * adelicFrame four s hs =
        ambient integralMap v := by
  obtain ⟨v, hv, he⟩ := gross_transfer four (s : Integral) (k : Integral) u hu
  have h : ambient integralMap u * adelicFrame four s hs =
      adelicFrame four s hs * ambient integralMap v := by
    apply Units.ext
    change integralMap.mapMatrix (u : Mat Integral) * (adelicFrame four s hs : Mat Adeles) =
      (adelicFrame four s hs : Mat Adeles) * integralMap.mapMatrix (v : Mat Integral)
    rw [adelicFrame_scale, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, he, map_mul]
  exact ⟨v, hv, by rw [mul_assoc, h, inv_mul_cancel_left]⟩

/-- The finite part of the level cost on any space carrying a right action.
No choice of a representative or of a local inclusion is needed. -/
theorem adelic_cost {X Y : Type*} (four : Bool) {k s : ℕ} (hk : 0 < k) (hs : s ≠ 0)
    (hd : s^2 ∣ k) {β : ℝ} (hβ : 0 ≤ β)
    (act : X → (Mat Adeles)ˣ → X) (h1 : ∀ x, act x 1 = x)
    (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Φ : X → Y) (hΦ : ∀ x v, AtLevel (4*(k : Integral)) v → Φ (act x (ambient integralMap v)) = Φ x) :
    let H := stabilizer integralMap act h1 hact (fun x => Φ (act x (adelicFrame four s hs)))
    0 < H.index ∧ H.index ≤ (8*k*s)^4 ∧
      (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(6*β) ∧
      (Squarefree k → (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(4*β)) :=
  translated_cost hk hd hβ integralMap four _ _ (adelicFrame_scale four s hs) act h1 hact Φ hΦ

end GrossCrossings.Directional.SignFiberLevelFrame
