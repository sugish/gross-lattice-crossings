import GrossCrossings.OrderPresentation
import Mathlib.LinearAlgebra.Basis.Defs

/-! Construction from a quaternion subring with a genuine integral basis. -/

namespace GrossCrossings.OrderSubring

open Matrix GrossModel OrderGram OrderPresentation

noncomputable section

def basisMatrix {S : Subring H} (b : Module.Basis Four ℤ S) : Matrix Four Four ℝ :=
  columns (fun i => (b i : H))

private theorem coords_sum (q : Four → H) (n : Four → ℤ) :
    coords (∑ j, n j • q j) = columns q *ᵥ (fun j => (n j : ℝ)) := by
  let f : H →ₗ[ℤ] (Four → ℝ) :=
    (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap.restrictScalars ℤ
  have hf (a : H) : f a = coords a := rfl
  change f (∑ j, n j • q j) = _
  rw [map_sum]
  simp only [map_zsmul]
  ext i
  simp [Matrix.mulVec, dotProduct, columns, Finset.sum_apply, hf, mul_comm]

/-- Coordinate membership is the ordinary membership of the supplied
subring, so the multiplication hypothesis follows from its ring structure. -/
theorem inSpan_basisMatrix_iff {S : Subring H} (b : Module.Basis Four ℤ S) (a : H) :
    InSpan (basisMatrix b) a ↔ a ∈ S := by
  constructor
  · rintro ⟨n, hn⟩
    have heq : (∑ j, n j • (b j : H)) = a := by
      apply (Quaternion.equivTuple ℝ).injective
      exact (coords_sum (fun i => (b i : H)) n).trans hn
    rw [← heq]
    exact S.sum_mem fun j _ => S.zsmul_mem (b j).property _
  · intro ha
    let aS : S := ⟨a,ha⟩
    refine ⟨fun j => b.repr aS j, ?_⟩
    rw [basisMatrix, ← coords_sum]
    have h := congrArg (fun x : S => (x : H)) (b.sum_repr aS)
    have h' : (∑ j, b.repr aS j • (b j : H)) = a := by
      simpa using h
    rw [h']

/-- A subring having a quaternion order basis starting with 1 and integral
reduced trace matrix of determinant p² supplies the data required by the
Gross Gram and amplification theorems. -/
def ofSubring {p : ℕ} (S : Subring H) (b : Module.Basis Four ℤ S)
    (h1 : (b 0 : H) = 1) (T : Matrix Four Four ℤ)
    (hT : T.map (fun z => (z : ℝ)) = traceGram (basisMatrix b))
    (hd : T.det = (p : ℤ)^2) : IntegralOrderBasis p where
  B := basisMatrix b
  T := T
  trace_eq := hT
  first_real := by change (b 0 : H).re = 1; rw [h1]; rfl
  first_pure i := by fin_cases i <;> simp [basisMatrix, columns, h1, coords] <;> rfl
  discriminant := hd
  mul_mem a c ha hc := (inSpan_basisMatrix_iff _ _).2
    (S.mul_mem ((inSpan_basisMatrix_iff _ _).1 ha) ((inSpan_basisMatrix_iff _ _).1 hc))

/-- The finite rank/discriminant conditions on an actual embedded order. -/
structure TraceBasis (p : ℕ) (S : Subring H) where
  basis : Module.Basis Four ℤ S
  first_eq_one : (basis 0 : H) = 1
  T : Matrix Four Four ℤ
  trace_eq : T.map (fun z => (z : ℝ)) = traceGram (basisMatrix basis)
  discriminant : T.det = (p : ℤ)^2

def TraceBasis.toOrderBasis {p : ℕ} {S : Subring H} (O : TraceBasis p S) :
    IntegralOrderBasis p := ofSubring S O.basis O.first_eq_one O.T O.trace_eq O.discriminant

/-- The norm multiplicity counts distinct Gross quaternions; it is
independent of the basis, and distinct scalar lifts are not overcounted. -/
def reps (S : Subring H) (n : ℕ) : ℕ :=
  Nat.card {z : {z : H // ∃ a ∈ S, gross a = z} // Quaternion.normSq z.val = (n : ℝ)}

theorem reps_basis {S : Subring H} (b : Module.Basis Four ℤ S) (n : ℕ) :
    Lemma52.reps (basisMatrix b) n = reps S n := by
  let e : Lemma52.GrossPoints (basisMatrix b) ≃ {z : H // ∃ a ∈ S, gross a = z} :=
    Equiv.subtypeEquivRight (fun _ => by simp only [inSpan_basisMatrix_iff])
  exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

/-- Intrinsic subring version of Lemma 5.2.  Only the input bases carry
coordinates. All hypotheses about lengths and all representation counts
refer to the Gross projections of the two given subrings themselves. -/
theorem amplify_subrings {p d n₀ : ℕ} {S S' : Subring H}
    (O : TraceBasis p S) (O' : TraceBasis p S')
    (hp : p.Prime) (h100 : 100 < p) (hd : 0 < d) (hsmall : d^4 ≤ p)
    (hv : ∃ a ∈ S, Quaternion.normSq (gross a) = (d : ℝ))
    (hv' : ∃ b ∈ S', Quaternion.normSq (gross b) = (d : ℝ))
    (hn₀ : n₀ ≤ 6*p) (h₀ : reps S' n₀ < reps S n₀) :
    (1/2 : ℝ) * Real.sqrt ((p : ℝ)/d) <
      ((Finset.Icc 1 (7*p)).filter (fun n => reps S' n < reps S n)).card := by
  obtain ⟨a,ha,hn⟩ := hv
  obtain ⟨b,hb,hn'⟩ := hv'
  have hz : ∃ z : Lemma52.GrossPoints (basisMatrix O.basis),
      Quaternion.normSq z.val = (d : ℝ) :=
    ⟨⟨gross a, a, (inSpan_basisMatrix_iff _ _).2 ha, rfl⟩, hn⟩
  have hz' : ∃ z : Lemma52.GrossPoints (basisMatrix O'.basis),
      Quaternion.normSq z.val = (d : ℝ) :=
    ⟨⟨gross b, b, (inSpan_basisMatrix_iff _ _).2 hb, rfl⟩, hn'⟩
  have eq₁ (n : ℕ) : Lemma52.reps O.toOrderBasis.B n = reps S n := reps_basis O.basis n
  have eq₂ (n : ℕ) : Lemma52.reps O'.toOrderBasis.B n = reps S' n := reps_basis O'.basis n
  have hstart : Lemma52.reps O'.toOrderBasis.B n₀ < Lemma52.reps O.toOrderBasis.B n₀ := by
    simpa only [eq₁, eq₂] using h₀
  simpa only [eq₁, eq₂] using amplify_from_trace_bases O.toOrderBasis O'.toOrderBasis
    hp h100 hd hsmall hz hz' hn₀ hstart

end
end GrossCrossings.OrderSubring
