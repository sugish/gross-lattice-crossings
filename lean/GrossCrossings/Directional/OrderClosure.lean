import GrossCrossings.GrossModel

/-!
# From a quaternion multiplication table to closure of the integral span

The four columns need not be linearly independent. Both statements apply
before any test of the discriminant or of membership of the identity.
-/

namespace GrossCrossings.Directional.GrossBridge
open Matrix GrossModel

/-- Integral coordinate membership is equivalent to an explicit
integer linear combination of the columns. -/
theorem inSpan_columns_iff (f : Fin 4 → H) (a : H) :
    InSpan (columns f) a ↔ ∃ n : Fin 4 → ℤ, (∑ j, n j • f j) = a := by
  have hs (n : Fin 4 → ℤ) :
      coords (∑ j, n j • f j) = columns f *ᵥ (fun j => (n j : ℝ)) := by
    let L : H →ₗ[ℤ] (Four → ℝ) :=
      (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap.restrictScalars ℤ
    have hL (x : H) : L x = coords x := rfl
    change L (∑ j, n j • f j) = _
    rw [map_sum]
    simp only [map_zsmul]
    ext i
    simp [Matrix.mulVec, dotProduct, columns, Finset.sum_apply, hL, mul_comm]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(Quaternion.equivTuple ℝ).injective ((hs n).trans hn)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,(hs n).symm⟩

/-- A four-term membership certificate in the order of the given columns. -/
theorem inSpan_four (f : Fin 4 → H) (z0 z1 z2 z3 : ℤ) :
    InSpan (columns f) (z0 • f 0 + z1 • f 1 + z2 • f 2 + z3 • f 3) := by
  apply (inSpan_columns_iff f _).2
  exact ⟨![z0,z1,z2,z3],by simp [Fin.sum_univ_succ, add_assoc]⟩

private theorem inSpan_combination (f : Fin 4 → H) (z : Fin 4 → ℤ) (g : Fin 4 → H)
    (h : ∀ i, InSpan (columns f) (g i)) :
    InSpan (columns f) (∑ i, z i • g i) := by
  choose n hn using fun i => (inSpan_columns_iff f (g i)).mp (h i)
  apply (inSpan_columns_iff f _).2
  refine ⟨fun j => ∑ i, z i * n i j, ?_⟩
  have hs (t : Fin 4 → ℤ) (v : H) : (∑ i, t i) • v = ∑ i, t i • v :=
    by
      have hd (a b : ℤ) : (a+b) • v = a • v + b • v := add_smul a b v
      simp [Fin.sum_univ_succ, hd]
  have hm (a b : ℤ) (v : H) : (a*b) • v = a • b • v := mul_smul a b v
  simp only [hs, hm]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hn]

/-- Checking the sixteen products suffices for all products of elements
of the integral span. The order of the factors is preserved throughout. -/
theorem inSpan_mul_of_table (f : Fin 4 → H)
    (h : ∀ i j, InSpan (columns f) (f i * f j)) :
    ∀ a b, InSpan (columns f) a → InSpan (columns f) b → InSpan (columns f) (a*b) := by
  intro a b ha hb
  obtain ⟨m,rfl⟩ := (inSpan_columns_iff f a).mp ha
  obtain ⟨n,rfl⟩ := (inSpan_columns_iff f b).mp hb
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc]
  simp only [Finset.mul_sum, mul_smul_comm]
  exact inSpan_combination f m _ fun i => inSpan_combination f n _ (h i)

end GrossCrossings.Directional.GrossBridge
