import GrossCrossings.Directional.QuaternionPresentation

/-!
# Pure generators from a noncommuting pair

If i = [x,y] commuted with x, then i² = [x,yi] would have zero real
part. But i is pure and nonzero, so this is impossible. Thus [x,i]
is nonzero and anticommutes with i because i² is a scalar.
-/

namespace GrossCrossings.Directional.GrossBridge

private theorem commutator_re_zero (x y : Quaternion ℝ) : (x * y - y * x).re = 0 := by
  simp only [Quaternion.re_sub, Quaternion.re_mul]
  ring

/-- Every noncommutative rational subalgebra of the Hamilton quaternions
contains two nonzero anticommuting pure elements. -/
theorem exists_pure_pair (A : Subalgebra ℚ (Quaternion ℝ))
    (hn : ∃ x ∈ A, ∃ y ∈ A, x * y ≠ y * x) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ 0 ∧ j ≠ 0 ∧ i.re = 0 ∧ j.re = 0 ∧ i * j = -(j * i) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  let i := x * y - y * x
  let j := x * i - i * x
  have hi : i ∈ A := A.sub_mem (A.mul_mem hx hy) (A.mul_mem hy hx)
  have hj : j ∈ A := A.sub_mem (A.mul_mem hx hi) (A.mul_mem hi hx)
  have hni : i ≠ 0 := sub_ne_zero.mpr hxy
  have hi0 : i.re = 0 := commutator_re_zero x y
  have hs : i * i = -(↑(Quaternion.normSq i) : Quaternion ℝ) := by
    rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hi0]
  refine ⟨i, hi, j, hj, hni, ?_, hi0, commutator_re_zero x i, ?_⟩
  · intro hz
    have hxi : x * i = i * x := sub_eq_zero.mp hz
    have he : i * i = x * (y * i) - y * i * x := by
      calc
        i * i = (x * y - y * x) * i := rfl
        _ = _ := by rw [sub_mul, mul_assoc, mul_assoc y x i, hxi, mul_assoc y i x]
    have h := commutator_re_zero x (y * i)
    rw [← he, hs] at h
    exact Quaternion.normSq_ne_zero.mpr hni (by simpa using h)
  · change i * (x * i - i * x) = -((x * i - i * x) * i)
    rw [mul_sub, sub_mul (x * i) (i * x) i, ← mul_assoc i x i, ← mul_assoc i i x,
      mul_assoc x i i, neg_sub, hs, neg_mul, mul_neg, Quaternion.coe_commutes]

end GrossCrossings.Directional.GrossBridge
