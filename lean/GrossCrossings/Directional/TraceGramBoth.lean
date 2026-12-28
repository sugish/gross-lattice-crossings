import GrossCrossings.Directional.TraceGramSmall

/-! # The same denominator controls both off-diagonal entries -/

namespace GrossCrossings.Directional.TraceGram
open Matrix

theorem signed_transpose {Q : MQ} (hs : signedPermutation Qᵀ) : signedPermutation Q := by
  rcases hs with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · exact Or.inl ⟨h1,h2,h4,h3⟩
  · exact Or.inr ⟨h2,h1,h3,h4⟩

theorem first_row_num {Q : MQ} {y d : ℤ} (ho : Qᵀ * Q = 1)
    (hy : Q 1 0 = (y:ℚ)/d) : ∃ z : ℤ, Q 0 1 = (z:ℚ)/d := by
  have hor : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp ho
  have hr := first_column_unit hor
  simp only [transpose_apply] at hr
  have hsq : (Q 0 1)^2 = (Q 1 0)^2 := by linarith only [hr,first_column_unit ho]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact ⟨y, h.trans hy⟩
  · exact ⟨-y, by rw [h,hy,Int.cast_neg,neg_div]⟩

theorem signed_or_both_small {Q : MQ} {a b u a' b' u' x y d : ℤ} {H L : ℝ}
    (ho : Qᵀ * Q = 1)
    (hc : Q * overQ (binary a b u) * Qᵀ = overQ (binary a' b' u'))
    (hd : 0 < d) (hx : Q 0 0 = (x:ℚ)/d) (hy : Q 1 0 = (y:ℚ)/d)
    (ha : |(a:ℝ)-b| ≤ H) (hb : |(a':ℝ)-b'| ≤ H) (hl : (d:ℝ) ≤ L) :
    signedPermutation Q ∨ (|(u:ℝ)| ≤ H*L ∧ |(u':ℝ)| ≤ H*L) := by
  have hor : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp ho
  have hc' : Qᵀ * overQ (binary a' b' u') * Q = overQ (binary a b u) := by
    rw [← hc, ← Matrix.mul_assoc Qᵀ (Q * overQ (binary a b u)) Qᵀ,
      ← Matrix.mul_assoc Qᵀ Q (overQ (binary a b u)), ho, Matrix.one_mul,
      Matrix.mul_assoc, ho, Matrix.mul_one]
  have hct : (Qᵀ)ᵀ * overQ (binary a b u) * Qᵀ = overQ (binary a' b' u') := by
    rw [transpose_transpose, hc]
  obtain ⟨z,hz⟩ := first_row_num ho hy
  rcases signed_or_small ho hc' hd hx hy hb ha hl with hs | hu'
  · exact Or.inl hs
  rcases signed_or_small (x := x) (y := z) hor hct hd hx hz ha hb hl with hs | hu
  · exact Or.inl (signed_transpose hs)
  · exact Or.inr ⟨hu,hu'⟩

end GrossCrossings.Directional.TraceGram
