import GrossCrossings.Directional.GrossAnisotropy
import GrossCrossings.Directional.OrderSymbolGram

/-!
# Local norm forms in the rational symbol basis

Both the basis change and its inverse are rational. Mapping both
matrices to a characteristic-zero field preserves the nonzero-vector
condition in the isotropy test, including at the dyadic place.
-/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel OrderSubring

variable {a b : ℕ} {Y : Matrix Four Four ℚ}

/-- The factor of two on the trace form is harmless in any field
of characteristic zero. No integrality of the new coordinates is used. -/
theorem symbol_trace_isotropic_iff (K : Type*) [Field K] [CharZero K]
    {T : Matrix Four Four ℤ} (hY : Y.det ≠ 0)
    (hgram : Y.transpose * (T.map (fun z => (z : ℚ))) * Y =
      Matrix.diagonal ![2, 2*(a : ℚ), 2*(b : ℚ), 2*(a : ℚ)*b]) :
    (∃ w : Four → K, w ≠ 0 ∧
      w 0^2 + (a : K)*w 1^2 + (b : K)*w 2^2 + (a : K)*(b : K)*w 3^2 = 0)
      ↔ ∃ x : Four → K, x ≠ 0 ∧ x ⬝ᵥ (T.map (fun z => (z : K)) *ᵥ x) = 0 := by
  let f := Rat.castHom K
  let A := Y.map f
  let B := (Y⁻¹).map f
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have hBA (x : Four → K) : B *ᵥ (A *ᵥ x) = x := by
    dsimp only [A, B]
    rw [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul Y hu,
      Matrix.map_one _ (map_zero f) (map_one f), one_mulVec]
  have hAB (x : Four → K) : A *ᵥ (B *ᵥ x) = x := by
    dsimp only [A, B]
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv Y hu,
      Matrix.map_one _ (map_zero f) (map_one f), one_mulVec]
  let D : Matrix Four Four ℚ := diagonal ![2, 2*(a : ℚ), 2*(b : ℚ), 2*(a : ℚ)*b]
  have ht : (T.map (fun z => (z : ℚ))).map f = T.map (fun z => (z : K)) := by
    ext i j
    simp [f]
  have hc : D.map f = Aᵀ * T.map (fun z => (z : K)) * A := by
    dsimp only [D, A]
    rw [← hgram, Matrix.map_mul, Matrix.map_mul, ht, transpose_map]
  have hdiag (w : Four → K) :
      w ⬝ᵥ (D.map f *ᵥ w) =
      2 * (w 0^2 + (a : K)*w 1^2 + (b : K)*w 2^2 + (a : K)*(b : K)*w 3^2) := by
    simp [D, f, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal_apply]
    ring
  have he (w : Four → K) :
      (A *ᵥ w) ⬝ᵥ (T.map (fun z => (z : K)) *ᵥ (A *ᵥ w)) =
      2 * (w 0^2 + (a : K)*w 1^2 + (b : K)*w 2^2 + (a : K)*(b : K)*w 3^2) := by
    rw [← hdiag, hc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm]
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨A *ᵥ w, ?_, by rw [he, h, mul_zero]⟩
    intro hz
    apply hw
    rw [← hBA w, hz, mulVec_zero]
  · rintro ⟨x,hx,h⟩
    refine ⟨B *ᵥ x, ?_, ?_⟩
    · intro hz
      apply hx
      rw [← hAB x, hz, mulVec_zero]
    · have hz := he (B *ᵥ x)
      rw [hAB, h] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)

variable {p : ℕ} {S : Subring H}

/-- In the real symbol algebra the norm has no nontrivial zero. -/
theorem symbol_anisotropic_real (hp : 0 < p) (O : TraceBasis p S)
    {a b : ℕ} {Y : Matrix Four Four ℚ} (hY : Y.det ≠ 0)
    (hgram : Y.transpose * (O.T.map (fun z => (z : ℚ))) * Y =
      Matrix.diagonal ![2, 2*(a : ℚ), 2*(b : ℚ), 2*(a : ℚ)*b]) :
    ¬ ∃ w : Four → ℝ, w ≠ 0 ∧
      w 0^2 + (a : ℝ)*w 1^2 + (b : ℝ)*w 2^2 + (a : ℝ)*(b : ℝ)*w 3^2 = 0 :=
  fun h => order_anisotropic_real hp O ((symbol_trace_isotropic_iff ℝ hY hgram).mp h)

variable [Fact p.Prime]

/-- At finite places the same rational symbol has a nontrivial
norm zero exactly away from the discriminant prime. -/
theorem symbol_isotropic_padic_iff (hs : 138240 ≤ p) (O : TraceBasis p S)
    {a b : ℕ} {Y : Matrix Four Four ℚ} (hY : Y.det ≠ 0)
    (hgram : Y.transpose * (O.T.map (fun z => (z : ℚ))) * Y =
      Matrix.diagonal ![2, 2*(a : ℚ), 2*(b : ℚ), 2*(a : ℚ)*b])
    (l : ℕ) [Fact l.Prime] :
    (∃ w : Four → ℚ_[l], w ≠ 0 ∧
      w 0^2 + (a : ℚ_[l])*w 1^2 + (b : ℚ_[l])*w 2^2 + (a : ℚ_[l])*(b : ℚ_[l])*w 3^2 = 0)
      ↔ l ≠ p :=
  (symbol_trace_isotropic_iff ℚ_[l] hY hgram).trans (order_isotropic_padic_iff hs O)

/-- One presentation, with its two generators in the order, simultaneously
diagonalizes the trace form and gives all local norm tests. -/
theorem order_symbol_local (hs : 138240 ≤ p) (O : TraceBasis p S) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    ∃ e : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H),
      (e ⟨0,1,0,0⟩ : H) ∈ S ∧ (e ⟨0,0,1,0⟩ : H) ∈ S ∧
      (e ⟨0,1,0,0⟩ : H).re = 0 ∧ (e ⟨0,0,1,0⟩ : H).re = 0 ∧
      ∃ Y : Matrix Four Four ℚ, Y.det ≠ 0 ∧
        Y.transpose * (O.T.map (fun z => (z:ℚ))) * Y =
          Matrix.diagonal ![2,2*(a:ℚ),2*(b:ℚ),2*(a:ℚ)*b] ∧
        (¬ ∃ w : Four → ℝ, w ≠ 0 ∧
          w 0^2 + (a : ℝ)*w 1^2 + (b : ℝ)*w 2^2 + (a : ℝ)*(b : ℝ)*w 3^2 = 0) ∧
        ∀ (l : ℕ) [Fact l.Prime],
          (∃ w : Four → ℚ_[l], w ≠ 0 ∧
            w 0^2 + (a : ℚ_[l])*w 1^2 + (b : ℚ_[l])*w 2^2 +
              (a : ℚ_[l])*(b : ℚ_[l])*w 3^2 = 0) ↔ l ≠ p := by
  have hp : 0 < p := by omega
  obtain ⟨a,b,ha,hb,e,hi,hj,hi0,hj0,Y,hY,hgram⟩ := order_symbol_gram hp O
  refine ⟨a,b,ha,hb,e,hi,hj,hi0,hj0,Y,hY,hgram,
    symbol_anisotropic_real hp O hY hgram, ?_⟩
  intro l hl
  exact symbol_isotropic_padic_iff hs O hY hgram l

end GrossCrossings.Directional.GrossBridge
