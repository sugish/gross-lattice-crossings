import GrossCrossings.Directional.AxisObstruction
import GrossCrossings.Directional.RelatedReduction
import GrossCrossings.Directional.PolarAnisotropy

/-!
# From a centered axis to anisotropy over the p-adic field

The elementary bounds for the centered binary block put its determinant
and leading coefficient strictly between zero and p. The local sign on
that axis then applies to the reduced model. Its integral change of basis
transports the conclusion back to the original form.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge

private theorem small_axis {p k d g t : ℤ} (hp : 6 ≤ p) (hk : 0 < k)
    (hd : 3*k^2 ≤ d) (hg : d ≤ g) (ht : 0 ≤ t) (ht' : 2*t ≤ d)
    (he : d*g = 4*p*k+t^2) :
    0 < d ∧ d < p ∧ k < p := by
  have h₁ : 3*k ≤ d := by nlinarith
  have hd₀ : 0 < d := by omega
  have h₂ : 4*t^2 ≤ d^2 := by nlinarith
  have h₃ : 3*d^2 ≤ 16*p*k := by
    linarith only [he, h₂, mul_le_mul_of_nonneg_left hg hd₀.le]
  have hdp : d < p := by
    by_contra! hi
    have h₆ : 6*k ≤ d := by
      by_cases h : k = 1
      · omega
      · have h₂k : 2 ≤ k := by omega
        nlinarith only [h₂k, hd]
    linarith only [h₃, mul_le_mul_of_nonneg_left h₆ hd₀.le,
      mul_le_mul_of_nonneg_right hi hk.le, mul_pos hk hd₀]
  exact ⟨hd₀, hdp, by omega⟩

/-- The inverse over the integers gives a left inverse after base change. -/
private theorem transport_axis {F : Type} [CommRing F] {M N : Mat}
    (hr : Related M N) {a : F} {x : Fin 3 → F}
    (hM : ∀ y : Fin 3 → F, a^2 + y ⬝ᵥ (M.adjugate.map (fun z => (z : F)) *ᵥ y) = 0 →
      a = 0 ∧ y = 0)
    (h : a^2 + x ⬝ᵥ (N.adjugate.map (fun z => (z : F)) *ᵥ x) = 0) :
    a = 0 ∧ x = 0 := by
  obtain ⟨R, hu, e⟩ := hr
  let f := Int.castRingHom F
  change a^2 + x ⬝ᵥ (N.adjugate.map f *ᵥ x) = 0 at h
  rw [e, Matrix.map_mul, Matrix.map_mul, transpose_map, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h
  obtain ⟨ha, hx⟩ := hM (R.map f *ᵥ x) h
  change R.map f *ᵥ x = 0 at hx
  have hI : (R⁻¹).map f * R.map f = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul R hu]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  refine ⟨ha, ?_⟩
  simpa only [mulVec_mulVec, hI, one_mulVec, mulVec_zero] using
    congrArg (fun y => (R⁻¹).map f *ᵥ y) hx

/-- Anisotropy of the scalar square plus the adjugate quadratic form
for every admissible matrix in the large-prime range. -/
theorem admissible_anisotropic {p : ℕ} [Fact p.Prime] {N : Mat}
    (hs : 138240 ≤ p) (hN : Admissible p N)
    {x : Fin 3 → ℚ_[p]} {a : ℚ_[p]}
    (h : a^2 + x ⬝ᵥ (N.adjugate.map (fun z => (z : ℚ_[p])) *ᵥ x) = 0) :
    a = 0 ∧ x = 0 := by
  obtain ⟨c,k,W,b,v,u,hdet,hr,hk,hkb,hw,hw',ht,ht',_,hg⟩ :=
    related_centered (by omega) hN
  have he : (4*k*b-W^2)*(4*k*c-v^2) = 4*(p:ℤ)*k+(W*v-2*k*u)^2 := by
    simp only [polar, det_fin_three, Matrix.of_apply, Matrix.cons_val] at hdet
    linear_combination 2*k*hdet
  have hl : 3*k^2 ≤ 4*k*b-W^2 := by
    linarith only [pow_le_pow_left₀ hw hw' 2, mul_le_mul_of_nonneg_left hkb hk.le]
  obtain ⟨hd,hdp,hkp⟩ := small_axis (by omega) hk hl hg ht ht' he
  have hm : Admissible p (polar c k W b v u) := by
    refine ⟨hdet, ⟨c,k,W,b,v,u,rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · change 0 < 2*k
      omega
    · simp only [polar, adjugate_fin_three, Matrix.of_apply, Matrix.cons_val]
      linarith only [hd]
  have hd' : (((4*k*b-W^2).toNat : ℕ) : ℤ) = 4*k*b-W^2 :=
    Int.toNat_of_nonneg hd.le
  have hsign := admissible_axis_sign hm hd' (by omega) (by omega)
  refine transport_axis hr ?_ h
  intro y hy
  exact polar_anisotropic hk hkp hsign hd' hdet hy

end GrossCrossings.Directional.GrossBridge
