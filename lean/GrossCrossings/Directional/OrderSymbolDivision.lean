import GrossCrossings.GrossModel
import GrossCrossings.SplitCriterion

/-!
# Division and splitting of a quaternion symbol

A four-coordinate zero of the norm detects failure of division. In
characteristic zero, the same zero yields a point of the splitting conic.
Both degenerate denominator cases in the conic construction are included.
-/

namespace GrossCrossings.Directional.GrossBridge

open GrossModel

private theorem symbol_unit_iff {K : Type*} [Field K] {a b : ℕ}
    (x : QuaternionAlgebra K (-(a : K)) 0 (-(b : K))) :
    IsUnit x ↔ x.re ^ 2 + (a : K) * x.imI ^ 2 + (b : K) * x.imJ ^ 2 +
      (a : K) * (b : K) * x.imK ^ 2 ≠ 0 := by
  have hn : (x * star x).re = x.re ^ 2 + (a : K) * x.imI ^ 2 +
      (b : K) * x.imJ ^ 2 + (a : K) * (b : K) * x.imK ^ 2 := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    ring
  rw [← hn]
  let f := algebraMap K (QuaternionAlgebra K (-(a : K)) 0 (-(b : K)))
  have hm : x * star x = f (x * star x).re := QuaternionAlgebra.mul_star_eq_coe x
  constructor
  · intro hu h
    rw [h, map_zero] at hm
    exact star_ne_zero.mpr hu.ne_zero (hu.mul_left_cancel (hm.trans (mul_zero x).symm))
  · intro h
    let d := (x * star x).re
    have hd : d ≠ 0 := h
    have hh : x * star x = f d := hm
    have hc : f d⁻¹ * x = x * f d⁻¹ := Algebra.commutes d⁻¹ x
    refine ⟨⟨x, star x * f d⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, hh, ← map_mul, mul_inv_cancel₀ hd, map_one]
    · rw [mul_assoc, hc, ← mul_assoc, star_comm_self',
        hh, ← map_mul, mul_inv_cancel₀ hd, map_one]

/-- Failure of the division property is equivalent to isotropy of the
diagonal norm. This equivalence does not require nonzero parameters. -/
theorem symbol_not_division_iff (K : Type*) [Field K] (a b : ℕ) :
    (¬ ∀ x : QuaternionAlgebra K (-(a : K)) 0 (-(b : K)), x ≠ 0 → IsUnit x) ↔
      ∃ w : Four → K, w ≠ 0 ∧
        w 0 ^ 2 + (a : K) * w 1 ^ 2 + (b : K) * w 2 ^ 2 +
          (a : K) * (b : K) * w 3 ^ 2 = 0 := by
  let e := QuaternionAlgebra.linearEquivTuple (-(a : K)) 0 (-(b : K))
  constructor
  · intro h
    push Not at h
    obtain ⟨x, hx, hnu⟩ := h
    exact ⟨e x, e.map_ne_zero_iff.mpr hx, not_ne_iff.mp (mt (symbol_unit_iff x).mpr hnu)⟩
  · rintro ⟨w, hw, hn⟩ hd
    exact (symbol_unit_iff _).mp (hd (e.symm w) (e.symm.map_ne_zero_iff.mpr hw)) hn

/-- Multiply the first binary form by the second and complete squares.
If the resulting scalar coordinate vanishes, the remaining binary form
is hyperbolic and represents minus one directly. -/
private theorem symbol_conic {K : Type*} [Field K] [CharZero K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (w : Four → K) (hw : w ≠ 0)
    (hn : w 0 ^ 2 + a * w 1 ^ 2 + b * w 2 ^ 2 + a * b * w 3 ^ 2 = 0) :
    ∃ x y : K, -a * x ^ 2 + -b * y ^ 2 = 1 := by
  by_cases hc : w 2 ^ 2 + a * w 3 ^ 2 = 0
  · have hd : w 0 ^ 2 + a * w 1 ^ 2 = 0 := by linear_combination hn - b * hc
    by_cases h2 : w 2 = 0
    · have h0 : w 0 ≠ 0 := by
        intro hz
        simp [hz, ha] at hd
        simp [h2, ha] at hc
        apply hw
        funext i
        fin_cases i <;> simp [hz, hd, h2, hc]
      refine ⟨w 1 / w 0, 0, ?_⟩
      field_simp
      linear_combination -hd
    · refine ⟨w 3 / w 2, 0, ?_⟩
      field_simp
      linear_combination -hc
  · let c := w 2 ^ 2 + a * w 3 ^ 2
    let u := w 0 * w 2 + a * w 1 * w 3
    let v := w 1 * w 2 - w 0 * w 3
    have h : u ^ 2 + a * v ^ 2 + b * c ^ 2 = 0 := by
      dsimp [u, v, c]
      linear_combination (w 2 ^ 2 + a * w 3 ^ 2) * hn
    by_cases hu : u = 0
    · rw [hu, zero_pow (by decide : 2 ≠ 0), zero_add] at h
      have hc' : c ≠ 0 := hc
      refine ⟨v * (b + 1) / (2 * b * c), (b - 1) / (2 * b), ?_⟩
      field_simp
      linear_combination -(b + 1) ^ 2 * h
    · refine ⟨v / u, c / u, ?_⟩
      field_simp
      linear_combination -h

/-- The two-by-two matrix algebra has a nonzero nonunit, and an isotropic
vector gives a concrete matrix representation via the splitting conic. -/
theorem symbol_split_iff (K : Type*) [Field K] [CharZero K] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    Nonempty (QuaternionAlgebra K (-(a : K)) 0 (-(b : K)) ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K) ↔
      ∃ w : Four → K, w ≠ 0 ∧
        w 0 ^ 2 + (a : K) * w 1 ^ 2 + (b : K) * w 2 ^ 2 +
          (a : K) * (b : K) * w 3 ^ 2 = 0 := by
  constructor
  · rintro ⟨e⟩
    apply (symbol_not_division_iff K a b).mp
    intro hd
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1
    have hM : M ≠ 0 := by
      intro h
      have h' := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 1) h
      simp [M] at h'
    have hM2 : M * M = 0 :=
      Matrix.single_mul_single_of_ne 1 0 1 0 (by decide) 1
    have hu := (hd (e.symm M) (e.symm.map_ne_zero_iff.mpr hM)).map e
    rw [e.apply_symm_apply] at hu
    exact hM (hu.mul_left_cancel (hM2.trans (mul_zero M).symm))
  · rintro ⟨w, hw, hn⟩
    have ha' : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb' : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    obtain ⟨x, y, h⟩ := symbol_conic ha' hb' w hw hn
    exact ⟨SplitCriterion.of_conic (neg_ne_zero.mpr ha') (neg_ne_zero.mpr hb') h⟩

end GrossCrossings.Directional.GrossBridge
