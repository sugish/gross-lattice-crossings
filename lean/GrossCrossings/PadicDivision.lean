import GrossCrossings.Residues
import Mathlib.Algebra.Quaternion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Division at the characteristic prime by reduction of a normalized
isotropic vector, first modulo `p` and then after dividing by `p`. -/

namespace GrossCrossings.PadicDivision

variable {p : ℕ} [Fact p.Prime]

private theorem binary_mod (hn : ¬ IsSquare (-15 : ZMod p)) {a b : ZMod p}
    (h : a^2 + 15*b^2 = 0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · simp_all
  · exfalso
    apply hn
    refine ⟨a/b, ?_⟩
    field_simp
    linear_combination -h

private theorem divisible {a : ℤ_[p]} (h : PadicInt.toZMod a = 0) : (p : ℤ_[p]) ∣ a := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

/-- Any integral isotropic vector reduces to the zero vector. -/
private theorem reduce_zero (hn : ¬ IsSquare (-15 : ZMod p)) (x : Fin 4 → ℤ_[p])
    (h : (x 0)^2 + 15*(x 1)^2 + p*((x 2)^2 + 15*(x 3)^2) = 0) :
    ∀ i, PadicInt.toZMod (x i) = 0 := by
  have h15 : PadicInt.toZMod (p := p) (15 : ℤ_[p]) = 15 :=
    map_natCast (PadicInt.toZMod (p := p)) 15
  have hmod := congrArg (PadicInt.toZMod (p := p)) h
  simp [h15] at hmod
  obtain ⟨h0,h1⟩ := binary_mod hn hmod
  obtain ⟨a,ha⟩ := divisible h0
  obtain ⟨b,hb⟩ := divisible h1
  have hdiv : (p : ℤ_[p])*(a^2+15*b^2) + ((x 2)^2+15*(x 3)^2) = 0 := by
    rw [ha,hb] at h
    apply mul_left_cancel₀ (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    linear_combination h
  have hmod' := congrArg (PadicInt.toZMod (p := p)) hdiv
  simp [h15] at hmod'
  obtain ⟨h2,h3⟩ := binary_mod hn hmod'
  intro i
  fin_cases i <;> assumption

private theorem anisotropic (hn : ¬ IsSquare (-15 : ZMod p)) (x : Fin 4 → ℚ_[p])
    (h : (x 0)^2 + 15*(x 1)^2 + p*((x 2)^2 + 15*(x 3)^2) = 0) :
    ∀ i, x i = 0 := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun i => ‖x i‖) Finset.univ_nonempty
  by_cases hz : x m = 0
  · intro i
    have hi := hm i (Finset.mem_univ i)
    simpa [hz] using hi
  · exfalso
    let v : Fin 4 → ℤ_[p] := fun i => ⟨x i / x m, by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hz)).mpr (hm i (Finset.mem_univ i))⟩
    have hvec : (v 0)^2 + 15*(v 1)^2 + p*((v 2)^2 + 15*(v 3)^2) = 0 := by
      apply Subtype.ext
      change (x 0 / x m)^2 + 15*(x 1 / x m)^2 +
        p*((x 2 / x m)^2 + 15*(x 3 / x m)^2) = 0
      field_simp
      linear_combination h
    have hm' : v m = 1 := by
      apply Subtype.ext
      exact div_self hz
    have hbad := reduce_zero hn v hvec m
    simp [hm'] at hbad

/-- The symbol algebra over the actual completion `ℚ_[p]`. -/
abbrev AlgebraAt (p : ℕ) [Fact p.Prime] :=
  QuaternionAlgebra ℚ_[p] (-15) 0 (-(p : ℚ_[p]))

theorem norm_zero_iff (hp : 59 ≤ p) (hr : p%15=11 ∨ p%15=14) (q : AlgebraAt p) :
    (q * star q).re = 0 ↔ q = 0 := by
  constructor
  · intro h
    have he : (q*star q).re = q.re^2+15*q.imI^2+p*(q.imJ^2+15*q.imK^2) := by
      simp [QuaternionAlgebra.re_mul]
      ring
    rw [he] at h
    have hall := anisotropic (negFifteen_nonsquare (Fact.out : p.Prime) hp hr)
      ![q.re,q.imI,q.imJ,q.imK] h
    exact QuaternionAlgebra.ext (hall 0) (hall 1) (hall 2) (hall 3)
  · rintro rfl
    simp

/-- Every nonzero element of the local algebra is a unit. -/
theorem isUnit_of_ne_zero (hp : 59 ≤ p) (hr : p%15=11 ∨ p%15=14) {q : AlgebraAt p}
    (hq : q ≠ 0) : IsUnit q := by
  let n := (q * star q).re
  have hn : n ≠ 0 := (norm_zero_iff hp hr q).not.mpr hq
  have hqstar : q * star q = (n : AlgebraAt p) := QuaternionAlgebra.mul_star_eq_coe q
  have hstarq : star q * q = (n : AlgebraAt p) := star_comm_self.trans hqstar
  refine ⟨⟨q, n⁻¹ • star q, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, hqstar, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hn,
      QuaternionAlgebra.coe_one]
  · rw [smul_mul_assoc, hstarq, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hn,
      QuaternionAlgebra.coe_one]

end GrossCrossings.PadicDivision
