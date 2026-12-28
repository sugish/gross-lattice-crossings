import GrossCrossings.Directional.GapUnits
import GrossCrossings.Directional.BlockUnitMobius
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity

/-!
# Unit-frequency energy at full denominator

For each positive odd modulus, the exact energy is a Möbius-weighted
sum of ordered collisions. The finite index set retains multiplicities
even if different labels give the same value of the quadratic form.
-/

namespace GrossCrossings.Directional.CriticalEnergy

open Finset ZMod ArithmeticFunction
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} {D : ℕ} [NeZero D]

/-- The inverse of two is taken at the original denominator. -/
def phase (D : ℕ) (x : ℤ) : ZMod D := (2 : ZMod D)⁻¹ * x

/-- Reduction of a frequency difference to the cofactor modulus. -/
theorem phase_dvd_iff (hD : Odd D) {d : ℕ} (hd : d ∣ D) (x y : ℤ) :
    d ∣ (phase D x - phase D y).val ↔ (x : ZMod d) = y := by
  let f := ZMod.castHom hd (ZMod d)
  have hcast (z : ZMod D) : d ∣ z.val ↔ f z = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val]
  have h2 : (2 : ZMod D) * (2 : ZMod D)⁻¹ = 1 := by
    simpa only [Nat.cast_two] using ZMod.coe_mul_inv_eq_one 2 hD.coprime_two_left
  have hc (z : ℤ) : f 2 * f (phase D z) = (z : ZMod d) := by
    rw [← map_mul, phase, ← mul_assoc, h2, one_mul, map_intCast]
  rw [hcast, map_sub, sub_eq_zero]
  constructor
  · intro h
    rw [← hc x, ← hc y, h]
  · intro h
    rw [phase, phase, map_mul, map_mul, map_intCast, map_intCast, h]

/-- Unnormalized character sum at numerator j. -/
def packet (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) (j : ZMod D) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * stdAddChar (phase D (Q i) * j)

/-- Full-denominator Fourier coefficient, with the factor 1/D. -/
def coefficient (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) (j : ZMod D) : ℂ :=
  packet S Q w j / D

/-- Sum of D times the squared coefficient over unit numerators. -/
def energy (D : ℕ) [NeZero D] (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : ZMod D => IsUnit j), (D : ℝ) * ‖coefficient S Q w j‖ ^ 2

/-- Ordered collisions with modulus D/k, including both diagonal and
off-diagonal labels. -/
def collisions (D k : ℕ) (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ t ∈ S, if (Q i : ZMod (D / k)) = Q t then w i * w t else 0

private theorem packet_sq (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) (j : ZMod D) :
    ((‖packet S Q w j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ t ∈ S, (w i : ℂ) * w t *
        stdAddChar ((phase D (Q i) - phase D (Q t)) * j) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, packet, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, sub_mul, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  ring

private theorem kernel (hD : Odd D) (x y : ℤ) :
    (∑ j ∈ univ.filter (fun j : ZMod D => IsUnit j),
      stdAddChar ((phase D x - phase D y) * j)) =
      (D : ℂ) * ∑ k ∈ D.divisors,
        if (x : ZMod (D / k)) = y then (moebius k : ℂ) / k else 0 := by
  rw [sum_filter, GapUnits.ramanujan]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hd : D / k ∣ D := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1
  simp only [phase_dvd_iff hD hd]

/-- Formula (4) of critical-width-v21, with arbitrary signed real weights. -/
theorem energy_eq (hD : Odd D) (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) :
    energy D S Q w =
      ∑ k ∈ D.divisors, (moebius k : ℝ) / k * collisions D k S Q w := by
  have hpos : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hs : energy D S Q w =
      (∑ j ∈ univ.filter (fun j : ZMod D => IsUnit j), ‖packet S Q w j‖ ^ 2) / D := by
    rw [energy, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [coefficient, norm_div, Complex.norm_natCast]
    field_simp
  rw [hs, div_eq_iff hpos]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [packet_sq]
  rw [sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [collisions, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    mul_sum]
  rw [sum_comm (s := D.divisors), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (s := D.divisors), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, kernel hD, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split <;> ring

end

end GrossCrossings.Directional.CriticalEnergy
