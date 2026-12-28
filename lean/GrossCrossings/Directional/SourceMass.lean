import GrossCrossings.Directional.CriticalEnergyTransfer

/-!
# A prime-by-prime lower bound on full-denominator energy

Use the unit-frequency weights and the half-integral phase from
`CriticalEnergy`. Orthogonality on the multiples of p gives exactly
the weighted collision count modulo D/p, divided by p. In the lower
bound each nonunit frequency can be charged to every prime dividing
its numerator and D. This needs no independence or squarefreeness.
-/

namespace GrossCrossings.Directional.SourceMass

open Finset ZMod CriticalEnergy
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} {D k : ℕ} [NeZero D]
variable (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ)

private theorem packet_square (j : ZMod D) :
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

private theorem packet_multiples (hD : Odd D) (hk : k ∈ D.divisors) :
    (∑ j ∈ univ.filter (fun j : ZMod D => k ∣ j.val), ‖packet S Q w j‖ ^ 2) =
      ((D / k : ℕ) : ℝ) * collisions D k S Q w := by
  have hd := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, packet_square, collisions, Complex.ofReal_mul,
    Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_filter, GapUnits.multiples _ k hk]
  simp only [phase_dvd_iff hD hd]
  split <;> ring

/-- Exact contribution of the frequencies with numerator divisible by k. -/
theorem energy_multiples (hD : Odd D) (hk : k ∈ D.divisors) :
    (∑ j ∈ univ.filter (fun j : ZMod D => k ∣ j.val),
      (D : ℝ) * ‖coefficient S Q w j‖ ^ 2) = collisions D k S Q w / k := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne'
  calc
    _ = (∑ j ∈ univ.filter (fun j : ZMod D => k ∣ j.val), ‖packet S Q w j‖ ^ 2) / D := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [coefficient, norm_div, Complex.norm_natCast]
      field_simp
    _ = _ := by
      rw [packet_multiples S Q w hD hk, Nat.cast_div (Nat.mem_divisors.mp hk).1 hk']
      field_simp

theorem full_grid (hD : Odd D) :
    (∑ j : ZMod D, (D : ℝ) * ‖coefficient S Q w j‖ ^ 2) = collisions D 1 S Q w := by
  simpa using energy_multiples S Q w hD
    (Nat.mem_divisors.mpr ⟨one_dvd D, NeZero.ne D⟩)

/-- On a full grid we only retain identical labels, even if there are
many equal phases. -/
theorem diagonal (D : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i ^ 2) ≤ collisions D 1 S Q w := by
  unfold collisions
  refine sum_le_sum fun i hi => ?_
  have h := single_le_sum (s := S)
    (f := fun t => if (Q i : ZMod (D / 1)) = Q t then w i * w t else 0)
    (fun t ht => by split; exacts [mul_nonneg (hw i hi) (hw t ht), le_rfl]) hi
  rwa [if_pos rfl, ← sq] at h

theorem prime_cover (f : ZMod D → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j : ZMod D, f j) ≤ (∑ j ∈ univ.filter (fun j : ZMod D => IsUnit j), f j) +
      ∑ p ∈ D.primeFactors, ∑ j ∈ univ.filter (fun j : ZMod D => p ∣ j.val), f j := by
  simp only [sum_filter]
  rw [sum_comm (s := D.primeFactors), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hpos (p : ℕ) : 0 ≤ if p ∣ j.val then f j else 0 := by
    split; exacts [hf j, le_rfl]
  by_cases hu : IsUnit j
  · rw [if_pos hu]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => hpos p)
  rw [if_neg hu, zero_add]
  have hn : ¬ j.val.Coprime D := by
    intro h
    apply hu
    simpa only [natCast_zmod_val] using (ZMod.isUnit_iff_coprime j.val D).mpr h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hg.trans (Nat.gcd_dvd_right ..), NeZero.ne D⟩
  have h := single_le_sum (fun q _ => hpos q) hm
  rwa [if_pos (hg.trans (Nat.gcd_dvd_left ..))] at h

/-- Each prime is used once, regardless of its multiplicity in D. -/
theorem diagonal_le (hD : Odd D) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i ^ 2) ≤ unitWeight D S Q w +
      ∑ p ∈ D.primeFactors, collisions D p S Q w / p := by
  refine (diagonal S Q w D hw).trans ?_
  rw [← full_grid S Q w hD, unitWeight, dif_neg (NeZero.ne D)]
  refine (prime_cover (fun j : ZMod D => (D : ℝ) * ‖coefficient S Q w j‖ ^ 2)
    (fun _ => by positivity)).trans_eq ?_
  exact congrArg (energy D S Q w + ·) (sum_congr rfl fun p hp =>
    energy_multiples S Q w hD (Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mem_primeFactors hp, NeZero.ne D⟩))

end
end GrossCrossings.Directional.SourceMass
