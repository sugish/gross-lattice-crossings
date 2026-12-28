import GrossCrossings.Directional.BlockUnitTriple
import GrossCrossings.Directional.BlockUnitMobius

/-!
# The exact finite content sieve

The odd off-diagonal coordinate supplies a positive upper bound on
every common divisor. A cutoff need only bound that one coordinate.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

variable {l r s t v w : ℝ} {M : ℕ} {a b u : ℤ}


def oddCutoff (M : ℕ) : Finset ℕ := (Icc 1 M).filter Odd

theorem content_divisors (hu : u ≡ 1 [ZMOD 2]) (hM : u.natAbs ≤ M) (a b : ℤ) :
    (oddCutoff M).filter (fun d : ℕ => (d:ℤ) ∣ a ∧ (d:ℤ) ∣ b ∧ (d:ℤ) ∣ u) =
      (Nat.gcd (Nat.gcd a.natAbs b.natAbs) u.natAbs).divisors := by
  have hu' : u % 2 = 1 := hu
  have hone : Odd u := ⟨u/2, by omega⟩
  have hpos : 0 < u.natAbs := by omega
  have hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) u.natAbs ≠ 0 := by
    rw [Nat.gcd_comm]
    exact (Nat.gcd_pos_of_pos_left _ hpos).ne'
  ext d
  have hcast (z : ℤ) : (d:ℤ) ∣ z ↔ d ∣ z.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [oddCutoff, mem_filter, mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff,
    Nat.dvd_gcd_iff, hcast a, hcast b, hcast u]
  constructor
  · rintro ⟨_, ha, hb, hd⟩
    exact ⟨⟨⟨ha, hb⟩, hd⟩, hg⟩
  rintro ⟨⟨⟨ha, hb⟩, hd⟩, _⟩
  obtain ⟨k, hk⟩ := odd_divisor hone ((hcast u).mpr hd)
  have hodd : Odd d := ⟨d/2, by omega⟩
  exact ⟨⟨⟨by omega, (Nat.le_of_dvd hpos hd).trans hM⟩, hodd⟩, ha, hb, hd⟩

def contentWeight (a b u : ℤ) : ℝ :=
  if Nat.gcd (Nat.gcd a.natAbs b.natAbs) u.natAbs = 1 then 1 else 0

theorem contentWeight_eq_one (a b u : ℤ) : contentWeight a b u = 1 ↔ Primitive a b u := by
  simp [contentWeight, Primitive, Nat.coprime_iff_gcd_eq_one]

theorem content_sieve (hu : u ≡ 1 [ZMOD 2]) (hM : u.natAbs ≤ M) (a b : ℤ) :
    contentWeight a b u = ∑ d ∈ oddCutoff M, (μ d:ℝ) *
      (if (d:ℤ) ∣ a then 1 else 0) * (if (d:ℤ) ∣ b then 1 else 0) *
      (if (d:ℤ) ∣ u then 1 else 0) := by
  unfold contentWeight
  rw [← mobius_divisor_sum, ← content_divisors hu hM, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases ha : (d:ℤ) ∣ a <;> by_cases hb : (d:ℤ) ∣ b <;>
    by_cases hd : (d:ℤ) ∣ u <;> simp [ha, hb, hd]

def primitiveCount (l r s t v w : ℝ) : ℝ :=
  ∑ a ∈ progression l r 2 0, ∑ b ∈ progression s t 2 0,
    ∑ u ∈ progression v w 2 1, contentWeight a b u

theorem primitiveCount_eq (l r s t : ℝ)
    (hM : ∀ u ∈ progression v w 2 1, u.natAbs ≤ M) :
    primitiveCount l r s t v w = ∑ d ∈ oddCutoff M, (μ d:ℝ) * tripleCount l r s t v w d := by
  unfold primitiveCount tripleCount axisCount
  simp only [← mul_assoc, mul_sum (s := progression l r 2 0)]
  simp only [sum_mul]
  simp only [mul_sum (s := progression s t 2 0)]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := oddCutoff M)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := oddCutoff M)]
  apply sum_congr rfl
  intro b _
  rw [sum_comm (s := oddCutoff M)]
  apply sum_congr rfl
  intro u hu
  exact content_sieve (mem_progression.mp hu).2 (hM u hu) a b

end
end GrossCrossings.Directional.BlockUnit
