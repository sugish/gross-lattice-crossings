import ExplicitInput

/-!
# Character projection for the strict-cutoff sums

Both sums run over exactly the same finite range, including for integral
upper cutoffs. No estimate or zero hypothesis enters the identity.
-/

noncomputable section
namespace ExplicitInput
open GrossTail24 DirichletCharacter ArithmeticFunction

private theorem project_twist (a : ℕ) (ha : a < 24) (hu : IsUnit (a : ZMod 24))
    (x : ℝ) :
    ave a (fun χ => twist χ x) = (PrimePowers.psi a ⌈x⌉₊ : ℂ) := by
  unfold ave twist PrimePowers.psi
  simp only [Finset.mul_sum, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have he : (a : ZMod 24) = (n : ZMod 24) ↔ n % 24 = a := by
    rw [ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt ha, eq_comm]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc, ← Finset.sum_mul,
    sum_char_inv_mul_char_eq ℂ hu (n:ZMod 24), he, show Nat.totient 24 = 8 by decide]
  by_cases hn : n % 24 = a <;> norm_num [hn]

private theorem project_pole (a : ℕ) (hu : IsUnit (a : ZMod 24)) (x : ℝ) :
    ave a (fun χ => pole χ x) = (x : ℂ) / 8 := by
  classical
  have hi : IsUnit ((a : ZMod 24)⁻¹) :=
    isUnit_of_dvd_one ⟨(a : ZMod 24), (ZMod.inv_mul_of_unit _ hu).symm⟩
  simp only [ave, pole, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, MulChar.one_apply hi, one_mul]
  ring

theorem ave_main (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) (x : ℝ) :
    ave a (fun χ => twist χ x - pole χ x) = (PrimeTransfer.psiDev a x : ℂ) := by
  have hl : a < 24 := by omega
  have hu : IsUnit (a : ZMod 24) := isUnit_of_dvd_one ⟨(a : ZMod 24), by
    rcases ha with rfl | rfl | rfl | rfl <;> rfl⟩
  have hs : ave a (fun χ => twist χ x - pole χ x) =
      ave a (fun χ => twist χ x) - ave a (fun χ => pole χ x) := by
    simp only [ave, mul_sub, Finset.sum_sub_distrib]
  rw [hs, project_twist a hl hu x, project_pole a hu x, PrimeTransfer.psiDev]
  push_cast
  rfl

#print axioms ave_main

end ExplicitInput
end
