import Mathlib

/-! The modulus-one character sum gives the normalization by all primes. -/

noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

theorem prime_pi (h : ∀ χ : DirichletCharacter ℂ 1,
    Tendsto (fun n : ℕ => (Real.log n : ℂ) *
      (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, χ (p : ZMod 1)) / (n:ℂ))
      atTop (𝓝 (if χ = 1 then (1:ℂ) else 0))) :
    Tendsto (fun n : ℕ => Real.log n * Nat.primeCounting n / n) atTop (𝓝 1) := by
  have ht := h 1
  rw [ite_eq_left rfl] at ht
  have hr := (Complex.continuous_re.tendsto (1:ℂ)).comp ht
  rw [Complex.one_re] at hr
  refine hr.congr' (Eventually.of_forall (fun n => ?_))
  have hu (p : ℕ) : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    rw [show (p : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
  simp only [Function.comp_apply, hu, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

end LowerLaw
end
#print axioms LowerLaw.prime_pi
