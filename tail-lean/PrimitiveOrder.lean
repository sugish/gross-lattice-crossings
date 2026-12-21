import GrossProjection24

/-!
# Passing to primitive conductors in the Gross zero sums

Restoring finitely many Euler factors preserves analytic order in the open
strip. The pole removal used by the Gross transform is also invisible there.
This lets the zero weights be read directly from the primitive functions,
with the conductor-one term supplied by the Riemann zeta function.
-/

namespace PrimitiveOrder

open DirichletCharacter GrossTail24 Filter Topology

/-- Each finite Euler factor is a unit at any point to the right of Re s = 0. -/
theorem eulerFactor_ne_zero {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (h₀ : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)) ?_
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (neg_neg_of_pos h₀)
  intro hz
  rw [← sub_eq_zero.mp hz, norm_one] at hnorm
  exact lt_irrefl _ hnorm

/-- The level may be raised through any divisibility relation, with no
primitivity hypothesis and no appeal to GRH. -/
theorem order_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    analyticOrderAt (LFunction (changeLevel hMN χ)) s = analyticOrderAt (LFunction χ) s := by
  let P : ℂ → ℂ := fun z ↦ ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-z))
  have hne : s ≠ 1 := fun h => by simp [h] at h₁
  have hP : AnalyticAt ℂ P s := by
    apply Differentiable.analyticAt
    intro z
    refine DifferentiableAt.fun_finsetProd fun p hp ↦ ?_
    have : NeZero p := ⟨(Nat.pos_of_mem_primeFactors hp).ne'⟩
    fun_prop
  have hn : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    eulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) h₀
  have H : LFunction (changeLevel hMN χ) =ᶠ[𝓝 s] LFunction χ * P := by
    filter_upwards [continuousAt_id.eventually_ne hne] with z hz
    exact LFunction_changeLevel hMN χ (.inr hz)
  rw [analyticOrderAt_congr H, analyticOrderAt_mul (analyticInStrip M χ h₁) hP,
    hP.analyticOrderAt_eq_zero.mpr hn, add_zero]

/-- The order in the four-scale coefficient equals the corresponding primitive
Dirichlet multiplicity. The proof of the nonzero conductor is explicit. -/
theorem primitiveOrder (χ : Char24) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    analyticOrderNatAt (entireL χ) s =
      analyticOrderNatAt (@LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter) s := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := order_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h₀ h₁
  rw [changeLevel_primitiveCharacter] at h
  unfold analyticOrderNatAt
  rw [GrossProjection24.preserveOrder χ h₁, h]

/-- The conductor-one summand is counted using zeta, with the same multiplicity. -/
theorem conductorOne (χ : Char24) (hc : χ.conductor = 1)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    analyticOrderNatAt (entireL χ) s = analyticOrderNatAt riemannZeta s := by
  have h (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (hm : M = 1) :
      LFunction ψ = riemannZeta := by
    subst M
    exact LFunction_modOne_eq
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [primitiveOrder χ h₀ h₁, h _ χ.primitiveCharacter hc]

#print axioms eulerFactor_ne_zero
#print axioms order_changeLevel
#print axioms primitiveOrder
#print axioms conductorOne

end PrimitiveOrder
