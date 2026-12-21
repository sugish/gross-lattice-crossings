import GrossTail24
import GrossSeries24

/-!
# A nonzero four-scale residue forces a mismatch
The analytic input "some residue does not vanish" is left explicit.
No extra axioms are declared.
-/

noncomputable section
namespace GrossProjection24
open GrossTail24 GrossSeries24 DirichletCharacter Filter Topology

theorem preserveOrder (χ : Char24) {ρ : ℂ} (h₁ : ρ.re < 1) :
    analyticOrderAt (entireL χ) ρ = analyticOrderAt (LFunction χ) ρ := by
  unfold entireL
  split
  · rename_i hχ
    subst χ
    have hr : ρ ≠ 1 := fun h => by simp [h] at h₁
    have H : LFunctionTrivChar₁ 24 =ᶠ[𝓝 ρ]
        ((fun z : ℂ => z - 1) * LFunction (1 : Char24)) := by
      filter_upwards [continuousAt_id.eventually_ne hr] with z hz
      exact Function.update_of_ne (show z ≠ 1 from hz) _ _
    have hA : AnalyticAt ℂ (fun z : ℂ => z - 1) ρ := by fun_prop
    rw [analyticOrderAt_congr H, analyticOrderAt_mul hA (analyticInStrip 24 1 h₁),
        hA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hr), zero_add]
  · rfl

/-- If the two orders agree in each pair, every relevant row is zero. -/
theorem rowZero {ρ : ℂ} (h₁ : ρ.re < 1)
    (hm : ∀ χ : Char24, analyticOrderAt (LFunction χ) ρ =
      analyticOrderAt (LFunction (χ * kappa)) ρ)
    (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    coeff a ρ = 0 := by
  unfold coeff
  rw [(classes a ha).2]
  have M := cancel (fun χ => -(analyticOrderNatAt (entireL χ) ρ : ℂ))
    (by intro χ; simp only [analyticOrderNatAt, preserveOrder _ h₁, ← hm χ]) a ha
  rw [M, mul_zero]

theorem projection {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (hne : four coeff ρ ≠ 0) : ρ ∈ unequal := by
  refine ⟨h₀, h₁, ?_⟩
  by_contra! hm
  apply hne
  have e := rowZero h₁ hm
  rw [four, e 13 (.inl rfl), e 17 (.inr (.inl rfl)), e 19 (.inr (.inr (.inl rfl))),
      e 23 (.inr (.inr (.inr rfl)))]
  ring

/-- A witness can be supplied as a punctured limit rather than a formula. -/
theorem thetaOfResidue {ρ b : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (hr : Tendsto (fun s => (s - ρ) * four regular s) (𝓝[≠] ρ) (𝓝 b))
    (hb : b ≠ 0) :
    ρ.re = 1 / 2 ∧ sSup (Complex.re '' unequal) = 1 / 2 := by
  have hn : ρ ≠ 0 := fun h => by simp [h] at h₀
  have he : four coeff ρ = b := tendsto_nhds_unique (fourResidue ρ hn) hr
  have H := projection h₀ h₁ (he.symm ▸ hb)
  exact ⟨unequalOnLine H, theta ⟨ρ,H⟩⟩

end GrossProjection24
end

open Lean Elab Command

run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GrossProjection24.preserveOrder, ``GrossProjection24.rowZero,
                ``GrossProjection24.projection, ``GrossProjection24.thetaOfResidue] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} uses {deps}"
