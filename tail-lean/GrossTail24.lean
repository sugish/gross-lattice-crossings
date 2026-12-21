import Main
import GrossCrossings.Directional.GapTransfer
import GrossCrossings.Directional.TailBlocks
import Lean.Util.CollectAxioms

/-!
Direct consequences of grh-compact 72fead10 for the limiting law and
the moving thresholds in paper/directional/spectrum. The imported proof
uses the original Lean and Mathlib pins. No Gross-lattice theorem, prime
counting estimate, nonempty set of unequal zeros, or other analytic
assumption is introduced as an axiom.
-/

namespace GrossTail24

noncomputable section

open DirichletCharacter

/-- All moduli, not restricted to primitive characters. -/
theorem halfPlane (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hr : 1 / 2 < s.re) (hp : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_half_lt_re N χ s hr hp

theorem zetaHalfPlane {s : ℂ} (hr : 1 / 2 < s.re) (hp : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro h
  have ht : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (ne_of_gt hr) (riemannZeta_eq_zero_re s h ht hp)

/-- No multiplicities on either side of the critical line inside the strip. -/
theorem orderZero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) (hoff : s.re ≠ 1 / 2) :
    analyticOrderAt (LFunction χ) s = 0 := by
  refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
  exact fun hz => hoff (LFunction_eq_zero_re N χ s h₀ h₁ hz)

/-- Analyticity in the strip, so the order is used at an analytic point. -/
theorem analyticInStrip (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h₁ : s.re < 1) : AnalyticAt ℂ (LFunction χ) s := by
  have hs : s ≠ 1 := fun h => by simp [h] at h₁
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [continuousAt_id.eventually_ne hs] with z hz
  exact differentiableAt_LFunction χ z (Or.inl hz)

abbrev Char24 := DirichletCharacter ℂ 24

/-- The product of the characters for discriminants -3 and 8. -/
def kappa : Char24 :=
  changeLevel (show 3 ∣ 24 by decide)
    ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) *
  changeLevel (show 8 ∣ 24 by decide)
    (ZMod.χ₈.ringHomComp (Int.castRingHom ℂ))

theorem matchRight (χ ψ : Char24) (s : ℂ) (hr : 1 / 2 < s.re) (h₁ : s.re < 1) :
    analyticOrderAt (LFunction χ) s = analyticOrderAt (LFunction ψ) s := by
  have h₀ : 0 < s.re := lt_trans (by norm_num) hr
  exact (orderZero 24 χ h₀ h₁ (ne_of_gt hr)).trans
    (orderZero 24 ψ h₀ h₁ (ne_of_gt hr)).symm

/-- Exactly the zero matching required in condition 3 of tail-oscillation.md. -/
theorem paired (χ : Char24) (s : ℂ) (hr : 1 / 2 < s.re) (h₁ : s.re < 1) :
    analyticOrderAt (LFunction χ) s =
    analyticOrderAt (LFunction (χ * kappa)) s :=
  matchRight χ _ s hr h₁

def unequal : Set ℂ :=
  {s | 0 < s.re ∧ s.re < 1 ∧ ∃ χ : Char24,
    analyticOrderAt (LFunction χ) s ≠ analyticOrderAt (LFunction (χ * kappa)) s}

/-- Compute the twisting sign on all four rows, by a finite table at levels 3 and 8. -/
theorem kappaSign (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    kappa a = -1 := by
  have hunit : IsUnit a := isUnit_of_dvd_one ⟨a, by
    rcases ha with rfl | rfl | rfl | rfl <;> rfl⟩
  have negThree : quadraticChar (ZMod 3) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]
    decide
  have tbl :
      (ZMod.cast a : ZMod 3) = 1 ∧ ZMod.χ₈ (ZMod.cast a) = -1 ∨
      (ZMod.cast a : ZMod 3) = -1 ∧ ZMod.χ₈ (ZMod.cast a) = 1 := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  unfold kappa
  rw [MulChar.mul_apply]
  have H (n : ℕ) (hd : n ∣ 24) (χ : DirichletCharacter ℂ n) :
      changeLevel hd χ a = χ (ZMod.cast a) :=
    changeLevel_eq_cast_of_dvd χ hd hunit.unit
  rw [H, H, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]
  rcases tbl with ⟨h3,h8⟩ | ⟨h3,h8⟩ <;> simp [h3,h8,negThree]

/-- Matching weights cancel pairwise, without any simplicity assumption. -/
theorem cancel (m : Char24 → ℂ) (hm : ∀ χ, m χ = m (χ * kappa))
    (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    ∑ χ : Char24, χ a * m χ = 0 := by
  have h : ∑ χ : Char24, χ a * m χ = ∑ χ : Char24, -(χ a * m χ) := by
    refine Fintype.sum_bijective _ (Group.mulRight_bijective kappa) _ _ fun χ => ?_
    rw [MulChar.mul_apply, kappaSign a ha, ← hm χ]
    ring
  rw [Finset.sum_neg_distrib] at h
  linear_combination h / 2

/-- This inclusion needs no separate assertion that mismatches exist. -/
theorem unequalOnLine {s : ℂ} (hs : s ∈ unequal) : s.re = 1 / 2 := by
  obtain ⟨h₀,h₁,χ,hχ⟩ := hs
  by_contra h
  exact hχ ((orderZero 24 χ h₀ h₁ h).trans (orderZero 24 (χ * kappa) h₀ h₁ h).symm)

/-- Nonemptiness is an explicit input, proved on paper by the fixed twist. -/
theorem theta (hne : unequal.Nonempty) : sSup (Complex.re '' unequal) = 1 / 2 := by
  have h : Complex.re '' unequal = {(1 / 2 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact unequalOnLine hs
    · intro hx
      obtain ⟨s,hs⟩ := hne
      exact ⟨s,hs,(unequalOnLine hs).trans (Set.mem_singleton_iff.mp hx).symm⟩
  rw [h, csSup_singleton]

/-- One nonzero projected multiplicity suffices for the lower endpoint of Θ. -/
theorem thetaOfCoefficient (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (hne : (∑ χ : Char24, χ a * (analyticOrderNatAt (LFunction χ) ρ : ℂ)) ≠ 0) :
    sSup (Complex.re '' unequal) = 1 / 2 := by
  apply theta
  refine ⟨ρ, h₀, h₁, ?_⟩
  by_contra! h
  apply hne
  refine cancel _ (fun χ => ?_) a ha
  simp only [analyticOrderNatAt, ← h χ]

/-- A real zero in the strip must be central. -/
theorem realZero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1) (hz : LFunction χ (β : ℂ) = 0) :
    β = 1 / 2 := LFunction_eq_zero_re N χ β h₀ h₁ hz

/-- A superset of the log terms used in all-primes.md. This allows
every modulus, with no conductor, real-valuedness or primitivity test. -/
def allPenalties (n : ℕ) : Set ℝ :=
  {v | ∃ (N : ℕ) (_h : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
    0 < β ∧ β < 1 ∧ LFunction χ (β : ℂ) = 0 ∧
    v = Real.log (1 / ((n : ℝ) * (1 - β)))}

theorem penaltyNonpos {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : v ∈ allPenalties n) :
    v ≤ 0 := by
  obtain ⟨N,hN,χ,β,h₀,h₁,hz,rfl⟩ := hv
  have hβ := realZero N χ h₀ h₁ hz
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ (n : ℝ) * (1 - β) := by rw [hβ]; linarith
  exact Real.log_nonpos (by exact div_nonneg zero_le_one (by linarith))
    ((div_le_iff₀ (by linarith : 0 < (n : ℝ) * (1 - β))).mpr (by linarith))

/-- Taking any conductor-restricted subset and adjoining zero gives
exactly zero, even when no real zeros contribute. -/
theorem penaltySup {n : ℕ} (hn : 2 ≤ n) (S : Set ℝ) (hS : S ⊆ allPenalties n) :
    sSup (insert (0 : ℝ) S) = 0 := by
  have ht : ∀ y ∈ insert (0 : ℝ) S, y ≤ (0 : ℝ) := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hs
    · exact le_rfl
    · exact penaltyNonpos hn (hS hs)
  have hz : (0 : ℝ) ∈ insert (0 : ℝ) S := Set.mem_insert _ _
  exact le_antisymm (csSup_le ⟨0,hz⟩ ht) (le_csSup ⟨0,ht⟩ hz)

open GrossCrossings.Directional

/-- Fill the existing input by definitional equality of the two statements. -/
theorem actualInput : HalfPlaneInput := LFunction_ne_zero_of_half_lt_re

/-- The original E_n from the moving-threshold note, with arbitrary modulus R. -/
theorem gapClosed (R n : ℕ) (hn : 2 ≤ n) : gapThreshold R n = 0 :=
  half_input_threshold_zero actualInput R n hn

theorem weightClosed {R n : ℕ} {β b : ℝ} (hz : RealZeroDividing R β)
    (hn : 0 < n) (hb : 0 < b) :
    Real.exp (-(b * n * (1 - β))) ≤ Real.exp (-(b * n / 2)) ∧
      Real.exp (-(b * n / 2)) < 1 :=
  half_input_weight actualInput hz hn hb

/-- Stronger than an upper bound. Any real zero entering this term must
have exactly the central weight, even before taking a limit. -/
theorem exactWeight {R : ℕ} {β : ℝ} (hz : RealZeroDividing R β) (n : ℕ) (b : ℝ) :
    Real.exp (-(b * n * (1 - β))) = Real.exp (-(b * n / 2)) := by
  obtain ⟨D, hD, χ, _, _, _, _, h₀, h₁, h⟩ := hz
  rw [realZero D χ h₀ h₁ h]
  congr 1
  ring

/-- Even with R depending arbitrarily on n the normalized correction
in all-primes.md vanishes, giving its limit directly. -/
theorem correctionLimit (R : ℕ → ℕ) :
    Filter.Tendsto
      (fun n : ℕ => gapThreshold (R n) n * Real.log (n : ℝ) / n)
      Filter.atTop (nhds 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simp [gapClosed (R n) n hn]

/-- The exact upper-limit identity from the counting argument is still a
paper input. Its right side simplifies to the leading constant for every C. -/
theorem removeCorrection (R : ℕ → ℕ) (C : ℝ) :
    17 * Real.log 2 / (24*C) + (1 / (6*C)) *
      Filter.limsup
        (fun n : ℕ => gapThreshold (R n) n * Real.log (n : ℝ) / n)
        Filter.atTop = 17 * Real.log 2 / (24*C) := by
  rw [(correctionLimit R).limsup_eq]
  ring

open GrossCrossings.Directional.Tail

/-- The binary logarithm of the correction to the main prime count. -/
def adjustment (m : ℕ) : ℝ :=
  Real.log (1 + (1/2:ℝ)^m) / Real.log 2

theorem adjustmentBounds (m : ℕ) : 0 ≤ adjustment m ∧ adjustment m ≤ 1 := by
  have ht : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 ≤ (1/2:ℝ)^m := by positivity
  unfold adjustment
  exact ⟨div_nonneg (Real.log_nonneg (by linarith)) hb.le,
    (div_le_iff₀ hb).mpr (by rw [one_mul]; exact Real.log_le_log (by linarith) (by linarith))⟩

private theorem logIdentity (k m : ℕ) :
    -Real.log ((1/2:ℝ)^(9+k) * (1 + (1/2:ℝ)^m)) / Real.log 2 - 9 =
    (k : ℝ) - adjustment m := by
  have hb : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold adjustment
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  push_cast
  field_simp
  ring

/-- Exact connection to the original strictly-less-than cutoffs. -/
theorem lawIdentity (x : ℝ) :
    -Real.log (mass x) / Real.log 2 - 9 =
      (piLT 13 (3*x) : ℝ) + piLT 17 x + piLT 19 (5*x) + piLT 23 (25*x) -
      adjustment (piLT 17 (25*x/7) - piLT 17 x) := by
  rw [mass_formula, logIdentity]
  push_cast
  ring

/-- The four pointwise error hypotheses are explicit. This applies e.g.
with main terms Li(d*x)/8 and a common pointwise bound. -/
theorem lawTransfer (x a b c d r : ℝ)
    (ha : |(piLT 13 (3*x) : ℝ) - a| ≤ r)
    (hb : |(piLT 17 x : ℝ) - b| ≤ r)
    (hc : |(piLT 19 (5*x) : ℝ) - c| ≤ r)
    (hd : |(piLT 23 (25*x) : ℝ) - d| ≤ r) :
    abs (-Real.log (mass x) / Real.log 2 - 9 - (a+b+c+d)) ≤ 4*r+1 := by
  rw [lawIdentity]
  obtain ⟨h₀,h₁⟩ := adjustmentBounds (piLT 17 (25*x/7) - piLT 17 x)
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith

end
end GrossTail24

open Lean Elab Command

run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``riemannHypothesis, ``riemannZeta_eq_zero_re,
                ``LFunction_ne_zero_of_half_lt_re, ``LFunction_eq_zero_re,
                ``LFunction_eq_zero_re_of_isPrimitive,
                ``GrossTail24.halfPlane, ``GrossTail24.zetaHalfPlane,
                ``GrossTail24.kappaSign, ``GrossTail24.cancel, ``GrossTail24.thetaOfCoefficient,
                ``GrossTail24.orderZero, ``GrossTail24.matchRight, ``GrossTail24.paired,
                ``GrossTail24.unequalOnLine, ``GrossTail24.theta, ``GrossTail24.realZero,
                ``GrossTail24.penaltyNonpos, ``GrossTail24.penaltySup,
                ``GrossTail24.actualInput, ``GrossTail24.gapClosed,
                ``GrossTail24.weightClosed, ``GrossTail24.exactWeight,
                ``GrossTail24.correctionLimit, ``GrossTail24.removeCorrection,
                ``GrossTail24.analyticInStrip, ``GrossTail24.lawIdentity,
                ``GrossTail24.adjustmentBounds, ``GrossTail24.lawTransfer,
                ``GrossCrossings.Directional.Tail.mass_formula,
                ``GrossCrossings.Directional.Tail.branch_samples] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} uses {deps}"
