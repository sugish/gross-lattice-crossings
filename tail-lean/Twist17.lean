import GrossProjection24

/-!
# Landau's fixed-argument zero sums at 51, 17, 85 and 425

The one outside analytic input is the fixed-argument asymptotic for each
Dirichlet character separately. The common zero cutoff is constructed here.
The combination, the nonzero main term and the consequences for the
Gross four-scale residue and the exponent Θ are formal deductions.
-/

noncomputable section
namespace Twist17

open DirichletCharacter GrossTail24 GrossSeries24 GrossProjection24
open Filter Topology ArithmeticFunction

/-- The open strip, with a common height cutoff and no multiplicity. -/
def window (T : ℕ) (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ (T : ℝ)

/-- The union over characters counts a shared zero only once. -/
def points (T : ℕ) : Set ℂ :=
  {ρ | window T ρ ∧ ∃ χ : Char24, entireL χ ρ = 0}

theorem finitePoints (T : ℕ) : (points T).Finite := by
  let E (χ : Char24) := {ρ : ℂ | window T ρ ∧ entireL χ ρ = 0}
  have each (χ : Char24) : (E χ).Finite := by
    by_contra hinf
    change (E χ).Infinite at hinf
    have incl : E χ ⊆ Metric.closedBall 0 (1 + (T : ℝ)) := by
      rintro ρ ⟨⟨h₀,h₁,hT⟩, _⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos h₀]
      exact add_le_add h₁.le hT
    obtain ⟨z, _, hz⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) incl
    have hA : AnalyticOnNhd ℂ (entireL χ) Set.univ :=
      fun _ _ => analyticAt_entireL χ _
    have hall := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ z)
      ((accPt_iff_frequently_nhdsNE.mp hz).mono fun _ h => h.2)
    exact entireL_ne_zero χ (s := 1) (by simp) (hall (Set.mem_univ 1))
  apply (Set.finite_iUnion each).subset
  rintro ρ ⟨hw, χ, hz⟩
  exact Set.mem_iUnion.mpr ⟨χ, hw, hz⟩

def cuts (T : ℕ) := (finitePoints T).toFinset

theorem memCuts {ρ : ℂ} {T : ℕ} :
    ρ ∈ cuts T ↔ window T ρ ∧ ∃ χ : Char24, entireL χ ρ = 0 :=
  Set.Finite.mem_toFinset _

/-- A positive integral base raised to a complex power. -/
def power (n : ℕ) (ρ : ℂ) := Complex.exp (ρ * (Real.log n : ℂ))

theorem power_mul (d : ℕ) (hd : d ≠ 0) (ρ : ℂ) :
    power (17*d) ρ = power 17 ρ * power d ρ := by
  unfold power
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast hd),
      Complex.ofReal_add, mul_add, Complex.exp_add]

def normFactor (T : ℕ) : ℂ := ((T : ℝ)⁻¹ : ℝ)

def normalized (χ : Char24) (n T : ℕ) : ℂ :=
  normFactor T * ∑ ρ ∈ cuts T, power n ρ * (analyticOrderNatAt (entireL χ) ρ : ℂ)

def mainTerm (χ : Char24) (n : ℕ) : ℂ :=
  -(χ.primitiveCharacter n * (vonMangoldt n : ℂ)) / (Real.pi : ℂ)

/-- For each character separately. The input involves neither the four-scale
combination nor any postulated nonzero residue. Heights are positive integers
tending to infinity. The sum runs over distinct points of the union. -/
def LandauInput : Prop :=
  ∀ (χ : Char24) (n : ℕ), n = 51 ∨ n = 17 ∨ n = 85 ∨ n = 425 →
    Tendsto (normalized χ n) atTop (𝓝 (mainTerm χ n))

theorem compositeValue (n : ℕ) (hn : n = 51 ∨ n = 85 ∨ n = 425) :
    vonMangoldt n = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  intro hp
  have h17 : Nat.Prime 17 ∧ 17 ∣ n := by
    rcases hn with rfl | rfl | rfl <;> decide
  rcases hn with rfl | rfl | rfl
  · exact (show 17 ≠ 3 by decide) (hp.unique h17 (by decide))
  · exact (show 17 ≠ 5 by decide) (hp.unique h17 (by decide))
  · exact (show 17 ≠ 5 by decide) (hp.unique h17 (by decide))

theorem primitive17 (χ : Char24) :
    χ (17 : ZMod 24)⁻¹ * χ.primitiveCharacter (17 : ℕ) = 1 := by
  have hcp : IsCoprime (17 : ℤ) ((24 : ℕ) : ℤ) := by
    refine ⟨-7,5,?_⟩
    norm_num
  have he : χ.primitiveCharacter (17 : ℕ) = χ (17 : ZMod 24) := by
    simpa using χ.primitiveCharacter_apply_of_isCoprime hcp
  have hu := (classes 17 (.inr (.inl rfl))).1
  rw [he, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]

/-- Each row before summing the four scales. -/
def row (a : ZMod 24) (n T : ℕ) : ℂ :=
  normFactor T * ∑ ρ ∈ cuts T, power n ρ * coeff a ρ

def average (a : ZMod 24) (f : Char24 → ℂ) : ℂ :=
  (Nat.totient 24 : ℂ)⁻¹ * ∑ χ : Char24, (-χ a⁻¹) * f χ

theorem rowEq (a : ZMod 24) (n T : ℕ) :
    row a n T = average a (fun χ => normalized χ n T) := by
  unfold row average normalized coeff
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ρ _ => by ring

theorem rowLimit (h : LandauInput) (a : ZMod 24) (n : ℕ)
    (hn : n = 51 ∨ n = 17 ∨ n = 85 ∨ n = 425) :
    Tendsto (row a n) atTop (𝓝 (average a (fun χ => mainTerm χ n))) := by
  have H := (tendsto_finsetSum Finset.univ (fun (χ : Char24) _ =>
    (h χ n hn).const_mul (-χ a⁻¹))).const_mul (Nat.totient 24 : ℂ)⁻¹
  exact H.congr' (Eventually.of_forall fun T => (rowEq a n T).symm)

theorem zeroRowLimit (h : LandauInput) (a : ZMod 24) (n : ℕ)
    (hn : n = 51 ∨ n = 85 ∨ n = 425) : Tendsto (row a n) atTop (𝓝 0) := by
  have ih : n = 51 ∨ n = 17 ∨ n = 85 ∨ n = 425 := by tauto
  simpa [average, mainTerm, compositeValue n hn] using rowLimit h a n ih

theorem primeRowLimit (h : LandauInput) :
    Tendsto (row 17 17) atTop (𝓝 ((Real.log 17 : ℂ) / Real.pi)) := by
  have main (χ : Char24) :
      (-χ (17 : ZMod 24)⁻¹) * mainTerm χ 17 = (Real.log 17 : ℂ) / Real.pi := by
    unfold mainTerm
    rw [vonMangoldt_apply_prime (by decide), ← mul_div_assoc, neg_mul_neg,
        ← mul_assoc, primitive17, one_mul, Nat.cast_ofNat]
  have card : Fintype.card Char24 = 8 := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity ℂ 24]
    decide
  have H := rowLimit h 17 17 (.inr (.inl rfl))
  unfold average at H
  simp only [main, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul,
    show Nat.totient 24 = 8 by decide, Nat.cast_ofNat] at H
  convert H using 2
  ring

/-- Undo the residue denominator and apply the common twist. -/
def twisted (ρ : ℂ) : ℂ := power 17 ρ * ρ * four coeff ρ

def aggregate (T : ℕ) := normFactor T * ∑ ρ ∈ cuts T, twisted ρ

theorem twistPoint (ρ : ℂ) (hn : ρ ≠ 0) :
    twisted ρ = power 51 ρ * coeff (13 : ZMod 24) ρ + power 17 ρ * coeff (17 : ZMod 24) ρ +
      power 85 ρ * coeff (19 : ZMod 24) ρ + power 425 ρ * coeff (23 : ZMod 24) ρ := by
  have group (d : ℕ) (hd : d ≠ 0) (a : ZMod 24) :
      power 17 ρ * ρ * (scale d ρ * coeff a ρ) = power (17*d) ρ * coeff a ρ := by
    rw [power_mul d hd, scale]
    change power 17 ρ * ρ * (power d ρ / ρ * coeff a ρ) = _
    field_simp
  unfold twisted four
  rw [mul_add, mul_add, mul_add, group 3 (by decide), group 1 (by decide),
      group 5 (by decide), group 25 (by decide)]

theorem aggregateEq (T : ℕ) : aggregate T =
    row 13 51 T + row 17 17 T + row 19 85 T + row 23 425 T := by
  simp only [aggregate, row, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ hρ => twistPoint _ ?_
  have hr := (memCuts.mp hρ).1.1
  exact fun h => by simp [h] at hr

/-- The factor of −8 in the unnormalised sum disappears in the residue,
whose definition already contains both the minus sign and the 1/φ(24). -/
theorem aggregateLimit (h : LandauInput) :
    Tendsto aggregate atTop (𝓝 ((Real.log 17 : ℂ) / Real.pi)) := by
  have H := (((zeroRowLimit h 13 51 (.inl rfl)).add (primeRowLimit h)).add
    (zeroRowLimit h 19 85 (.inr (.inl rfl)))).add (zeroRowLimit h 23 425 (.inr (.inr rfl)))
  rw [zero_add, add_zero, add_zero] at H
  exact H.congr' (Eventually.of_forall fun T => (aggregateEq T).symm)

/-- A dyadic height window retains the same nonzero normalized limit. -/
theorem dyadicLimit (h : LandauInput) :
    Tendsto (fun T : ℕ => 2 * aggregate (T + T) - aggregate T) atTop
      (𝓝 ((Real.log 17 : ℂ) / Real.pi)) := by
  have grow : Tendsto (fun T : ℕ => T + T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_add_right T T) tendsto_id
  have H := (((aggregateLimit h).comp grow).const_mul 2).sub (aggregateLimit h)
  simpa only [two_mul, add_sub_cancel_right, Function.comp_apply] using H

/-- For all sufficiently large T there is a nonzero four-scale residue
with T < |Im ρ| ≤ 2T. No simplicity or disjointness of zeros is assumed. -/
theorem dyadicWitness (h : LandauInput) :
    ∀ᶠ T : ℕ in atTop, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧
      (T : ℝ) < |ρ.im| ∧ |ρ.im| ≤ ((T+T : ℕ) : ℝ) ∧ four coeff ρ ≠ 0 := by
  have hp : Real.log 17 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn := div_ne_zero (Complex.ofReal_ne_zero.mpr hp)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  filter_upwards [(dyadicLimit h).eventually_ne hn] with T hT
  by_contra! bounded
  have hsub : cuts T ⊆ cuts (T+T) := by
    intro ρ hρ
    obtain ⟨⟨h₀,h₁,hi⟩, hz⟩ := memCuts.mp hρ
    exact memCuts.mpr ⟨⟨h₀,h₁,hi.trans (by exact_mod_cast Nat.le_add_right T T)⟩, hz⟩
  have eq : ∑ ρ ∈ cuts T, twisted ρ = ∑ ρ ∈ cuts (T+T), twisted ρ := by
    refine Finset.sum_subset hsub ?_
    intro ρ hρ hs
    obtain ⟨⟨h₀,h₁,hi⟩, hz⟩ := memCuts.mp hρ
    have hlo : (T : ℝ) < |ρ.im| := lt_of_not_ge (fun ht => hs
      (memCuts.mpr ⟨⟨h₀,h₁,ht⟩,hz⟩))
    rw [twisted, bounded ρ h₀ h₁ hlo hi, mul_zero]
  have factor : 2 * normFactor (T + T) = normFactor T := by
    unfold normFactor
    rw [Nat.cast_add, ← two_mul, mul_inv]
    push_cast
    ring
  apply hT
  change 2 * aggregate (T+T) - aggregate T = 0
  unfold aggregate
  rw [eq, ← mul_assoc, factor, sub_self]

theorem arbitrarilyHigh (h : LandauInput) (K : ℕ) :
    ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ (K : ℝ) < |ρ.im| ∧ four coeff ρ ≠ 0 := by
  obtain ⟨T, hT, ρ, h₀, h₁, hi, _, hne⟩ :=
    ((eventually_ge_atTop K).and (dyadicWitness h)).exists
  exact ⟨ρ,h₀,h₁,lt_of_le_of_lt (by exact_mod_cast hT) hi,hne⟩

theorem thetaFromLandau (h : LandauInput) :
    sSup (Complex.re '' unequal) = 1 / 2 := by
  obtain ⟨ρ,h₀,h₁,_,hne⟩ := arbitrarilyHigh h 0
  exact theta ⟨ρ, projection h₀ h₁ hne⟩

theorem infiniteMismatch (h : LandauInput) : unequal.Infinite := by
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image (fun ρ : ℂ => |ρ.im|)).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt b
  obtain ⟨ρ,h₀,h₁,hi,hne⟩ := arbitrarilyHigh h K
  exact (hK.trans hi).not_ge (hb ⟨ρ, projection h₀ h₁ hne, rfl⟩)

end Twist17
end

#print axioms Twist17.finitePoints
#print axioms Twist17.aggregateLimit
#print axioms Twist17.dyadicLimit
#print axioms Twist17.dyadicWitness
#print axioms Twist17.arbitrarilyHigh
#print axioms Twist17.thetaFromLandau
#print axioms Twist17.infiniteMismatch
