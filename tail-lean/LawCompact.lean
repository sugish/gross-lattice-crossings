import LawMeasure

/-!
# Existence of a weak prime law from Cauchy averages

A compact interval need only contain the statistic from some prime onwards.
Adding its finitely many exceptional values gives a compact set carrying every
empirical law. The bounded Lipschitz criterion then promotes convergence of
a subsequence to convergence of the full sequence.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open scoped Classical ENNReal

def primeAverage (g : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ p ∈ X.primesLE, g p) / Nat.primeCounting X

theorem primeLaw_integral (z : ℕ → ℝ) {X : ℕ} (hX : 2 ≤ X)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂(primeLaw z X : Measure ℝ)) = primeAverage (f ∘ z) X := by
  rw [primeLaw]
  erw [dite_eq_left hX]
  change (∫ y, f y ∂((Measure.uniformOfFinset X.primesLE).map z)) = _
  rw [integral_map (measurable_of_countable z).aemeasurable hf.aestronglyMeasurable,
    Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      ← Finset.mul_sum, primeAverage, Function.comp_apply, div_eq_inv_mul]
  · intro p _
    refine (integrable_dirac (by finiteness)).smul_measure ?_
    have hπ : Nat.primeCounting X ≠ 0 := by
      rw [Ne, Nat.primeCounting_eq_zero_iff]
      omega
    rw [Nat.primesLE_card_eq_primeCounting]
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hπ)

theorem primeLaw_compact {z : ℕ → ℝ} {a b : ℝ}
    (hz : ∀ᶠ p : ℕ in atTop, p.Prime → z p ∈ Icc a b) :
    IsCompact (closure (range (primeLaw z))) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hz
  let K := insert (0 : ℝ) (Icc a b ∪ (z '' Iio n))
  have hK : IsCompact K :=
    (isCompact_Icc.union ((finite_Iio n).image z).isCompact).insert _
  have hmem : ∀ p : ℕ, p.Prime → z p ∈ K := by
    intro p hp
    rcases lt_or_ge p n with h|h
    · exact mem_insert_of_mem _ (Or.inr ⟨p,h,rfl⟩)
    · exact mem_insert_of_mem _ (Or.inl (hn p h hp))
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  refine ⟨K,hK,?_⟩
  rintro _ ⟨_,⟨X,rfl⟩,rfl⟩
  by_cases hX : 2 ≤ X
  · rw [primeLaw]
    erw [dite_eq_left hX]
    change ((Measure.uniformOfFinset X.primesLE).map z) Kᶜ ≤ _
    rw [Measure.map_apply (measurable_of_countable z) hK.measurableSet.compl,
      Measure.uniformOfFinset_apply]
    have hempty : X.primesLE.filter (fun p => p ∈ z ⁻¹' Kᶜ) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp
      exact fun h => h (hmem p (Nat.prime_of_mem_primesLE hp))
    rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact hε.le
  · rw [primeLaw]
    erw [dite_eq_right hX]
    change Measure.dirac (0 : ℝ) Kᶜ ≤ _
    have h0 : (0 : ℝ) ∈ K := mem_insert _ _
    simp [Measure.dirac_apply, h0]

/-- A limit probability law exists if every bounded Lipschitz test has
Cauchy averages over primes and the values are eventually bounded. -/
theorem weak_of_cauchy {z : ℕ → ℝ} {a b : ℝ}
    (hz : ∀ᶠ p : ℕ in atTop, p.Prime → z p ∈ Icc a b)
    (hc : ∀ f : ℝ → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
      (∃ L, LipschitzWith L f) → CauchySeq (primeAverage (f ∘ z))) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw z) atTop (𝓝 μ) := by
  obtain ⟨μ,_,φ,hφ,hsub⟩ := (primeLaw_compact hz).tendsto_subseq
    (x := primeLaw z) (fun n => subset_closure (mem_range_self n))
  refine ⟨μ,tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  intro f hf hL
  have he : (fun X => ∫ y, f y ∂(primeLaw z X : Measure ℝ)) =ᶠ[atTop]
      primeAverage (f ∘ z) := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact primeLaw_integral z hX f hL.choose_spec.continuous
  have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp hsub f hf hL
  refine Tendsto.congr' he.symm
    (tendsto_nhds_of_cauchySeq_of_subseq (hc f hf hL) hφ.tendsto_atTop ?_)
  exact htest.congr' (he.comp_tendsto hφ.tendsto_atTop)

end LowerLaw
end

#print axioms LowerLaw.primeLaw_integral
#print axioms LowerLaw.primeLaw_compact
#print axioms LowerLaw.weak_of_cauchy
