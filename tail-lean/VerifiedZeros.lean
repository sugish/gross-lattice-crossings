import WindowCore
import Zeta23.ThmE.MainTermChi
import Zeta23.RvM.MainTerm
import Zeta23.GammaFacts.Complete

/-!
# Verified zero-side results for the Gross four-scale sum modulo 24
The two main terms are used with their actual common cutoff (T, 2T].
No explicit formula for primes or Landau formula is assumed.
-/
noncomputable section
namespace VerifiedZeros
open GrossTail24 GrossSeries24 Multiplicity24 Height24 Filter Topology

theorem counts (χ : Char24) : RvmSlope.DyadicCount χ.conductor (Count χ) :=
  WindowCore.dyadic_count (Zeta23.RvM.rvM_main Zeta23.gammaFacts)
    (fun _ _ _ hq hp => Zeta23.ThmE.mainChi hq hp) χ

theorem many :
    ∃ k > (0:ℝ), ∀ᶠ T : ℝ in atTop, k*T / Real.log T ≤
      ((ZeroCountBridge.surviving T).card : ℝ) := by
  obtain ⟨C,hC,h⟩ := bins
  exact ZeroCountBridge.survivors hC (h heights) counts

theorem high (H : ℝ) :
    ∃ t > H, ResidueCount.b t ≠ 0 ∧ point t ∈ unequal ∧
      Tendsto (fun s => (s - point t) * four regular s) (𝓝[≠] (point t))
        (𝓝 (ResidueCount.b t)) :=
  Survival.high many H

theorem infinite : unequal.Infinite := Survival.infinite many

theorem exact_theta : sSup (Complex.re '' unequal) = 1/2 :=
  Survival.exact_theta many

/-- The moving zero sum, without using a prime-count explicit formula. -/
theorem zeros_both : WindowCore.both SignalSigns.R := WindowCore.zero_signs many

/-- The strict prime-count observable, assuming just the classical formula. -/
theorem primes_both (h : ExplicitInput.Lemma4) : WindowCore.both TailObservable.Y :=
  WindowCore.count_signs many h

end VerifiedZeros
end

#print axioms VerifiedZeros.many
#print axioms VerifiedZeros.high
#print axioms VerifiedZeros.infinite
#print axioms VerifiedZeros.exact_theta
#print axioms VerifiedZeros.zeros_both
#print axioms VerifiedZeros.primes_both
