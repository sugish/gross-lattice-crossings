import GrossCrossings.Directional.ArrivalLimit
import GrossCrossings.Directional.ArrivalPopulationLog

/-!
# Dyadic first-arrival upper bound for prime determinant matrices

The only input needed to apply the result to any other family of primes
is the implication from membership in that family to an integral matrix
witness. For the matrix set itself even this implication is automatic.
-/
namespace GrossCrossings.Directional.Arrival
open Real Filter Finset
open scoped Topology
noncomputable section

theorem dyadic_vanishing {H : ℕ → ℝ} {S : ℕ → Finset ℕ} {C : ℝ}
    (hc : 1 ≤ C) (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, S n ⊆ population n)
    (hw : ∀ᶠ n in atTop, ∀ p ∈ S n, Witness C (√(H n)) p) :
    Tendsto (fun n => ((S n).card : ℝ) / (population n).card) atTop (𝓝 0) := by
  refine vanishing_proportion (c := log 4 / 12) hc
    (div_pos (Real.log_pos (by norm_num)) (by norm_num)) tendsto_natCast_atTop_atTop hn
    hsmall ?_ hw ?_
  · filter_upwards [hp] with n h p h'
    obtain ⟨hpr,hl,hr⟩ := mem_population.mp (h h')
    exact ⟨hpr,by exact_mod_cast hl, by exact_mod_cast hr⟩
  · filter_upwards [eventually_ge_atTop 8192] with n h
    exact population_lower h

open Classical in
def nearPrimes (C h : ℝ) (n : ℕ) : Finset ℕ :=
  (population n).filter (Witness C (√h))

theorem nearPrimes_vanishing {H : ℕ → ℝ} {C : ℝ}
    (hc : 1 ≤ C) (hn : ∀ᶠ n in atTop, 0 ≤ H n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(2/7:ℝ) * H n) atTop (𝓝 0)) :
    Tendsto (fun n => ((nearPrimes C (H n) n).card : ℝ) / (population n).card)
      atTop (𝓝 0) := by
  classical
  apply dyadic_vanishing (S := fun n => nearPrimes C (H n) n) hc hn hsmall
  · exact Eventually.of_forall fun _ => filter_subset _ _
  · exact Eventually.of_forall fun _ _ h => (mem_filter.mp h).2

end
end GrossCrossings.Directional.Arrival
