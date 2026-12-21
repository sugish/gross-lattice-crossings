import GrossCrossings.Directional.LawAxisGap
import GrossCrossings.Directional.GrossMaximalLimits

/-!
# From primitive Gross counts to the tests on marked axes

The order-basis and order-type versions have no classification
hypothesis. The final statement about all maximal orders in a given
rational algebra records the separate classification input explicitly.
-/

open Filter Topology
namespace GrossCrossings.Directional.GrossBridge
open LongAxis GrossModel OrderSubring

variable {x : ℝ}

private theorem transfer_gap {B : ℕ → ℕ}
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → B p = matrixMaximum p) (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio B p ≤ 1/6+1/(6*x)+δ ↔
        ¬ ShortHit p x δ ∧ ¬ LongCondition p x) := by
  filter_upwards [matrix_gap hx] with δ hδ
  filter_upwards [he,hδ] with p hB h
  intro hp
  rw [primeRatio,hB hp]
  exact h hp

/-- Intrinsic Gross lattice counts from integral order bases. -/
theorem gross_gap (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio grossMaximum p ≤ 1/6+1/(6*x)+δ ↔
        ¬ ShortHit p x δ ∧ ¬ LongCondition p x) :=
  transfer_gap (Eventually.of_forall fun _ hp => gross_eq_matrix hp.pos) hx

/-- Nonconjugate types of orders with the given trace determinant. -/
theorem type_gap (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio typeMaximum p ≤ 1/6+1/(6*x)+δ ↔
        ¬ ShortHit p x δ ∧ ¬ LongCondition p x) :=
  transfer_gap (Eventually.of_forall fun _ hp => type_eq_matrix hp.pos) hx

/-- All maximal orders in each specified algebra, conditional on the
classification of that algebra at all sufficiently large primes. -/
theorem maximal_gap (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ p : ℕ in atTop, p.Prime → RationalClass p (A p)) (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio (fun q => maximalMaximum (A q)) p ≤ 1/6+1/(6*x)+δ ↔
        ¬ ShortHit p x δ ∧ ¬ LongCondition p x) := by
  refine transfer_gap ?_ hx
  filter_upwards [hc,eventually_ge_atTop 1468408] with p hp hs
  exact fun h => maximal_eq_matrix h hs (hp h)

end GrossCrossings.Directional.GrossBridge

#print axioms GrossCrossings.Directional.GrossBridge.gross_gap
#print axioms GrossCrossings.Directional.GrossBridge.type_gap
#print axioms GrossCrossings.Directional.GrossBridge.maximal_gap
