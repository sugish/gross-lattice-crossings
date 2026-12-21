import GrossCrossings.Directional.LawBestSpan
import GrossCrossings.Directional.LawLongSpan
import GrossCrossings.Directional.LawNearSpan
import GrossCrossings.Directional.LawShortSpan
import GrossCrossings.Directional.LawNormRows

/-!
# A single ramified algebra suffices for the distribution

The algebra is chosen for each prime before taking the cutoffs in the
distribution. It maximizes the within-algebra cutoff among rational spans.
Every obstruction can be realized inside some such span. The upper
comparison and a finite mesh suffice to compare the normalized cutoffs.
-/
noncomputable section
open Filter Topology
namespace GrossCrossings.Directional.GrossBridge
open LongAxis GrossModel OrderSubring

def bestMaximum (p : ℕ) := maximalMaximum (bestAlgebra p)

private theorem bounds {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    ∀ S : Subring H, Nonempty (TraceBasis p S) →
      maximalMaximum (Algebra.adjoin ℚ (S : Set H)) ≤ bestMaximum p :=
  fun _ ⟨O⟩ => span_le_best hp hs O

theorem best_close :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
      |primeRatio bestMaximum p - primeRatio matrixMaximum p| ≤ ε := by
  apply near_span
  · filter_upwards [eventually_ge_atTop 1468408] with p hs
    intro hp
    have h : p < 6 * bestMaximum p := (best_ramification hp hs).2.2
    have h' : bestMaximum p ≤ matrixMaximum p :=
      (best_le_type hp hs).trans_eq (type_eq_matrix hp.pos)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hl : (p:ℝ) < 6 * (bestMaximum p:ℝ) := by exact_mod_cast h
    exact ⟨(lt_div_iff₀ hp').mpr (by linarith),
      div_le_div_of_nonneg_right (by exact_mod_cast h') hp'.le⟩
  · intro p hp hs x δ _ _ h
    exact short_span_ratio_gt hp hs (bounds hp hs) norm_rows h
  · intro x hx
    obtain ⟨N,hN⟩ := exists_nat_gt ((36*x)^2)
    filter_upwards [eventually_ge_atTop 1468408,eventually_ge_atTop N] with p hs h
    intro hp hl
    exact long_span_ratio_gt hp hs (bounds hp hs) hx
      (hN.le.trans (by exact_mod_cast h)) hl

theorem best_close_gross :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
      |primeRatio bestMaximum p - primeRatio grossMaximum p| ≤ ε := by
  intro ε hε
  filter_upwards [best_close ε hε] with p h
  intro hp
  rw [primeRatio,primeRatio,gross_eq_matrix hp.pos]
  exact h hp

end GrossCrossings.Directional.GrossBridge
end
#print axioms GrossCrossings.Directional.GrossBridge.best_close
#print axioms GrossCrossings.Directional.GrossBridge.best_close_gross
