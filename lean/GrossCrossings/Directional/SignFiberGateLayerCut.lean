import GrossCrossings.Directional.SignFiberGateLayer
import GrossCrossings.Directional.SignFiberGateCutSum

/-!
# Finite mixtures up to a moving height cutoff

Only the interval endpoint changes. The radius appearing in each
disk predicate stays fixed at u. A common conditional error costs its
size times the actual mass of the layer, with no cardinality loss.
-/

namespace GrossCrossings.Directional.SignFiberGateLayerCut

open Real MeasureTheory Finset SignFiberGrid SignFiberTilt SignFiberDiskEvent
  SignFiberVerticalPattern SignFiberPins SignFiberHaarPair SignFiberGateSplit
  SignFiberGateLayer SignFiberGateCutSum
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An arbitrary measurable variation of the shear and two-torsion shift
is permitted. The pin for each external block can also be chosen freely. -/
theorem moving (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι)
    {β t₁ t₂ : ℝ → ℝ} (u Z : ℝ) (hβ : Measurable β) (hm₁ : Measurable t₁)
    (hm₂ : Measurable t₂) (h₁ : ∀ s, (2 : ℕ) • (t₁ s : Circle) = 0)
    (h₂ : ∀ s, (2 : ℕ) • (t₂ s : Circle) = 0) (n k : ℕ)
    (o : ∀ J : Layer ι k, ↥J.valᶜ) :
    Icut u Z (fun s => layer N i s (β s) u (t₁ s) (t₂ s) n k) =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        Icut u Z (fun s => rowsMean N J.val (o J) s (β s) u (t₁ s) (t₂ s) n) := by
  simp_rw [fun s => layer_rows N hN i s (β s) u (t₁ s) (t₂ s) (h₁ s) (h₂ s) n k o]
  simp only [Icut_eq]
  exact weighted_integral (u * Z / 4) (fun J : Layer ι k => mass univ (probability N) J.val)
    (fun J s => rowsMean N J.val (o J) s (β s) u (t₁ s) (t₂ s) n)
    (fun J => SignFiberGateOverlap.rowsMean_measurable N J.val (o J) hβ hm₁ hm₂ u n)
    (fun J s => rows_bound N J.val (o J) s (β s) u (t₁ s) (t₂ s) n)

/-- Fixed parameters, with the finite input average exposed for use with
single-pattern bounds. All rows use the same q in the threshold test. -/
theorem layer_integral (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (i : ι) (β u Z t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (n k : ℕ) (hk : k < Fintype.card ι) :
    Icut u Z (fun s => layer N i s β u t₁ t₂ n k) =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        Icut u Z (fun s => (∑ q : ↥(event N J.val),
          if n ≤ ∑ σ ∈ pins (pin hk J), (diskHits N J.val σ q.val s β u t₁ t₂).card
          then (1 : ℝ) else 0) / (event N J.val).card) := by
  exact moving N hN i (β := fun _ => β) (t₁ := fun _ => t₁) (t₂ := fun _ => t₂)
    u Z measurable_const measurable_const measurable_const (fun _ => h₁) (fun _ => h₂)
    n k (pin hk)

theorem weight_nonneg (N : ι → ℕ) (hN : ∀ i, 0 < N i) (J : Finset ι) :
    0 ≤ mass univ (probability N) J := by
  let inst : ∀ j, Nonempty (Point (N j)) := fun j => point_nonempty (hN j)
  rw [← free_probability N hN, ← SignFiberIndependence.pattern_probability]
  positivity

/-- A bound for each atom gives a proportionally scaled bound on the
original joint probability of the threshold and the layer. -/
theorem estimate (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι) (β u Z t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (n k : ℕ) (hk : k < Fintype.card ι) {B c e : ℝ}
    (hm : (∑ J : Layer ι k, mass univ (probability N) J.val) = B)
    (he : ∀ J : Layer ι k,
      |Icut u Z (fun s => rowsMean N J.val (pin hk J) s β u t₁ t₂ n) - c| ≤ e) :
    |Icut u Z (fun s => layer N i s β u t₁ t₂ n k) - B * c| ≤ B * e := by
  rw [layer_integral N hN i β u Z t₁ t₂ h₁ h₂ n k hk]
  exact SignFiberGateSum.mixture univ
    (fun J : Layer ι k => mass univ (probability N) J.val)
    (fun J => Icut u Z (fun s => rowsMean N J.val (pin hk J) s β u t₁ t₂ n))
    (fun J _ => weight_nonneg N hN J.val) hm (fun J _ => he J)

end
end GrossCrossings.Directional.SignFiberGateLayerCut
