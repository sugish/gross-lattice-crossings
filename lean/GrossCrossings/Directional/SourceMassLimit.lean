import GrossCrossings.Directional.SourceMassPower
import GrossCrossings.Directional.PartnerScaleUnitLimit

/-!
# Source mass and the dense side of the partner transition

Only a positive proportion of rows has to satisfy the selection
hypotheses. The Fourier coefficient in each selected row still uses
the entire label set of that row. In particular the theorem does not
allow unwanted summands to be deleted before taking the squared norm.
-/

namespace GrossCrossings.Directional.SourceMass

open Finset Filter CriticalEnergy
open PartnerScale (B T X Q weightScale mainScale coprimeMass smoothMean total)
open scoped Topology

noncomputable section

variable {s : ℝ → Finset ℕ} {S : ℝ → ℕ → Finset Label} {w : ℝ → ℕ → Label → ℝ}
  {C ρ A c m n ε : ℝ}

/-- Input about the actual block family. The diagonal lower bound is a
sum of original test squares and the reciprocal sum only concerns prime
divisors of selected determinants. No bound on Fourier mass occurs. -/
def Selection (s : ℝ → Finset ℕ) (S : ℝ → ℕ → Finset Label) (w : ℝ → ℕ → Label → ℝ)
    (C ρ A c m n ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∃ (P : Finset ℕ) (M U H L : ℕ),
    P ⊆ s R ∧ ρ*T R ≤ P.card ∧ ρ*B R ≤ (U:ℝ)^2 ∧ 0 < L ∧
    ∀ D ∈ P, Box C R D M U H L ∧ Selected (S R) (w R) D M U H L A c m n ε

theorem selection_lower (hC : 0 < C) (hρ : 0 < ρ) (hc : 0 < c)
    (hbudget : m^2 * A^2 * (2*n*ε) < c/2)
    (h : Selection s S w C ρ A c m n ε) :
    ∀ᶠ R in atTop, ρ^2*(c/2) * weightScale R ≤ total (s R) (weight (S R) (w R)) := by
  have ht : ContinuousAt (fun δ : ℝ => m^2 * A^2 * (2*n*ε + δ)) 0 := by fun_prop
  have hu := ht.continuousWithinAt (s := Set.Ioi 0)
  have hv := hu.tendsto.eventually (gt_mem_nhds
    (show m^2*A^2*(2*n*ε+(0:ℝ)) < c/2 by simpa using hbudget))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, hδ'⟩ := (hp.and hv).exists
  filter_upwards [eventually_gt_atTop (0:ℝ), h, rate_small hC hd] with R hR hsel hr
  obtain ⟨P,M,U,H,L,hP,hcard,hU,hL,hgood⟩ := hsel
  refine le_trans ?_ (total_lower hP (fun D hD => (hgood D hD).2) hL
    (fun D hD => hr D M U H L (hgood D hD).1) (le_of_lt hδ'))
  have hb : 0 < B R := by rw [PartnerScale.B_eq hR]; positivity
  calc
    _ = ρ*T R * (c/2 * (ρ*B R)) := by rw [PartnerScale.weightScale, PartnerScale.B]; ring
    _ ≤ _ := mul_le_mul hcard (mul_le_mul_of_nonneg_left hU (by positivity))
      (by positivity) (by positivity)

/-- Signature of the source hypothesis in the dense-window theorem. -/
theorem selection_log_lower (hC : 0 < C) (hρ : 0 < ρ) (hc : 0 < c)
    (hbudget : m^2 * A^2 * (2*n*ε) < c/2)
    (h : Selection s S w C ρ A c m n ε) :
    ∀ᶠ R in atTop, ρ^2*(c/2) * weightScale R ≤
      Real.log R ^ 2 * total (s R) (weight (S R) (w R)) := by
  filter_upwards [selection_lower hC hρ hc hbudget h, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with R hr hl
  have hw : 0 ≤ total (s R) (weight (S R) (w R)) :=
    sum_nonneg fun D _ => sum_nonneg fun j _ => weight_nonneg _ _ D j
  exact hr.trans (le_mul_of_one_le_left hw (one_le_pow₀ hl))

/-- The source assumption has been replaced by selection and direct
bounds on the integral blocks and test values. The partner count and
the weighted discrepancy on the full family are separate inputs. -/
theorem probability_one (hC : 0 < C) (hρ : 0 < ρ) (hc : 0 < c)
    (hbudget : m^2 * A^2 * (2*n*ε) < c/2)
    (h : Selection s S w C ρ A c m n ε)
    {η a b l u I c' k : ℝ} {F : ℝ → ℝ}
    (hη : 1 / 7 < η) (hF : PartnerScale.Subpower F) (hc' : 0 < c')
    (hk : 0 < k) (hI : 0 < I) (hl : 0 < l) (hu : 0 < u) (ha : a < l) (hb : u < b)
    (ψ : ℝ → ℝ) (hsupp : ∀ t, ψ t ≠ 0 → l ≤ t ∧ t ≤ u)
    (mult : ℝ → ℕ → ℕ) (x : ℝ → ℝ) (hs : PartnerScale.Box s) (z : ℕ)
    (hdata : ∀ᶠ R in atTop, 1 ≤ Q η R →
      k * X η R ≤ x R ∧
      (∀ D ∈ s R, c' * T R ≤ Real.log R ^ z * coprimeMass (s R) (mult R) D) ∧
      PartnerScale.discrepancy (s R) (weight (S R) (w R))
        (PartnerIncidence.smooth (s R) (mult R) (x R) R ψ)
        (smoothMean (s R) (mult R) (x R) R I) ≤
          F R * mainScale η R * PartnerScale.loss η R) :
    Tendsto (fun R =>
      PartnerScale.probability (s R) (PartnerIncidence.K (s R) (mult R) a b (x R))
        (weight (S R) (w R))) atTop (𝓝 1) := by
  refine PartnerScale.probability_K_one_of_count hη hF hc'
    (by positivity : 0 < ρ^2*(c/2)) hk hI hl hu ha hb ψ hsupp s mult
      (fun R => weight (S R) (w R)) x hs z ?_
  filter_upwards [selection_log_lower hC hρ hc hbudget h, hdata] with R hr hd
  intro hq
  obtain ⟨hx,hm,he⟩ := hd hq
  exact ⟨fun D _ j _ => weight_nonneg _ _ D j, hx, hm, he, hr⟩

end
end GrossCrossings.Directional.SourceMass
