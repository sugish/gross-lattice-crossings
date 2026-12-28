import GrossCrossings.Directional.PartnerCoprimeGrid
import GrossCrossings.Directional.PartnerScaleProbability

/-!
# Transferring the partner variance to the weighted discrepancy

Section 4 of `short-partners-v21.md` uses Cauchy on each whole grid.
The source weight can vanish off the units. Both second moments are
normalized by D, while the final discrepancy is an unnormalized sum.
-/

namespace GrossCrossings.Directional.PartnerSourceTransfer

open Finset PartnerScale MeasureTheory

/-- Exact conversion to the representatives used by the probability law. -/
theorem sum_grid (D : ℕ) [NeZero D] (f : ℕ → ℝ) :
    (∑ j : ZMod D, f j.val) = ∑ j ∈ range D, f j := by
  refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
  exact fun j hj => ⟨↑j, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

/-- Each pair of normalized second moments gives a factor D in the
unnormalized weighted sum. There is no pointwise bound on w. -/
theorem row (D : ℕ) [NeZero D] (w f : ℕ → ℝ) {H E : ℝ}
    (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hw : (∑ j : ZMod D, w j.val ^ 2) / (D : ℝ) ≤ H ^ 2)
    (hf : (∑ j : ZMod D, f j.val ^ 2) / (D : ℝ) ≤ E ^ 2) :
    (∑ j ∈ range D, w j * |f j|) ≤ (D : ℝ) * H * E := by
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  rw [div_le_iff₀ hD] at hw hf
  rw [← sum_grid D (fun j => w j * |f j|)]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun j : ZMod D => w j.val)
    (fun j : ZMod D => |f j.val|)).trans ?_
  simp only [sq_abs]
  refine (mul_le_mul (Real.sqrt_le_sqrt hw) (Real.sqrt_le_sqrt hf)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_mul (sq_nonneg E),
    Real.sqrt_sq hH, Real.sqrt_sq hE]
  calc
    _ = (Real.sqrt D)^2 * H * E := by ring
    _ = _ := by rw [Real.sq_sqrt hD.le]

/-- Source transfer for arbitrary grid values and row centering constants.
Each hypothesis on grids is local to D in the support. -/
theorem transfer (s : Finset ℕ) (m : ℕ → ℕ) (w y : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    {Dmax H E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hd : ∀ D ∈ s, 0 < D) (hmax : ∀ D ∈ s, (D : ℝ) ≤ Dmax)
    (hw : ∀ D ∈ s, ∀ [NeZero D],
      (∑ j : ZMod D, w D j.val ^ 2) / (D : ℝ) ≤ (H * (m D : ℝ)^2)^2)
    (hy : ∀ D ∈ s, ∀ [NeZero D],
      (∑ j : ZMod D, (y D j.val - c D)^2) / (D : ℝ) ≤ E^2) :
    discrepancy s w y c ≤ Dmax * H * E * ∑ D ∈ s, (m D : ℝ)^2 := by
  rw [discrepancy, mul_sum]
  refine sum_le_sum fun D hD => ?_
  let : NeZero D := ⟨(hd D hD).ne'⟩
  refine (row D (w D) (fun j => y D j - c D) (H := H * (m D : ℝ)^2)
    (by positivity) hE (hw D hD) (hy D hD)).trans ?_
  calc
    _ ≤ Dmax * (H * (m D : ℝ)^2) * E := by gcongr; exact hmax D hD
    _ = _ := by ring

/-- Weighted discrepancy for the coprime numerator count with its
totient mean. The second hypothesis is on the grid of coprime_grid. -/
theorem smooth_discrepancy (s : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (x R : ℝ) (ψ : ℝ → ℝ) {Dmax H E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hd : ∀ D ∈ s, 0 < D) (hmax : ∀ D ∈ s, (D : ℝ) ≤ Dmax)
    (hw : ∀ D ∈ s, ∀ [NeZero D],
      (∑ j : ZMod D, w D j.val ^ 2) / (D : ℝ) ≤ (H * (m D : ℝ)^2)^2)
    (hy : ∀ D ∈ s, ∀ [NeZero D],
      (∑ j : ZMod D, (PartnerIncidence.smooth s m x R ψ D j.val -
        smoothMean s m x R (∫ z, ψ z) D)^2) / (D : ℝ) ≤ E^2) :
    discrepancy s w (PartnerIncidence.smooth s m x R ψ)
      (smoothMean s m x R (∫ z, ψ z)) ≤ Dmax * H * E * ∑ D ∈ s, (m D : ℝ)^2 :=
  transfer s m w _ _ hH hE hd hmax hw hy

open PartnerDecay PartnerPoisson
open scoped ContDiff

/-- The explicit variance bound of coprime_grid at one source denominator. -/
noncomputable def cost (C₁ C₂ : ℝ) (s : Finset ℕ) (m : ℕ → ℕ) (P B Z : ℕ)
    (x R L M : ℝ) (ψ : ℝ → ℝ) (D : ℕ) : ℝ :=
  let δ := x / R ^ 2
  let A := (tauPeak s : ℝ)
  let C := mainTerm s D 1 δ ψ m
  let tail := (M * L + (∫ t, ψ t)) * δ / P *
    ∑ E ∈ s, (E.divisors.card : ℝ) * m E
  let U := C₁ * (peak Z : ℝ) * δ * (∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/((D:ℝ)*δ))) *
    ∑ E ∈ s, (E.divisors.card : ℝ) * (m E : ℝ)^2
  let V := C₂ * (peak (⌈(1:ℝ)/δ⌉₊ * B) : ℝ) * δ * (1 + B/((D:ℝ)*δ)) *
    ∑ E ∈ s, (m E : ℝ)^2
  2 * (U + (2*A*C*tail + A^2*V + tail^2))

/-- Insert the proved arithmetic grid estimate row by row. The remaining
second-moment hypothesis is solely on the source weights. -/
theorem coprime_discrepancy {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (s : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (P B Z : ℕ) (x R L M H : ℝ),
      (∀ D ∈ s, 1 < D) → 0 < P → 0 < x → 0 < R → x / R ^ 2 ≤ 1 →
      (∀ D ∈ s, ∀ E ∈ s, ((E : ℤ)-D).natAbs ≤ B) →
      ⌈(P:ℝ)/(x / R ^ 2)⌉₊ * B ≤ Z →
      0 ≤ L → (∀ t, 0 ≤ ψ t) → (∀ t, ψ t ≠ 0 → 0 < t ∧ t ≤ L) → (∀ t, ψ t ≤ M) →
      0 ≤ H → (∀ D ∈ s, ∀ [NeZero D],
        (∑ j : ZMod D, w D j.val ^ 2) / (D : ℝ) ≤ (H * (m D : ℝ)^2)^2) →
      discrepancy s w (PartnerIncidence.smooth s m x R ψ)
        (smoothMean s m x R (∫ z, ψ z)) ≤
        ∑ D ∈ s, (D : ℝ) * (H * (m D : ℝ)^2) *
          Real.sqrt (cost C₁ C₂ s m P B Z x R L M ψ D) := by
  obtain ⟨C₁,C₂,h₁,h₂,hgrid⟩ := coprime_grid hc hψ
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  intro s m w P B Z x R L M H hd hP hx hR hδ he hz hL hn ht hm hH hw
  have hp : ∀ D ∈ s, 0 < D := fun D hD => Nat.zero_lt_of_lt (hd D hD)
  unfold discrepancy
  refine sum_le_sum fun D hD => ?_
  let : NeZero D := ⟨(hp D hD).ne'⟩
  refine row D (w D) (fun j => PartnerIncidence.smooth s m x R ψ D j -
    smoothMean s m x R (∫ z, ψ z) D) (by positivity) (Real.sqrt_nonneg _) (hw D hD) ?_
  have bound := hgrid s m P B Z x R L M (hd D hD) hP hx hR hδ hp (he D hD) hz hL hn ht hm
  have hnneg : 0 ≤ cost C₁ C₂ s m P B Z x R L M ψ D :=
    le_trans (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg D)) bound
  rw [Real.sq_sqrt hnneg]
  exact bound

end GrossCrossings.Directional.PartnerSourceTransfer
