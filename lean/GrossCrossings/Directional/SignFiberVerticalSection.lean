import GrossCrossings.Directional.SignFiberVerticalDecay
import GrossCrossings.Directional.SignFiberHorizontalExp

/-!
# A conditional section of the signed-fiber moment

Formula (4) in §4 of `poisson-fiber-law.md` is proved here for the finite
conditional experiment with the internal rows and external signs fixed.
The external tuples are counted with their primitive multiplicities.
Only tuples passing the vertical test incur horizontal error.
-/

namespace GrossCrossings.Directional.SignFiberVerticalSection

open MeasureTheory Real SignFiberArc SignFiberGrid SignFiberIndependence
open SignFiberVerticalPartial SignFiberVerticalDecay SignFiberVerticalSieve

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- External primitive tuples with no free sign. -/
abbrev outside (N : ι → ℕ) := avoiding (freeSigns (vertical N))

/-- Restore the external inputs. The denominator counts every retained
tuple, including those failing the vertical test. -/
def average (N : ι → ℕ) (σ : ι → Bool) (t : AddCircle (1 : ℝ)) (h : ℝ)
    (F : (∀ i, Point (N i)) → ℝ) :=
  (∑ x ∈ outside N, if ‖total N σ t x‖ ≤ h then F x else 0) / (outside N).card

/-- Connect the vertical measure to the finite arithmetic average. -/
theorem sample_integral (N : ι → ℕ) (G : (∀ i, Point (N i)) → ℝ) :
    (∫ x, G x ∂sample N) = (∑ x ∈ outside N, G x) / (outside N).card := by
  have hi : Integrable G (Measure.count.restrict (↑(outside N) : Set (∀ i, Point (N i)))) :=
    Integrable.of_finite
  unfold sample
  dsimp only
  rw [integral_smul_measure, setIntegral_finset (outside N) hi]
  simp [Measure.real_def, div_eq_inv_mul, outside]

/-- The horizontal error is charged only on passing external tuples.
There are no conditions on F outside the retained vertical pass set. -/
theorem local_cost (N : ι → ℕ) (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    {h z η : ℝ} {r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (F : (∀ i, Point (N i)) → ℝ)
    (hin : ∀ x ∈ outside N, ‖total N σ t x‖ ≤ h →
      |F x - profile z r (‖total N σ t x‖ / h)| ≤ η) :
    |average N σ t h F - ∫ x, profile z r (‖total N σ t x‖ / h) ∂sample N| ≤
      η * (sample N).real {x | |‖total N σ t x‖| ≤ h} := by
  let P (x : ∀ i, Point (N i)) := ‖total N σ t x‖ ≤ h
  have hpt (x) (hx : x ∈ outside N) :
      |(if P x then F x else 0) - profile z r (‖total N σ t x‖ / h)| ≤
        if P x then η else 0 := by
    by_cases hpass : P x
    · rw [if_pos hpass, if_pos hpass]
      exact hin x hx hpass
    · have hout : h < |‖total N σ t x‖| := by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact lt_of_not_ge hpass
      rw [if_neg hpass, if_neg hpass, profile_off hh hr hout, sub_zero, abs_zero]
  simp only [abs_of_nonneg (norm_nonneg _)]
  rw [average, sample_integral, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (outside N).card), ← Finset.sum_sub_distrib,
    sample_real N P, freq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The explicit vertical error for the retained external coordinates. -/
def discrepancy (N : ι → ℕ) : ℝ :=
  4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ)

/-- Formula (4) with h = us. The central arc has length 2h, so the
pointwise horizontal error η enters with coefficient 2h. -/
theorem section_bound (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    {h z η : ℝ} {r : ℕ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (hz : 0 < z) (hr : 0 < r) (hη : 0 ≤ η)
    (F : (∀ i, Point (N i)) → ℝ)
    (hin : ∀ x ∈ outside N, ‖total N σ t x‖ ≤ h →
      |F x - profile z r (‖total N σ t x‖ / h)| ≤ η) :
    |average N σ t h F - h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤
      2 * h * η + (1 + η) * discrepancy N := by
  have harc := sample_arcBound N hN hc σ t hh' h ⟨hh.le, le_rfl⟩
  have hmass : (sample N).real {x | |‖total N σ t x‖| ≤ h} ≤ 2 * h + discrepancy N := by
    unfold discrepancy
    linarith only [(abs_le.mp harc).2]
  have hhoriz := (local_cost N σ t hh hr F hin).trans (mul_le_mul_of_nonneg_left hmass hη)
  have hvert := sample_profile N hN hc σ t hh hh' hz hr
  refine (abs_sub_le _ _ _).trans ((add_le_add hhoriz hvert).trans ?_)
  unfold discrepancy
  exact le_of_eq (by ring)

/-- With twice the pointwise bound as horizontal error H, formula (4)
has the form us·H + (1+H)·ε where ε is any vertical majorant. -/
theorem section_scaled (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    {u s z H ε : ℝ} {r : ℕ} (hu : 0 < u) (hs : 0 < s) (hus : u * s ≤ 1 / 2)
    (hz : 0 < z) (hr : 0 < r) (hH : 0 ≤ H) (hε : discrepancy N ≤ ε)
    (F : (∀ i, Point (N i)) → ℝ)
    (hin : ∀ x ∈ outside N, ‖total N σ t x‖ ≤ u * s →
      |F x - profile z r (‖total N σ t x‖ / (u * s))| ≤ H / 2) :
    |average N σ t (u * s) F - (u * s) * ∫ y in (-1 : ℝ)..1, profile z r y| ≤
      u * s * H + (1 + H) * ε := by
  refine (section_bound N hN hc σ t (mul_pos hu hs) hus hz hr (show 0 ≤ H / 2 by positivity)
    F hin).trans ?_
  have hpos : 0 ≤ discrepancy N := by unfold discrepancy; positivity
  rw [show 2 * (u * s) * (H / 2) = u * s * H by ring]
  exact add_le_add le_rfl (mul_le_mul (by linarith) hε hpos (by positivity))

open SignFiberHorizontalExp SignFiberClipped

/-- The conditional fraction in (4), averaged over external inputs. Each
internal row is prescribed by one primitive pair. The horizontal arc
center may depend arbitrarily on the full external tuple. -/
def fractionAverage {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : ι → ℕ) (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    (L : κ → ℕ) (y : ∀ j, Point (L j))
    (c : (∀ i, Point (N i)) → AddCircle (1 : ℝ)) (h z : ℝ) (r : ℕ) : ℝ :=
  average N σ t h fun x =>
    fraction L y (c x) (min 1 (width (‖total N σ t x‖ / h) / z)) r

/-- No discrepancy assumptions on either the horizontal or vertical inputs.
Coprimality within each block suffices for this conditional estimate. -/
theorem fraction_bound {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) (hcN : Pairwise (fun i j => (N i).Coprime (N j)))
    (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    (L : κ → ℕ) (hL : ∀ i, 2 ≤ L i) (hcL : Pairwise (fun i j => (L i).Coprime (L j)))
    (y : ∀ j, Point (L j)) (c : (∀ i, Point (N i)) → AddCircle (1 : ℝ))
    {h z : ℝ} {r m : ℕ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (hz : 0 < z) (hr : 0 < r) (hrm : r ≤ m) :
    |fractionAverage N σ t L y c h z r - h * ∫ v in (-1 : ℝ)..1, profile z r v| ≤
      2 * h * envelope m (Fintype.card κ) +
        (1 + envelope m (Fintype.card κ)) * discrepancy N := by
  unfold fractionAverage
  apply section_bound N hN hcN σ t hh hh' hz hr (envelope_nonneg _ _)
  intro x _ _
  exact profile_bound L hcL y hL hrm hz (c x) _

universe v w

/-- Both blocks grow proportionally to m. The horizontal contribution
retains the factor us, uniformly in the fixed height within each conditional experiment. -/
theorem fraction_eventually {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      δ * m ≤ (Fintype.card I : ℝ) → (∀ i, 3 ≤ N i) →
      Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ (σ : I → Bool) (t : AddCircle (1 : ℝ))
        (K : Type w) [Fintype K] [DecidableEq K] (L : K → ℕ),
        δ * m ≤ (Fintype.card K : ℝ) → (∀ i, 2 ≤ L i) →
        Pairwise (fun i j => (L i).Coprime (L j)) →
        ∀ (y : ∀ j, Point (L j)) (c : (∀ i, Point (N i)) → AddCircle (1 : ℝ))
          (u s : ℝ) (r : ℕ), 0 < u → 0 < s → u * s ≤ 1 / 2 → 0 < r → r ≤ m →
          |fractionAverage N σ t L y c (u * s) (s / u) r -
            (u * s) * ∫ v in (-1 : ℝ)..1, profile (s / u) r v| ≤
            2 * (u * s) * exp (-δ / 128 * (m : ℝ)) +
              (1 + exp (-δ / 128 * (m : ℝ))) * exp (-b * (m : ℝ) * log m) := by
  have hd : 0 < δ := by linarith
  filter_upwards [envelope_exp hd, error_eventually_log hb hb'] with m hhor hver
  intro I _ _ N hk hN hcN σ t K _ _ L hj hL hcL y c u s r hu hs hus hr hrm
  have hK : Nonempty K := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp ((mul_pos hd (Nat.cast_pos.mpr (hr.trans_le hrm))).trans_le hj))
  have h1 := hhor _ hj
  have h2 : discrepancy N ≤ exp (-b * (m : ℝ) * log m) :=
    hver _ _ hk (factorial_le_product N (fun i => lt_of_lt_of_le (by decide) (hN i)) hcN)
  have he : 0 ≤ discrepancy N := by unfold discrepancy; positivity
  refine (fraction_bound N hN hcN σ t L hL hcL y c (mul_pos hu hs) hus
    (div_pos hs hu) hr hrm).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul (add_le_add le_rfl h1) h2 he (by positivity))

end
end GrossCrossings.Directional.SignFiberVerticalSection
