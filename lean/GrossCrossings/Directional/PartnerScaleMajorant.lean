import GrossCrossings.Directional.PartnerScaleMobius
import GrossCrossings.Directional.PartnerPoissonShell

/-!
# Pointwise majorization for the large Möbius divisors

The dilation of a periodized test literally selects a subset of its
integer representatives. Positivity then compares it with the entire
periodization. Summing over divisors counts each block at most τ(E)
times, uniformly in the real phase and in the cutoff.
-/

namespace GrossCrossings.Directional.PartnerScale
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

variable {A B δ : ℝ} {ψ : ℝ → ℝ} {b : ℕ}

/-- Exact finite representative formula for the term with divisor b. -/
theorem periodized_multiples (y : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    periodized ψ (δ / b) (y / b) =
      ∑ n ∈ representatives A B δ y with (b : ℤ) ∣ n, ψ ((y - n) / δ) := by
  rw [multiples_sum _ _ hb (zero_off_representatives hδ hsupp), periodized]
  refine tsum_congr fun k => ?_
  congr 1
  push_cast
  field_simp

theorem periodized_le (y : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hψ : ∀ t, 0 ≤ ψ t) (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    periodized ψ (δ / b) (y / b) ≤ periodized ψ δ y := by
  rw [periodized_multiples y hb hδ hsupp, periodized,
    tsum_eq_sum (zero_off_representatives (y := y) hδ hsupp)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hψ _)

/-- All positive divisors that can occur in this row. -/
def rowDivisors (s : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (s.filter (Nat.Coprime D)).biUnion Nat.divisors

/-- F_b in the individual-grid estimate. Only positive denominators
contribute. For E > 0, membership in E.divisors is exactly b ∣ E. -/
def divisorSlice (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (ψ : ℝ → ℝ) (δ θ : ℝ)
    (b : ℕ) : ℝ :=
  ∑ E ∈ s.filter (Nat.Coprime D), if b ∈ E.divisors then
    (m E : ℝ) * periodized ψ (δ / b) ((E : ℝ) / b * θ) else 0

def tauPeak (s : Finset ℕ) : ℕ := s.sup fun E => E.divisors.card

/-- The sum G over b > P, with the strict real cutoff of the grid proof. -/
def largeDivisors (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ)
    (ψ : ℝ → ℝ) (δ θ P : ℝ) : ℝ :=
  ∑ b ∈ (rowDivisors s D).filter (fun b : ℕ => P < (b : ℝ)), divisorSlice s m D ψ δ θ b

variable (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (θ : ℝ)

theorem divisorSlice_off (hb : b ∉ rowDivisors s D) :
    divisorSlice s m D ψ δ θ b = 0 := by
  refine sum_eq_zero fun E hE => if_neg ?_
  exact fun h => hb (mem_biUnion.mpr ⟨E, hE, h⟩)

theorem largeDivisors_eq_tsum (ψ : ℝ → ℝ) (δ P : ℝ) :
    largeDivisors s m D ψ δ θ P =
      ∑' b : ℕ, if P < (b : ℝ) then divisorSlice s m D ψ δ θ b else 0 := by
  rw [largeDivisors, sum_filter]
  symm
  exact tsum_eq_sum fun b hb => by simp only [divisorSlice_off s m D θ hb, ite_self]

theorem divisorSlice_nonneg (b : ℕ) (hψ : ∀ t, 0 ≤ ψ t) :
    0 ≤ divisorSlice s m D ψ δ θ b := by
  refine sum_nonneg fun E _ => ?_
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hψ _)
  · exact le_rfl

theorem divisorSlice_one (ψ : ℝ → ℝ) (δ : ℝ) (hpos : ∀ E ∈ s, 0 < E) :
    divisorSlice s m D ψ δ θ 1 =
      ∑ E ∈ s.filter (Nat.Coprime D), (m E : ℝ) * periodized ψ δ (E * θ) := by
  refine sum_congr rfl fun E hE => ?_
  have h1 : 1 ∈ E.divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, (hpos E (mem_filter.mp hE).1).ne'⟩
  rw [if_pos h1, Nat.cast_one, div_one, div_one]

/-- Any finite set of divisors is allowed. The bound counts multiplicity
on the partner side exactly, even when a divisor occurs in many rows. -/
theorem sum_divisorSlice_le (J : Finset ℕ) (hδ : 0 < δ)
    (hpos : ∀ E ∈ s, 0 < E) (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    (∑ b ∈ J, divisorSlice s m D ψ δ θ b) ≤
      (tauPeak s : ℝ) * divisorSlice s m D ψ δ θ 1 := by
  rw [divisorSlice_one s m D θ ψ δ hpos, mul_sum]
  unfold divisorSlice
  rw [sum_comm]
  refine sum_le_sum fun E hE => ?_
  rw [← sum_filter]
  let J' := J.filter fun b => b ∈ E.divisors
  have hc : J'.card ≤ tauPeak s :=
    (card_le_card (show J' ⊆ E.divisors from fun _ h => (mem_filter.mp h).2)).trans
      (Finset.le_sup (f := fun E : ℕ => E.divisors.card) (mem_filter.mp hE).1)
  have h0 : 0 ≤ (m E : ℝ) * periodized ψ δ (E * θ) :=
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hψ _)
  calc
    _ ≤ ∑ _ ∈ J', (m E : ℝ) * periodized ψ δ (E * θ) := by
      refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_mul_eq_mul_div]
      exact periodized_le _ (Nat.pos_of_mem_divisors (mem_filter.mp hb).2) hδ hψ hsupp
    _ = (J'.card : ℝ) * ((m E : ℝ) * periodized ψ δ (E * θ)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h0

/-- Pointwise estimate used before the L¹ and L² bounds for G. -/
theorem largeDivisors_bound (P : ℝ) (hδ : 0 < δ)
    (hpos : ∀ E ∈ s, 0 < E) (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    0 ≤ largeDivisors s m D ψ δ θ P ∧
    largeDivisors s m D ψ δ θ P ≤ (tauPeak s : ℝ) * divisorSlice s m D ψ δ θ 1 :=
  ⟨sum_nonneg fun b _ => divisorSlice_nonneg s m D θ b hψ,
    sum_divisorSlice_le s m D θ _ hδ hpos hψ hsupp⟩

/-- Reorder the exact Möbius expansion by b, so that the F_b terms in
the pointwise estimate are the same slices as in the original count. -/
theorem smooth_eq_sum_slices (j : ℕ) {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hpos : ∀ E ∈ s, 0 < E) (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    PartnerIncidence.smooth s m x R ψ D j =
      ∑ b ∈ rowDivisors s D, (μ b : ℝ) *
        divisorSlice s m D ψ (x / R ^ 2) (j / (D : ℝ)) b := by
  rw [smooth_mobius s m D j hx hR hpos hsupp]
  unfold divisorSlice
  simp_rw [mul_sum]
  rw [sum_comm (s := rowDivisors s D)]
  refine sum_congr rfl fun E hE => ?_
  have hsub : E.divisors ⊆ rowDivisors s D :=
    fun _ h => mem_biUnion.mpr ⟨E, hE, h⟩
  symm
  refine (sum_subset hsub (fun b _ hb => by rw [if_neg hb, mul_zero])).symm.trans ?_
  exact sum_congr rfl fun b hb => by rw [if_pos hb, mul_left_comm]

open PartnerPoisson

/-- Identify the divisor condition with the set used in Poisson summation. -/
theorem slice_partners (b : ℕ) (hpos : ∀ E ∈ s, 0 < E) :
    ((s.filter (Nat.Coprime D)).filter (fun E => b ∈ E.divisors)) = partners s D b := by
  ext E
  by_cases hE : E ∈ s
  · simp [partners, hE, Nat.mem_divisors, (hpos E hE).ne']
  · simp [partners, hE]

theorem sample_eq_divisorSlice (j : ZMod D) (b : ℕ) (hpos : ∀ E ∈ s, 0 < E) :
    sample s b δ ψ m j = divisorSlice s m D ψ δ ((j.val : ℝ) / D) b := by
  rw [sample, divisorSlice, ← sum_filter, slice_partners s D b hpos]
  rfl

/-- Any selection of the actual Poisson grid samples, at the same j. -/
theorem sample_majorant (j : ZMod D) (J : Finset ℕ) (hδ : 0 < δ)
    (hpos : ∀ E ∈ s, 0 < E) (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    0 ≤ (∑ b ∈ J, sample s b δ ψ m j) ∧
    (∑ b ∈ J, sample s b δ ψ m j) ≤ (tauPeak s : ℝ) * sample s 1 δ ψ m j := by
  simp_rw [sample_eq_divisorSlice s m D j _ hpos]
  exact ⟨sum_nonneg fun b _ => divisorSlice_nonneg s m D _ b hψ,
    sum_divisorSlice_le s m D _ J hδ hpos hψ hsupp⟩

theorem sample_tail_majorant (j : ZMod D) (P : ℝ) (hδ : 0 < δ)
    (hpos : ∀ E ∈ s, 0 < E) (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    0 ≤ (∑' b : ℕ, if P < (b : ℝ) then sample s b δ ψ m j else 0) ∧
    (∑' b : ℕ, if P < (b : ℝ) then sample s b δ ψ m j else 0) ≤
      (tauPeak s : ℝ) * sample s 1 δ ψ m j := by
  simp_rw [sample_eq_divisorSlice s m D j _ hpos, ← largeDivisors_eq_tsum]
  exact largeDivisors_bound s m D _ P hδ hpos hψ hsupp

theorem smooth_eq_sum_sample (j : ZMod D) {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hpos : ∀ E ∈ s, 0 < E) (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    PartnerIncidence.smooth s m x R ψ D j.val =
      ∑ b ∈ rowDivisors s D, (μ b : ℝ) * sample s b (x / R ^ 2) ψ m j := by
  simp_rw [sample_eq_divisorSlice s m D j _ hpos]
  exact smooth_eq_sum_slices s m D j.val hx hR hpos hsupp

open MeasureTheory

/-- The unweighted circle term for one divisor, on the same support
as the corresponding Poisson sample. -/
theorem mainTerm_eq_slice (b : ℕ) (hpos : ∀ E ∈ s, 0 < E) :
    mainTerm s D b δ ψ m =
      ∑ E ∈ s.filter (Nat.Coprime D), if b ∈ E.divisors then
        δ / b * (∫ z, ψ z) * (m E : ℝ) else 0 := by
  rw [mainTerm, mul_sum, ← sum_filter, slice_partners s D b hpos]

/-- The Möbius-weighted sum of the continuous main terms is exactly
the smooth arithmetic mean on the row, using the integral of ψ. -/
theorem smoothMean_eq_sum_mainTerm (ψ : ℝ → ℝ) (x R : ℝ)
    (hpos : ∀ E ∈ s, 0 < E) :
    smoothMean s m x R (∫ z, ψ z) D =
      ∑ b ∈ rowDivisors s D, (μ b : ℝ) * mainTerm s D b (x / R ^ 2) ψ m := by
  rw [smoothMean, unitMass, mul_sum]
  simp_rw [mainTerm_eq_slice s m D _ hpos, mul_sum]
  rw [sum_comm (s := rowDivisors s D)]
  refine sum_congr rfl fun E hE => ?_
  have hsub : E.divisors ⊆ rowDivisors s D :=
    fun _ h => mem_biUnion.mpr ⟨E, hE, h⟩
  have hφ := BlockUnit.totient_ratio (hpos E (mem_filter.mp hE).1).ne'
  rw [mul_div_assoc (m E : ℝ), ← hφ, mul_sum, mul_sum]
  symm
  refine (sum_subset hsub (fun b _ hb => by rw [if_neg hb, mul_zero])).symm.trans ?_
  refine sum_congr rfl fun b hb => ?_
  rw [if_pos hb]
  ring

/-- Exact centered identity before estimating either half of the
divisor split. It needs no control of the nonconstant Fourier modes. -/
theorem centered_eq_sum_sample (j : ZMod D) {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hpos : ∀ E ∈ s, 0 < E) (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    PartnerIncidence.smooth s m x R ψ D j.val -
        smoothMean s m x R (∫ z, ψ z) D =
      ∑ b ∈ rowDivisors s D, (μ b : ℝ) *
        (sample s b (x / R ^ 2) ψ m j - mainTerm s D b (x / R ^ 2) ψ m) := by
  rw [smooth_eq_sum_sample s m D j hx hR hpos hsupp,
    smoothMean_eq_sum_mainTerm s m D ψ x R hpos, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

end
end GrossCrossings.Directional.PartnerScale
