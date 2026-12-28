import GrossCrossings.Directional.SourceMassParity

/-!
# A main term lower bound for the rectangular source

For each nonzero nonnegative continuous compactly supported test and
every parity class the total grouped Fourier mass is at least a fixed
multiple of weightScale R / log R. The same constant works for every
support satisfying the displayed elementary size bounds. The proof
counts all blocks in each determinant before taking squared norms.
-/

open Finset Filter
namespace GrossCrossings.Directional.SourceMass

open PartnerSieve CriticalDensity
open FullDFT (Plane Parity Vec sample height gridSet gridSample gridWeight mem_labels)
open PartnerScale (total weightScale T B)
noncomputable section

variable {φ : Plane → ℝ} {K A n c J R ε : ℝ} {Ω χ : Rect} {D : ℕ}

private theorem budget (hc : 0 < c) (hA : 0 < A) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ 4^2 * A^2 * (2*n*ε+ε) ≤ c/2 := by
  let M := 4^2 * A^2 * (2*n+1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨c/2/M,by positivity,?_⟩
  calc
    _ = M * (c/2/M) := by unfold M; ring
    _ ≤ c/2 := (mul_div_cancel₀ _ hm.ne').le

private theorem select (hK : 1 ≤ K) (hr : 1 ≤ R) (hJ : 2*J ≤ K)
    (hD : D ∈ Ω.support R) (hs : reciprocal D ≤ ε)
    (hb : Row (fibre (Ω.blocks R) D) D (coeff R) (spanU K R) (spanH K R) (threshold R))
    (hm : (fibre (Ω.blocks R) D).card ≤ 4)
    (ha : ∀ ρ U v, 0 ≤ sample φ ρ U v ∧ sample φ ρ U v ≤ A)
    (ρ : Parity) (V : ℝ → Finset Vec) (hc : 0 < c)
    (hd : c * (width R)^2 ≤ ∑ v ∈ V R, (sample φ ρ (width R) v)^2)
    (hv : ∀ v ∈ V R, height v ≤ J * width R)
    (hn : ((V R).card:ℝ) ≤ (2*J+1)^2 * (width R)^2) :
    Selected (gridSet Ω V R) (gridSample φ ρ R) D (coeff R) (spanU K R) (spanH K R)
      (threshold R) A (c/(K+1)^2) 4 ((2*J+1)^2) ε := by
  obtain ⟨hw,hu,_,_⟩ := span_bounds hK hr
  have hr' := zero_lt_one.trans_le hr
  have hk' := zero_lt_one.trans_le hK
  refine ⟨Nat.not_even_iff_odd.mp (fun h => Ω.support_odd hD (even_iff_two_dvd.mp h)),
    fun i _ => ha ρ _ _,?_,hs,fibre (Ω.blocks R) D,V R,hb,short hr' hJ hv,?_,?_,?_,?_⟩
  · refine le_trans ?_ (hd.trans (grid_diagonal hD V φ ρ))
    calc
      _ ≤ c/(K+1)^2 * ((K+1)*width R)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) (by positivity)
      _ = c * (width R)^2 := by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  · exact fun i hi => ((mem_labels i).mp hi).1
  · exact fun i hi => ((mem_labels i).mp hi).2
  · exact_mod_cast hm
  exact hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold width; positivity) hw 2) (sq_nonneg _))

/-- One logarithm suffices, uniformly in the choice of parity. -/
theorem rect_log (Ω : Rect) (hc : HasCompactSupport φ) (hs : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) {J : ℝ} (hJ : 0 < J) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R in atTop, ∀ (ρ : Parity) (V : ℝ → Finset Vec),
      (∀ v ∉ V R, sample φ ρ (width R) v = 0) →
      (∀ v ∈ V R, height v ≤ J * width R) →
      ((V R).card : ℝ) ≤ (2*J+1)^2 * width R ^ 2 →
      d * weightScale R ≤ Real.log R * total (Ω.support R) (gridWeight Ω V φ ρ R) := by
  obtain ⟨χ,hχ⟩ := patch_exists Ω
  obtain ⟨A,hA,ha⟩ := FullDFT.sample_bounded hc hs hp
  obtain ⟨c,hc',hd⟩ := parity_lower hs hp hn
  let K := 1 + 2*J + 2*spread Ω + radius Ω.u₀ Ω.u₁
  have hk : 1 ≤ K := by
    unfold K
    linarith only [hJ,spread_nonneg Ω,radius_nonneg Ω.u₀ Ω.u₁]
  have hj : 2*J ≤ K := by
    unfold K
    linarith only [spread_nonneg Ω,radius_nonneg Ω.u₀ Ω.u₁]
  have hs' : 2*spread Ω ≤ K := by
    unfold K
    linarith only [hJ,radius_nonneg Ω.u₀ Ω.u₁]
  have hu : radius Ω.u₀ Ω.u₁ ≤ K := by
    unfold K
    linarith only [hJ,spread_nonneg Ω]
  have hK := zero_lt_one.trans_le hk
  let b := c/(K+1)^2
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ε,hε,hbud⟩ := budget hb hA (by positivity : 0 < (2*J+1)^2)
  have hχ' := χ.massConst_pos
  refine ⟨χ.massConst/8 * (b/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hd,row_full hχ hk hs' hu,rows_reciprocal hχ hε,
    rows_lower hχ,rate_small (by positivity : 0 < 2*(K+1)) hε] with R hr hd hf hq hn' he
  intro ρ V hV hv hcount
  have hr' := zero_lt_one.trans hr
  have hi := rows_subset hχ hr'
  have h₁ : ∀ D ∈ rows Ω χ R,
      Selected (gridSet Ω V R) (gridSample φ ρ R) D (coeff R) (spanU K R) (spanH K R)
        (threshold R) A b 4 ((2*J+1)^2) ε := by
    intro D hD
    obtain ⟨hw,hm,_⟩ := hf _ hD
    exact select hk hr.le hj (hi hD) (hq _ hD) hw hm ha ρ V hc' (hd ρ (V R) hV) hv hcount
  have ht : 0 < threshold R :=
    Nat.cast_pos.mp ((by positivity : 0 < R^(1/8:ℝ)).trans_le (Nat.le_ceil _))
  have hsum := total_lower hi h₁ ht (fun D hD => he _ _ _ _ _ (hf D hD).2.2) hbud
  have hw : B R ≤ (spanU K R:ℝ)^2 := by
    rw [← width_sq hr']
    exact pow_le_pow_left₀ (by unfold width; positivity) (span_bounds hk hr.le).1 2
  have hl := Real.log_pos hr
  calc
    _ = χ.massConst/8 * T R * (b/2 * B R) := by rw [PartnerScale.weightScale,PartnerScale.B]; ring
    _ ≤ Real.log R * ((rows Ω χ R).card:ℝ) * (b/2 * (spanU K R:ℝ)^2) := by
      have hx : 0 ≤ B R := by rw [← width_sq hr']; positivity
      exact mul_le_mul hn' (mul_le_mul_of_nonneg_left hw (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc (Real.log R)]; exact mul_le_mul_of_nonneg_left hsum hl.le

/-- The interface used by the dense theorem and by the sparse bound. -/
theorem rect_lower (Ω : Rect) (hc : HasCompactSupport φ) (hs : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) {K : ℝ} (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R in atTop, ∀ (ρ : Parity) (V : ℝ → Finset Vec),
      (∀ v ∉ V R, sample φ ρ (width R) v = 0) →
      (∀ v ∈ V R, height v ≤ K * width R) →
      ((V R).card : ℝ) ≤ (2*K+1)^2 * width R ^ 2 →
      d * weightScale R ≤ Real.log R ^ 2 * total (Ω.support R) (gridWeight Ω V φ ρ R) := by
  obtain ⟨d,hd,h⟩ := rect_log Ω hc hs hp hn hK
  refine ⟨d,hd,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1] with R ht hl
  intro ρ V hV hv hm
  have hx := ht ρ V hV hv hm
  have he : 0 ≤ total (Ω.support R) (gridWeight Ω V φ ρ R) :=
    sum_nonneg fun D _ => sum_nonneg fun j _ => weight_nonneg _ _ D j
  exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hl]) he)

end
end GrossCrossings.Directional.SourceMass
