import GrossCrossings.Directional.WindowTransfer

/-!
# From compact test functions to all moving box probabilities

The lift measure for the derivative estimates is τ. The law on shapes
is μ and the arithmetic probability is ν. The two compact tests are
specified by inequalities on the whole space, including their values at
atoms. Smooth equidistribution is needed only for these tests.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowTransfer

open Real Filter MeasureTheory
open scoped Topology

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {τ : Measure Y} {I : Finset ι}
    {d κ p h δ K C : ℝ}

theorem normScale_square (hh : 0 < h) (hw : 0 < δ) :
    normScale d h δ ^ 2 = ((h * δ) ^ (-d)) ^ 2 * (mass h * δ) := by
  have hpos : 0 < mass h := Real.rpow_pos_of_pos hh _
  rw [normScale, mul_pow, ← Real.rpow_mul_natCast (mul_pos hpos hw).le]
  norm_num

/-- The order-zero term can use the volume of the entire event. -/
theorem mass_le_square (hd : 1 ≤ d) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : 0 < δ) (hw' : δ ≤ 1) :
    mass h ≤ normScale d h δ ^ 2 := by
  have hpos := mul_pos hh hw
  have hsmall := mul_le_one₀ hh' hw.le hw'
  have hm : 0 < mass h := Real.rpow_pos_of_pos hh _
  have hi : (h * δ)⁻¹ ≤ (h * δ) ^ (-d) := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_ge hpos hsmall (neg_le_neg hd)
  have hlo : 1 ≤ h * δ * (h * δ) ^ (-d) := by
    simpa only [mul_inv_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_left hi hpos.le
  have h₁ : 1 ≤ δ * (h * δ) ^ (-d) :=
    hlo.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw.le hh') (by positivity))
  have h₂ : 1 ≤ (h * δ) ^ (-d) :=
    h₁.trans (mul_le_of_le_one_left (by positivity) hw')
  have h₃ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h₁ h₂) hm.le
  rw [normScale_square hh hw]
  rw [mul_one] at h₃
  exact h₃.trans_eq (by ring)

def supported (τ : Measure Y) (f : Y → ℝ) (volume bound : ℝ) : Prop :=
  Measurable f ∧ ∃ S : Set Y, MeasurableSet S ∧ τ.real S ≤ volume ∧
    (∀ y ∉ S, f y = 0) ∧ (∀ y ∈ S, |f y| ≤ bound)

/-- A zero-order bound on the whole event or a positive-order bound on
the strips. The derivative values include the height weight. -/
def localized (τ : Measure Y) (d h δ K : ℝ) (f : Y → ℝ) : Prop :=
  supported τ f (K ^ 2 * mass h) K ∨
  supported τ f (K ^ 2 * (mass h * δ)) (K * (h * δ) ^ (-d))

theorem localized_term {f : Y → ℝ} (hd : 1 ≤ d) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : 0 < δ) (hw' : δ ≤ 1)
    (hf : localized τ d h δ K f) :
    ∃ (S : Set Y) (b : ℝ), MeasurableSet S ∧ Measurable f ∧
      (∀ y ∉ S, f y = 0) ∧ (∀ y ∈ S, |f y| ≤ b) ∧
      τ.real S * b ^ 2 ≤ (K ^ 2 * normScale d h δ) ^ 2 := by
  rcases hf with ⟨hf,S,hs,hm,hz,hb⟩ | ⟨hf,S,hs,hm,hz,hb⟩
  · refine ⟨S, K, hs, hf, hz, hb, ?_⟩
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans ?_
    convert mul_le_mul_of_nonneg_left (mass_le_square hd hh hh' hw hw')
      (sq_nonneg (K ^ 2)) using 1 <;> ring
  · refine ⟨S, K * (h * δ) ^ (-d), hs, hf, hz, hb, ?_⟩
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
    rw [mul_pow (K ^ 2), normScale_square hh hw]
    ring

/-- A test with the external smooth estimate and a family of localized
weighted derivatives on the lift. -/
def controlled (μ ν : Measure X) (τ : Measure Y) (I : Finset ι)
    (d κ p h δ K C : ℝ) (F : X → ℝ) : Prop :=
  Integrable F μ ∧ Integrable F ν ∧ ∃ f : ι → Y → ℝ,
    (∀ i ∈ I, localized τ d h δ K (f i)) ∧
    |(∫ x, F x ∂ν) - (∫ x, F x ∂μ)| ≤
      C * p ^ (-κ) * √(∑ i ∈ I, ∫ y, f i y ^ 2 ∂τ)

def coefficient (I : Finset ι) (K C : ℝ) := K ^ 2 + C * (√(I.card : ℝ) * K ^ 2)

/-- A finite test certificate for the sample of interest. Only Haar
strip masses occur in it. -/
def brackets (μ ν : Measure X) (τ : Measure Y) (I : Finset ι)
    (d κ p h δ K C : ℝ) (F : X → ℝ) : Prop :=
  Integrable F μ ∧ Integrable F ν ∧ ∃ (L U : X → ℝ) (S : Set X),
    controlled μ ν τ I d κ p h δ K C L ∧ controlled μ ν τ I d κ p h δ K C U ∧
    L ≤ F ∧ F ≤ U ∧ MeasurableSet S ∧ μ.real S ≤ K * (mass h * δ) ∧
    (∀ x, U x - L x ≤ S.indicator (fun _ => K) x)

theorem compare_tests [IsFiniteMeasure μ] [IsFiniteMeasure τ] {F : X → ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : width d κ p h ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hb : brackets μ ν τ I d κ p h (width d κ p h) K C F) :
    |(∫ x, F x ∂ν) - (∫ x, F x ∂μ)| ≤
      coefficient I K C * (mass h * width d κ p h) := by
  let w := width d κ p h
  have hw' : 0 < w := width_pos _ _ hp hh
  have hm : 0 < mass h := Real.rpow_pos_of_pos hh _
  have hnorm : 0 ≤ K ^ 2 * normScale d h w := by unfold normScale; positivity
  obtain ⟨hmF, hnF, L, U, S, ⟨hmL,hnL,f,hf,hl⟩, ⟨hmU,hnU,g,hg,hu⟩,
    hlo, hhi, hs, hsize, hgap⟩ := hb
  have hbound : (∫ x, U x ∂μ) - (∫ x, L x ∂μ) ≤ K ^ 2 * (mass h * w) := by
    rw [← integral_sub hmU hmL]
    refine (integral_mono (hmU.sub hmL) ((integrable_const K).indicator hs) hgap).trans ?_
    rw [integral_indicator_const _ hs, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hsize hK).trans_eq ?_
    dsimp [w]
    ring
  refine compare (K := √(I.card : ℝ) * K ^ 2) (B := K ^ 2)
    (zero_le_one.trans hd) hp hh hC hnL hnF hnU hlo hhi ?_ ?_ hl hu ?_ ?_
  · exact (sub_le_sub (integral_mono hmF hmU hhi) le_rfl).trans hbound
  · exact (sub_le_sub le_rfl (integral_mono hmL hmF hlo)).trans hbound
  · refine (strip_norm (I := I) (μ := τ) (f := f) hnorm
      (fun i hi => localized_term hd hh hh' hw' hw (hf i hi))).trans_eq ?_
    exact (mul_assoc _ _ _).symm
  · refine (strip_norm (I := I) (μ := τ) (f := g) hnorm
      (fun i hi => localized_term hd hh hh' hw' hw (hg i hi))).trans_eq ?_
    exact (mul_assoc _ _ _).symm

/-- The moving-window transfer from upper and lower tests, simultaneously
for every box. The functions D and F measure the conditioning event and
its intersections with the boxes, respectively. The limits supplied on
the right of the inputs are solely statements about the reference law. -/
theorem samples [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    {J Q : Type*} {l : Filter J} {P H t : J → ℝ} {c : ℝ}
    {D : J → X → ℝ} {F : J → Q → X → ℝ} {N : J → Measure X}
    {target : Q → ℝ}
    (hd : 1 ≤ d) (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : ∀ᶠ i in l, 0 < P i) (hh : ∀ᶠ i in l, 0 < H i)
    (hh' : Tendsto H l (𝓝 0))
    (hr : Tendsto (fun i => ratio d κ (P i) (H i)) l (𝓝 0))
    (hm : Tendsto (fun i => (∫ x, D i x ∂μ) / mass (H i)) l (𝓝 c))
    (ht : Tendsto t l (𝓝 0))
    (hhaar : ∀ᶠ i in l, ∀ q,
      0 ≤ (∫ x, F i q x ∂μ) ∧ (∫ x, F i q x ∂μ) ≤ (∫ x, D i x ∂μ) ∧
      |(∫ x, F i q x ∂μ) / (∫ x, D i x ∂μ) - target q| ≤ t i)
    (hs : ∀ᶠ i in l, let w := width d κ (P i) (H i)
      brackets μ (N i) τ I d κ (P i) (H i) w K C (D i) ∧
      ∀ q, brackets μ (N i) τ I d κ (P i) (H i) w K C (F i q)) :
    Tendsto (fun i => (∫ x, D i x ∂N i) / mass (H i)) l (𝓝 c) ∧
    (∀ᶠ i in l, 0 < (∫ x, D i x ∂N i) ∧ ∀ q,
      |(∫ x, F i q x ∂N i) / (∫ x, D i x ∂N i) - target q| ≤
      8 * coefficient I K C / c * width d κ (P i) (H i) + t i) ∧
    ∀ q : J → Q, Tendsto (fun i =>
      (∫ x, F i (q i) x ∂N i) / (∫ x, D i x ∂N i) - target (q i)) l (𝓝 0) := by
  have hdz : 0 ≤ d := zero_le_one.trans hd
  have hw := (width_zero hdz hr).eventually_le_const zero_lt_one
  have hcoef : 0 ≤ coefficient I K C := by unfold coefficient; positivity
  refine moving_boxes (R := fun i q => ∫ x, F i q x ∂μ)
    (A := fun i q => ∫ x, F i q x ∂N i) (N := fun i => ∫ x, D i x ∂N i)
    (M := fun i => ∫ x, D i x ∂μ) hc hdz hcoef hp hh hr hm ht ?_ ?_
  · filter_upwards [hp, hh, hh'.eventually_le_const zero_lt_one, hw, hs]
      with i pi hi hi' wi si
    exact compare_tests hd pi hi hi' wi hK hC si.1
  · filter_upwards [hp, hh, hh'.eventually_le_const zero_lt_one, hw, hs, hhaar]
      with i pi hi hi' wi si mi
    intro q
    exact ⟨(mi q).1, (mi q).2.1, (mi q).2.2,
      compare_tests hd pi hi hi' wi hK hC (si.2 q)⟩

end GrossCrossings.Directional.WindowTransfer
