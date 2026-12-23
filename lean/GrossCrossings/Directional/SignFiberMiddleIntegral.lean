import GrossCrossings.Directional.SignFiberVerticalSection
import GrossCrossings.Directional.SignFiberIntegrate

/-!
# The integrated middle-fiber contribution

The local point and sign averages are finite. The translated centers may
vary measurably with the shortest length and the external tuple. The
vertical shift may also vary measurably. Integrability is proved by domination on the
cutoff interval, including the possibility of a zero cutoff. The density
6s/π and the multiplicity are the weights in this integral.
-/

namespace GrossCrossings.Directional.SignFiberMiddleIntegral

open MeasureTheory Real Filter SignFiberSignPairs SignFiberHorizontalLink
  SignFiberHorizontalExp SignFiberHaarPair SignFiberGrid SignFiberClipped SignFiberArc
  SignFiberIntegrate SignFiberVerticalSection SignFiberVerticalPartial
open scoped Interval Classical
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Signed horizontal tests are measurable in both center and length,
even when a closed arc collapses to a point. -/
theorem fraction_measurable (L : κ → ℕ) (y : ∀ i, Point (L i)) (r : ℕ)
    {c : ℝ → Circle} {ℓ : ℝ → ℝ} (hc : Measurable c) (hℓ : Measurable ℓ) :
    Measurable (fun s => fraction L y (c s) (ℓ s) r) := by
  unfold fraction
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro u _
  apply Measurable.div_const
  apply (measurable_of_countable (fun n : ℕ => (n.descFactorial r : ℝ))).comp
  unfold hits SignFiberHorizontal.passing
  simp only [Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le (measurable_const.dist hc) (hℓ.div_const 2)

/-- On the integration interval a measurable actual mean is integrable
as soon as its pointwise error satisfies the section bound. -/
theorem measurable_integral {u a B η ε : ℝ} {r : ℕ} {F : ℝ → ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (hB : 0 ≤ B) (hF : Measurable F)
    (hd : ∀ s ∈ Set.Ioc 0 (u * a),
      |F s - ideal u r s| ≤ η * (2 * (u * s) + ε) + ε) :
    |(∫ s in (0 : ℝ)..u * a, weighted B F s) - 6 * B * u ^ 4 * K r a| ≤
      cost u a B η ε := by
  refine integrated_bound hu ha hB ?_ hd
  have hG := ideal_integrable hu ha B r
  have he := (show Continuous (fun s : ℝ => 6 * s / π * B * (η * (2 * (u*s) + ε) + ε))
    by fun_prop).intervalIntegrable 0 (u*a) (μ := volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hu.le ha)] at hG he ⊢
  unfold IntegrableOn at hG he ⊢
  have hm : Measurable (weighted B F) := by unfold weighted; fun_prop
  refine (hG.norm.add he).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hp := hs.1
  have hw : 0 ≤ 6 * s / π * B := by positivity
  change ‖weighted B F s‖ ≤ ‖weighted B (ideal u r) s‖ +
    6 * s / π * B * (η * (2 * (u*s) + ε) + ε)
  have ht := norm_sub_norm_le (weighted B F s) (weighted B (ideal u r) s)
  apply sub_le_iff_le_add'.mp
  refine ht.trans ?_
  unfold weighted
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hd s hs) hw

/-- Restore the external average, allowing s-dependent translations
and s-dependent horizontal centers for each of the finitely many tuples. -/
theorem average_measurable (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ)
    (y : ∀ j, Point (L j)) {t : ℝ → Circle}
    {c : ℝ → (∀ i, Point (N i)) → Circle}
    (ht : Measurable t) (hc : ∀ x, Measurable (fun s => c s x)) (u : ℝ) (r : ℕ) :
    Measurable (fun s => fractionAverage N σ (t s) L y (c s) (u*s) (s/u) r) := by
  unfold fractionAverage SignFiberVerticalSection.average
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro x _
  have hm : Measurable (fun s => ‖total N σ (t s) x‖) := by
    unfold total SignFiberCRT.vertical
    exact (ht.add_const _).norm
  have hs : Measurable (fun s : ℝ => u * s) := measurable_const.mul measurable_id
  refine Measurable.ite (measurableSet_le hm hs) ?_ measurable_const
  refine fraction_measurable L y r (hc x) ?_
  have hv := hm.div hs
  unfold width
  exact measurable_const.min ((measurable_const.mul
    (measurable_const.sub (hv.pow_const 2)).sqrt).div (measurable_id.div_const u))

private theorem height_bound {u a s : ℝ} (hu : 0 < u) (h : u^2*a ≤ 1/2)
    (hs : s ∈ Set.Ioc 0 (u*a)) : u*s ≤ 1/2 := by
  have h' := mul_le_mul_of_nonneg_left hs.2 hu.le
  rw [← mul_assoc, ← sq] at h'
  exact h'.trans h

/-- One fixed conditional row and external sign pattern, integrated
against the indicated density. The bound is valid at any finite cutoff a
satisfying the vertical half-period restriction. -/
theorem finite (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hcN : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    [Nonempty κ] (L : κ → ℕ) (hL : ∀ j, 2 ≤ L j)
    (hcL : Pairwise (fun i j => (L i).Coprime (L j)))
    (y : ∀ j, Point (L j)) {t : ℝ → Circle}
    {c : ℝ → (∀ i, Point (N i)) → Circle} (ht : Measurable t)
    (hc : ∀ x, Measurable (fun s => c s x)) {u a B : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (hhalf : u^2*a ≤ 1/2) (hB : 0 ≤ B)
    {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    |(∫ s in (0 : ℝ)..u*a, 6*s/π * B *
      fractionAverage N σ (t s) L y (c s) (u*s) (s/u) r) - 6*B*u^4*K r a| ≤
      cost u a B (envelope m (Fintype.card κ)) (discrepancy N) := by
  refine measurable_integral hu ha hB (average_measurable N σ L y ht hc u r) ?_
  intro s hs
  exact (fraction_bound N hN hcN σ (t s) L hL hcL y (c s) (mul_pos hu hs.1)
    (height_bound hu hhalf hs) (div_pos hs.1 hu) hr hrm).trans_eq (by ring)

universe v w

/-- The integrated estimate in §5 with B = M W^j and u² = x/(πM).
The threshold depends only on δ and b. There is no assumed integrability
or discrepancy estimate. The Haar density and the multiplicity B are
specified as weights, without asserting a global disintegration formula. -/
theorem middle_eventually {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      δ * m ≤ (Fintype.card I : ℝ) → (∀ i, 3 ≤ N i) →
      Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ (σ : I → Bool) (J : Type w) [Fintype J] [DecidableEq J] (L : J → ℕ),
        δ * m ≤ (Fintype.card J : ℝ) → (∀ i, 2 ≤ L i) →
        Pairwise (fun i j => (L i).Coprime (L j)) →
        ∀ (y : ∀ j, Point (L j)) (t : ℝ → Circle) (c : ℝ → (∀ i, Point (N i)) → Circle),
          Measurable t → (∀ x, Measurable (fun s => c s x)) →
          ∀ (M W x u a : ℝ) (r : ℕ), 0 < M → 0 ≤ W → 0 < u → u^2 = x / (π*M) →
          0 ≤ a → u^2*a ≤ 1/2 → 0 < r → r ≤ m →
          let j := Fintype.card J
          |(∫ s in (0 : ℝ)..u*a, 6*s/π * (M*W^j) *
            fractionAverage N σ (t s) L y (c s) (u*s) (s/u) r) -
            6/π^2 * x^2 * (W^j/M) * K r a| ≤
            cost u a (M*W^j) (exp (-δ/128*m)) (exp (-b*m*log m)) := by
  filter_upwards [fraction_eventually.{v,w} hb hb'] with m hm
  intro I _ _ N hk hN hcN σ J _ _ L hj hL hcL y t c ht hc M W x u a r hM hW hu hu2 ha hh hr hrm
  have hmain : 6/π^2 * x^2 * (W^Fintype.card J/M) =
      6 * (M*W^Fintype.card J) * u^4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]
    field_simp
  dsimp only
  rw [hmain]
  refine measurable_integral hu ha (by positivity) (average_measurable N σ L y ht hc u r) ?_
  intro s hs
  exact (hm I N hk hN hcN σ (t s) J L hj hL hcL y (c s) u s r hu hs.1
    (height_bound hu hh hs) hr hrm).trans_eq (by ring)

end
end GrossCrossings.Directional.SignFiberMiddleIntegral
