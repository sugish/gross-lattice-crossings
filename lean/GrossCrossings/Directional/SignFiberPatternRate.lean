import GrossCrossings.Directional.SignFiberMiddleRate
import GrossCrossings.Directional.SignFiberVerticalPattern

/-!
# Integrating over all primitive tuples with a fixed free-sign pattern

The estimate is for one representative of the external signs. The
translation and arc center may depend measurably on the integration variable
and arbitrarily on the internal ordinates. At fixed ordinates, the center
can also depend on the external tuple. The row-class identity preserves the
multiplicity of each internal ordinate when the integrals are averaged.
-/

namespace GrossCrossings.Directional.SignFiberPatternRate

open MeasureTheory Real Filter Finset SignFiberMiddleIntegral SignFiberMiddleRate
  SignFiberHaarPair SignFiberGrid SignFiberClipped SignFiberIntegrate SignFiberVerticalSection
  SignFiberVerticalPattern SignFiberHorizontalExp SignFiberHorizontalLink SignFiberSignPairs
open scoped Interval Classical
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem mean_bound {X : Type*} (S : Finset X) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |(∑ x ∈ S, f x) / S.card| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
  have hs : |∑ x ∈ S, f x| ≤ S.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum (s := S) (fun x _ => hf x)
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans (div_self_le_one _)

private theorem fraction_bound_one (L : κ → ℕ) (y : ∀ i, Point (L i))
    (c : Circle) (ℓ : ℝ) (r : ℕ) :
    |fraction L y c ℓ r| ≤ 1 := by
  unfold fraction
  rw [← card_univ]
  apply mean_bound
  intro u
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  have h : (hits (abscissa L y) c ℓ u).card ≤ 2 ^ Fintype.card κ := by
    simpa only [Fintype.card_fun, Fintype.card_bool] using
      card_le_univ (hits (abscissa L y) c ℓ u)
  exact_mod_cast ((hits (abscissa L y) c ℓ u).card.descFactorial_le_pow r).trans
    (Nat.pow_le_pow_left h r)

private theorem average_bound_one (N : ι → ℕ) (σ : ι → Bool) (t : Circle) (L : κ → ℕ)
    (y : ∀ i, Point (L i)) (c : (∀ i, Point (N i)) → Circle) (h z : ℝ) (r : ℕ) :
    |fractionAverage N σ t L y c h z r| ≤ 1 := by
  unfold fractionAverage SignFiberVerticalSection.average
  apply mean_bound
  intro x
  split
  · exact fraction_bound_one _ _ _ _ _
  · norm_num

private theorem integrable_weighted {F : ℝ → ℝ} (hm : Measurable F)
    (hb : ∀ s, |F s| ≤ 1) (B a : ℝ) : IntervalIntegrable (weighted B F) volume 0 a := by
  rw [intervalIntegrable_iff]
  have hw : Continuous (fun s : ℝ => 6*s/π*B) := by fun_prop
  have hi := hw.intervalIntegrable 0 a (μ := volume)
  rw [intervalIntegrable_iff] at hi
  unfold IntegrableOn at hi ⊢
  have h : Measurable (weighted B F) := by unfold weighted; fun_prop
  refine hi.norm.mono' h.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  dsimp only [weighted]
  rw [norm_mul, Real.norm_eq_abs (F s)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb s)

section FixedPattern

variable (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
  {t : ℝ → (↥J → ℕ) → Circle}
  {c : ℝ → (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle}
  (ht : ∀ k, Measurable (fun s => t s k))
  (hc : ∀ k x, Measurable (fun s => c s k x))

include ht hc in
/-- No positivity or large-block assumptions are needed for integrability. -/
theorem eventMean_integrable (u B a : ℝ) (r : ℕ) :
    IntervalIntegrable (weighted B (fun s => eventMean N J σ (t s) (c s) (u*s) (s/u) r))
      volume 0 (u*a) := by
  simp_rw [eventMean_eq, conditional_eq]
  refine integrable_weighted ?_ ?_ _ _
  · apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro y _
    exact average_measurable _ _ _ _ (ht _) (hc _) _ _
  · intro s
    rw [← card_univ]
    exact mean_bound _ _ (fun y => average_bound_one _ _ _ _ _ _ _ _ _)

include ht hc in
/-- Integrating after conditioning only on J is exactly the average of the
integrals with prescribed internal rows, weighted by their primitive multiplicities. -/
theorem eventMean_integral (u B a : ℝ) (r : ℕ) :
    (∫ s in (0 : ℝ)..u*a, 6*s/π * B * eventMean N J σ (t s) (c s) (u*s) (s/u) r) =
      (∑ y : Inside (orders N J), ∫ s in (0 : ℝ)..u*a, 6*s/π * B *
        fractionAverage (orders N Jᶜ) σ (t s (key (orders N J) y)) (orders N J)
          (points (orders N J) y) (c s (key (orders N J) y)) (u*s) (s/u) r) /
            Fintype.card (Inside (orders N J)) := by
  let f (y : Inside (orders N J)) (s : ℝ) :=
    fractionAverage (orders N Jᶜ) σ (t s (key (orders N J) y)) (orders N J)
      (points (orders N J) y) (c s (key (orders N J) y)) (u*s) (s/u) r
  have hi (y : Inside (orders N J)) (_hy : y ∈ univ) :
      IntervalIntegrable (weighted B (f y)) volume 0 (u*a) :=
    integrable_weighted (average_measurable _ _ _ _ (ht _) (hc _) _ _)
      (fun s => average_bound_one _ _ _ _ _ _ _ _ _) _ _
  simp_rw [eventMean_eq, conditional_eq, ← mul_div_assoc, mul_sum]
  rw [intervalIntegral.integral_div]
  exact congrArg (fun z : ℝ => z / Fintype.card (Inside (orders N J)))
    (intervalIntegral.integral_finsetSum hi)

end FixedPattern

private theorem mean_error {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {main ε : ℝ} (hf : ∀ x, |f x - main| ≤ ε) :
    |(∑ x, f x) / Fintype.card X - main| ≤ ε := by
  have hpos : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun x _ => hf x)

universe v

/-- The normalized integrated middle estimate conditional only on J and
one external sign representative. The same threshold works for all allowed
translations, centers, orders, and choices of J. -/
theorem eventMean_rate {δ b e : ℝ} (hb : 0 < b) (hb' : 2 * b < δ) (he : 0 ≤ e) :
    ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      (∀ i, 3 ≤ N i) → Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ J : Finset I, δ * m ≤ (J.card : ℝ) → δ * m ≤ (Jᶜ.card : ℝ) →
        ∀ (σ : ↥Jᶜ → Bool) (t : ℝ → (↥J → ℕ) → Circle)
          (c : ℝ → (↥J → ℕ) → (∀ i : ↥Jᶜ, Point (N i.val)) → Circle),
          (∀ k, Measurable (fun s => t s k)) → (∀ k x, Measurable (fun s => c s k x)) →
          ∀ (M W x u a : ℝ) (r : ℕ), 0 < M → M ≤ 2^m → 0 ≤ W → x ≤ 2 →
          0 < u → u^2 = x / (π*M) → 0 ≤ a → a ≤ exp (e*m) → u^2*a ≤ 1/2 → 0 < r → r ≤ m →
          |(∫ s in (0 : ℝ)..u*a, 6*s/π * (M*W^J.card) *
            eventMean N J σ (t s) (c s) (u*s) (s/u) r) -
            (6/π^2 * x^2 * K r a) / M * W^J.card| ≤
            10 * exp ((3*e-δ/128)*m) / M * W^J.card := by
  filter_upwards [middle_rate.{v,v} hb hb' he] with m hm
  intro I _ _ N hN hcop J hj hk σ t c ht hc M W x u a r hM hM' hW hx hu hu2 ha ha' hh hr hrm
  have hf := SignFiberVerticalPartial.free_nonempty (orders N J)
    (fun i => lt_of_lt_of_le (by decide) (hN i.val))
  have hn : Nonempty (Inside (orders N J)) :=
    ⟨fun i => ⟨(hf i).choose, (hf i).choose_spec⟩⟩
  rw [eventMean_integral N J σ ht hc]
  apply mean_error
  intro y
  have h₁ : δ * m ≤ (Fintype.card ↥Jᶜ : ℝ) := by rwa [Fintype.card_coe]
  have h₂ : δ * m ≤ (Fintype.card ↥J : ℝ) := by rwa [Fintype.card_coe]
  have h := hm ↥Jᶜ (orders N Jᶜ) h₁ (fun i => hN i.val)
    (hcop.comp_of_injective Subtype.val_injective) σ ↥J (orders N J) h₂
    (fun i => le_trans (by decide : 2 ≤ 3) (hN i.val))
    (hcop.comp_of_injective Subtype.val_injective) (points (orders N J) y)
    (fun s => t s (key (orders N J) y)) (fun s => c s (key (orders N J) y))
    (ht _) (hc _) M W x u a r hM hM' hW hx hu hu2 ha ha' hh hr hrm
  simpa only [Fintype.card_coe] using h

end
end GrossCrossings.Directional.SignFiberPatternRate
