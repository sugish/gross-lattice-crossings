import GrossCrossings.Directional.SignFiberDyadicOverlapIntegral
import GrossCrossings.Directional.SignFiberDyadicThreshold
import GrossCrossings.Directional.SignFiberAllHits

/-!
# From the actual conditional disk count to a sum of external-row tails

Fixing the internal input preserves the two-torsion condition on the vertical
shift. The external CRT bound controls every such slice, so averaging again
costs no factor. Internal signs are all retained, while the external signs
are pinned once. Only vertical necessity is used, so separation is unnecessary.
-/

namespace GrossCrossings.Directional.SignFiberGateOverlap

open Finset MeasureTheory Real SignFiberGrid SignFiberDiskEvent SignFiberIndependence
  SignFiberVerticalSection SignFiberVerticalPattern SignFiberHaarPair SignFiberPins
  SignFiberDyadicOverlap SignFiberDyadicOverlapIntegral
open scoped Classical
noncomputable section

section Finite

private theorem average_bound {Y X A : Type*} [Fintype Y] (S : Finset X) (T : Finset A)
    (e : Y × ↥S ≃ ↥T) (f : ↥T → ℝ) (g : Y → X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ y x, |f (e (y,x))| ≤ g y x.val)
    (hg : ∀ y, (∑ x ∈ S, g y x) / S.card ≤ B) :
    |(∑ q, f q) / T.card| ≤ B := by
  rw [← e.sum_comp, ← Fintype.card_coe T, ← Fintype.card_congr e, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_comm, ← div_div, sum_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ Fintype.card Y)]
  have hy (y : Y) : |(∑ x : ↥S, f (e (y,x))) / S.card| ≤ B := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
    refine le_trans ?_ (hg y)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sum_coe_sort S (g y)]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hf y x)
  by_cases h : Fintype.card Y = 0
  · simp [h, hB]
  have hp : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, mul_comm B] using
    sum_le_card_nsmul univ (fun y => |(∑ x : ↥S, f (e (y,x))) / S.card|) B (fun y _ => hy y)

private theorem combine_means {A Γ : Type*} [Fintype A] (R : Finset Γ)
    (C : A → Γ → ℕ) (n d : ℕ) :
    ((∑ q, if n ≤ ∑ σ ∈ R, C q σ then (1:ℝ) else 0) / d -
      ∑ σ ∈ R, (∑ q, if n ≤ C q σ then (1:ℝ) else 0) / d) =
      (∑ q, ((if n ≤ ∑ σ ∈ R, C q σ then (1:ℝ) else 0) -
        ((R.filter fun σ => n ≤ C q σ).card : ℝ))) / d := by
  rw [sum_sub_distrib, sub_div]
  simp_rw [← sum_boole]
  rw [← sum_div, sum_comm (s := R)]

end Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)

omit [DecidableEq ι] in
theorem shift_two (y : Inside N) {t₂ : ℝ} (ht : (2 : ℕ) • (t₂ : Circle) = 0) :
    (2 : ℕ) • shift N t₂ (key N y) = 0 := by
  rw [shift, AddCircle.coe_add, smul_add, ht, zero_add,
    ← free_signed N y (fun _ => true), coe_signed, smul_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi := (y i).property
  simp only [freeSigns, mem_filter, mem_univ, true_and] at hi
  rw [show SignQuadruples.sign true = (1:ℤ) by rfl, one_smul]
  exact hi

variable (J : Finset ι) (o : ↥Jᶜ)

private theorem passes_of_hit (σ : ↥Jᶜ → Bool) (y : Inside (orders N J))
    (x : ↥(outside (orders N Jᶜ))) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (β t₁ t₂ : ℝ)
    (hh : (diskHits N J σ ((eventEquiv N J) (y,x)).val s β u t₁ t₂).card ≠ 0) :
    passes (orders N Jᶜ) (shift (orders N J) t₂ (key (orders N J) y)) (u*s) x.val σ := by
  let L := orders N J
  let M := orders N Jᶜ
  by_cases hsep : u*s < 1/2
  · change SignFiberDyadicThreshold.height N J σ y x t₂ ≤ u*s
    by_contra h
    have hc := SignFiberDyadicThreshold.count_fraction N J σ y x hs hu hsep β t₁ t₂
      (original L y)
    rw [if_neg h, div_eq_zero_iff] at hc
    have hz := Nat.cast_eq_zero.mp (hc.resolve_right (by positivity))
    exact hh hz
  · change ‖SignFiberVerticalPartial.total M σ (shift L t₂ (key L y)) x.val‖ ≤ u*s
    rw [← coe_lift]
    simp only [AddCircle.norm_eq, inv_one, mul_one, one_mul]
    exact (abs_sub_round _).trans (le_of_not_gt hsep)

variable (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (ho : ∀ i, (N i).Coprime 2) (hp : ∀ i, (N i).Prime)
  {s u Z : ℝ} {n : ℕ}

include hc ho hp in
/-- Averaging the two-row bound over all internal points. The horizontal
shift and shear can be arbitrary at this stage. -/
theorem finite_bound (hs : 0 < s) (hu : 0 < u) (β t₁ t₂ : ℝ)
    (ht : (2 : ℕ) • (t₂ : Circle) = 0) (hn : 0 < n) :
    |(∑ q : ↥(event N J), if n ≤ ∑ σ ∈ pins o, (diskHits N J σ q.val s β u t₁ t₂).card
      then (1:ℝ) else 0) / (event N J).card -
      ∑ σ ∈ pins o, (∑ q : ↥(event N J),
        if n ≤ (diskHits N J σ q.val s β u t₁ t₂).card then (1:ℝ) else 0) /
          (event N J).card| ≤
      ((pins o).card.choose 2 : ℝ) * (16 * (u*s)^2 * (Fintype.card ↥Jᶜ + (1:ℝ))) := by
  let M := orders N Jᶜ
  let L := orders N J
  let T (y : Inside L) := shift L t₂ (key L y)
  let C (q : ↥(event N J)) (σ : ↥Jᶜ → Bool) := (diskHits N J σ q.val s β u t₁ t₂).card
  let f (q : ↥(event N J)) := (if n ≤ ∑ σ ∈ pins o, C q σ then (1:ℝ) else 0) -
    (((pins o).filter fun σ => n ≤ C q σ).card : ℝ)
  let g (y : Inside L) (x : ∀ i, Point (M i)) :=
    (((pins o).filter (passes M (T y) (u*s) x)).card.choose 2 : ℝ)
  rw [combine_means (pins o) C n (event N J).card]
  refine average_bound _ _ (eventEquiv N J) f g (by positivity) ?_ ?_
  · intro y x
    refine pointwise (pins o) (passes M (T y) (u*s) x.val) (C ((eventEquiv N J) (y,x))) ?_ hn
    exact fun σ _ => passes_of_hit N J σ y x hs hu β t₁ t₂
  · intro y
    exact overlap_bound M (hc.comp_of_injective Subtype.val_injective)
      (fun i => ho i.val) (fun i => hp i.val) o (T y) (shift_two L y ht) (mul_pos hu hs).le

private theorem card_measurable (q : ↥(event N J)) (σ : ↥Jᶜ → Bool)
    {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => (diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card) := by
  simp only [diskHits, card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  apply Measurable.ite _ measurable_const measurable_const
  exact SignFiberAllHits.hit_measurable N q.val u hβ h₁ h₂
    (SignFiberRepresentatives.combine J σ τ)

/-- Measurability of the actual threshold event averaged on the primitive grid. -/
theorem rowsMean_measurable {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β)
    (h₁ : Measurable t₁) (h₂ : Measurable t₂) (u : ℝ) (n : ℕ) :
    Measurable (fun s => (∑ q : ↥(event N J),
      if n ≤ ∑ σ ∈ pins o, (diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card
      then (1:ℝ) else 0) / (event N J).card) := by
  apply Measurable.div _ measurable_const
  apply Finset.measurable_fun_sum
  intro q _
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun σ _ => card_measurable N J q σ hβ h₁ h₂)

include hc ho hp in
/-- Integrate the discrepancy against the shortest-length density. The
actual row probabilities on the right of the difference can subsequently
be computed by resampling each internal row at its given vertical key. -/
theorem integral_bound {β t₁ t₂ : ℝ → ℝ} (hβ : Measurable β)
    (h₁ : Measurable t₁) (h₂ : Measurable t₂) (hu : 0 < u) (hZ : 0 ≤ Z)
    (ht : ∀ s ∈ Set.Ioc 0 (u*Z), (2 : ℕ) • (t₂ s : Circle) = 0) (hn : 0 < n) :
    (∫ s in (0:ℝ)..u*Z, 6*s/π *
      |(∑ q : ↥(event N J),
        if n ≤ ∑ σ ∈ pins o, (diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card
        then (1:ℝ) else 0) / (event N J).card -
        ∑ σ ∈ pins o, (∑ q : ↥(event N J),
          if n ≤ (diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card
          then (1:ℝ) else 0) / (event N J).card|) ≤
      cap u Z (pins o).card (Fintype.card ↥Jᶜ) := by
  apply SignFiberDyadicOverlapIntegral.integrate hu.le hZ
  · simp only [← Real.norm_eq_abs]
    apply Measurable.norm
    apply Measurable.sub (rowsMean_measurable N J o hβ h₁ h₂ u n)
    apply Finset.measurable_fun_sum
    intro σ _
    apply Measurable.div _ measurable_const
    apply Finset.measurable_fun_sum
    intro q _
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_le measurable_const (card_measurable N J q σ hβ h₁ h₂)
  · intro s hs
    exact ⟨abs_nonneg _, finite_bound N J o hc ho hp hs.1 hu (β s) (t₁ s) (t₂ s) (ht s hs) hn⟩

end

end GrossCrossings.Directional.SignFiberGateOverlap
