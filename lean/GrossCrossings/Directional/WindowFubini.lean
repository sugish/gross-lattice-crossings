import GrossCrossings.Directional.WindowConditioning
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fresh-column integration implies the sequential rectangle test

If earlier outputs are unaffected by resampling column i, and the
conditional law on the fresh column is prescribed almost everywhere,
the joint law is the product of the prescribed marginals. Input
columns may have different probability measures on the same space.
-/

namespace GrossCrossings.Directional.WindowFubini

noncomputable section

open MeasureTheory Finset WindowConditioning
open scoped ENNReal

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] {n : ℕ}
    {μ : Fin n → Measure A} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Fin n → Measure E} {X : Fin n → (Fin n → A) → E}

/-- Refreshing one coordinate from its own law preserves the product. -/
theorem refresh (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    ((Measure.pi μ).prod (μ i)).map
      (fun z : (Fin n → A) × A => Function.update z.1 i z.2) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro S hs
  let T := Function.update S i Set.univ
  have he : (fun z : (Fin n → A) × A => Function.update z.1 i z.2) ⁻¹' Set.univ.pi S =
      Set.univ.pi T ×ˢ S i := by
    ext z
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j _
        by_cases h : j = i
        · subst j
          simp [T]
        · simpa only [T, Function.update_of_ne h] using hz (i := j) (Set.mem_univ _)
      · simpa only [Function.update_self] using hz (i := i) (Set.mem_univ _)
    · intro hz j _
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hz.2
      · simpa only [T, Function.update_of_ne h] using hz.1 (i := j) (Set.mem_univ _)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he,
    Measure.prod_prod, Measure.pi_pi]
  rw [← prod_erase_mul univ (fun j => μ j (T j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => μ j (S j)) (mem_univ i)]
  rw [show T i = Set.univ from Function.update_self .., measure_univ, mul_one]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [show T j = S j from Function.update_of_ne (ne_of_mem_erase hj) _ _]

/-- Given an event unchanged by the refresh, compute its intersection
with a current-coordinate event by integrating that single column. -/
theorem fresh_event {i : Fin n} {B : Set (Fin n → A)}
    (hb : MeasurableSet B)
    (hinv : ∀ ω v, Function.update ω i v ∈ B ↔ ω ∈ B)
    {f : (Fin n → A) → E} (hf : Measurable f) {ρ : Measure E}
    (hlaw : ∀ᵐ ω ∂Measure.pi μ, (μ i).map (fun v => f (Function.update ω i v)) = ρ)
    {T : Set E} (ht : MeasurableSet T) :
    Measure.pi μ (B ∩ f ⁻¹' T) = Measure.pi μ B * ρ T := by
  let R := fun z : (Fin n → A) × A => Function.update z.1 i z.2
  have hr : Measurable R := measurable_update'
  have hbt := hb.inter (hf ht)
  calc
    _ = ((Measure.pi μ).prod (μ i)).map R (B ∩ f ⁻¹' T) := by rw [refresh μ i]
    _ = ∫⁻ ω, B.indicator (fun _ => ρ T) ω ∂Measure.pi μ := by
      rw [Measure.map_apply hr hbt, Measure.prod_apply (hr hbt)]
      apply lintegral_congr_ae
      filter_upwards [hlaw] with ω hw
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω, ← hw]
        have hm : Measurable (fun v => f (Function.update ω i v)) :=
          hf.comp (measurable_update ω)
        rw [Measure.map_apply hm ht]
        congr 1
        ext v
        change (Function.update ω i v ∈ B ∧ f (Function.update ω i v) ∈ T) ↔ _
        rw [hinv ω v, and_iff_right hω]
        rfl
      · rw [Set.indicator_of_notMem hω]
        have hempty : Prod.mk ω ⁻¹' (R ⁻¹' (B ∩ f ⁻¹' T)) = ∅ := by
          ext v
          change (Function.update ω i v ∈ B ∧ f (Function.update ω i v) ∈ T) ↔ v ∈ (∅ : Set A)
          simp [hinv, hω]
        rw [hempty, measure_empty]
    _ = _ := by rw [lintegral_indicator hb, setLIntegral_const, mul_comm]

/-- The triangular dependency is expressed pointwise so that null
exceptions are needed only in the individual column laws. -/
def Triangular (X : Fin n → (Fin n → A) → E) : Prop :=
  ∀ (i : Fin n) (ω ω' : Fin n → A), (∀ j ≤ i, ω j = ω' j) → X i ω = X i ω'

theorem step_of_refresh (hX : ∀ i, Measurable (X i))
    (htri : Triangular X)
    (hlaw : ∀ i, ∀ᵐ ω ∂Measure.pi μ,
      (μ i).map (fun v => X i (Function.update ω i v)) = ν i) :
    Step (Measure.pi μ) X ν := by
  intro i S hs T ht
  have hb : MeasurableSet (past X i S) := by
    have he : past X i S = ⋂ j : {j : Fin n // j < i}, X j.1 ⁻¹' S j.1 := by
      ext ω
      simp [past]
    rw [he]
    exact MeasurableSet.iInter fun j => hX j.1 (hs j.1 j.2)
  apply fresh_event hb _ (hX i) (hlaw i) ht
  intro ω v
  have he (j : Fin n) (hj : j < i) : X j (Function.update ω i v) = X j ω := by
    apply htri
    intro k hk
    exact Function.update_of_ne (lt_of_le_of_lt hk hj).ne _ _
  constructor
  · intro h j hj
    rw [← he j hj]
    exact h j hj
  · intro h j hj
    rw [he j hj]
    exact h j hj

theorem joint_of_refresh (hX : ∀ i, Measurable (X i))
    (htri : Triangular X)
    (hlaw : ∀ i, ∀ᵐ ω ∂Measure.pi μ,
      (μ i).map (fun v => X i (Function.update ω i v)) = ν i) :
    (Measure.pi μ).map (fun ω i => X i ω) = Measure.pi ν :=
  (step_of_refresh hX htri hlaw).map_pi hX

end

end GrossCrossings.Directional.WindowFubini
