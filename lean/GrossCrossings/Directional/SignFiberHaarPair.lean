import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Set.Card

/-!
# Simultaneous horizontal tests under Haar measure

The map (u,v) ↦ (u+v,u-v) preserves product Haar measure. Only surjectivity
of doubling is used, so uniqueness of halves is unnecessary. In particular
two independent uniform points of the unit circle give joint probability
ℓ² for any two closed arcs of length ℓ, including the endpoints 0 and 1.
-/

namespace GrossCrossings.Directional.SignFiberHaarPair

open MeasureTheory MeasureTheory.Measure Set

variable {G : Type*} [AddCommGroup G]

/-- Add and subtract the two independent block sums. -/
def pair : (G × G) →+ (G × G) where
  toFun z := (z.1 + z.2, z.1 - z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- Choose a half of the difference of the two targets. -/
theorem pair_surjective (h₂ : Function.Surjective (fun x : G => x + x)) :
    Function.Surjective (pair (G := G)) := by
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := h₂ (a-b)
  refine ⟨(b + v, v), ?_⟩
  change (b + v + v, b + v - v) = (a, b)
  change v + v = a - b at hv
  rw [add_assoc, hv]
  congr 1 <;> abel

theorem double_surjective [DivisibleBy G ℤ] : Function.Surjective (fun x : G => x + x) := by
  simpa only [show (2 : ℤ) = 1 + 1 by rfl, add_smul, one_smul] using
    DivisibleBy.surjective_smul G ℤ (n := 2) (by decide)

section Haar

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G × G)]

/-- An onto homomorphism of the compact product group preserves Haar measure. -/
theorem preserving (μ : Measure G) [IsAddHaarMeasure μ]
    (h₂ : Function.Surjective (fun x : G => x + x)) :
    MeasurePreserving (pair (G := G)) (μ.prod μ) (μ.prod μ) := by
  have hcont : Continuous (pair (G := G)) :=
    (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  exact AddMonoidHom.measurePreserving hcont (pair_surjective h₂) rfl

/-- Product law for arbitrary measurable tests on the two outputs. -/
theorem rectangle (μ : Measure G) [IsAddHaarMeasure μ]
    (h₂ : Function.Surjective (fun x : G => x + x))
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod μ) {z | z.1 + z.2 ∈ A ∧ z.1 - z.2 ∈ B} = μ A * μ B := by
  change (μ.prod μ) (pair ⁻¹' (A ×ˢ B)) = _
  rw [(preserving μ h₂).measure_preimage (hA.prod hB).nullMeasurableSet, prod_prod]

theorem rectangle_real (μ : Measure G) [IsAddHaarMeasure μ] [DivisibleBy G ℤ]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod μ).real {z | z.1 + z.2 ∈ A ∧ z.1 - z.2 ∈ B} = μ.real A * μ.real B := by
  rw [Measure.real_def, rectangle μ double_surjective hA hB, ENNReal.toReal_mul]
  rfl

end Haar

abbrev Circle := AddCircle (1 : ℝ)

/-- Every ordered target has exactly two preimages on the unit circle. -/
theorem circle_two_preimages (y : Circle × Circle) : (pair ⁻¹' {y}).ncard = 2 := by
  let t : Circle := ((1 / 2 : ℝ) : Circle)
  have ht : 0 ≠ t := by
    intro he
    have hnorm : ‖t‖ = |(1 : ℝ)| / 2 := AddCircle.norm_half_period_eq 1
    rw [← he, norm_zero] at hnorm
    norm_num at hnorm
  have h₂ : t + t = 0 := by
    unfold t
    rw [← AddCircle.coe_add, show (1:ℝ) / 2 + 1 / 2 = 1 by norm_num, AddCircle.coe_period]
  have hker : (↑(pair (G := Circle)).ker : Set (Circle × Circle)) =
      {(0, 0), (t, t)} := by
    ext ⟨u, v⟩
    change (u + v, u - v) = ((0, 0) : Circle × Circle) ↔ _
    constructor
    · intro h
      have huv : u = v := sub_eq_zero.mp (congrArg Prod.snd h)
      subst u
      have hd : (2 : ℕ) • v = 0 := by rw [two_nsmul]; exact congrArg Prod.fst h
      obtain ⟨k, hk, hv⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < (2 : ℕ))).mp hd
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · have hv0 : v = 0 := by simpa using hv.symm
        simp [hv0]
      · have hvt : v = t := by simpa [t] using hv.symm
        simp [hvt]
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp [h₂]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective
    (pair_surjective double_surjective) y)]
  change Nat.card ↥(↑(pair (G := Circle)).ker : Set (Circle × Circle)) = 2
  rw [Nat.card_coe_set_eq, hker]
  exact ncard_pair (fun h => ht (congrArg Prod.fst h))

theorem unit_probability : IsProbabilityMeasure (volume : Measure Circle) :=
  ⟨by simp [Circle]⟩

/-- The circle map need not be one-to-one. The two outputs are still uniform. -/
theorem circle_preserving :
    MeasurePreserving (pair (G := Circle)) (volume.prod volume) (volume.prod volume) :=
  preserving _ double_surjective

theorem circle_rectangle {A B : Set Circle} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume : Measure Circle).prod volume).real
      {z : Circle × Circle | z.1 + z.2 ∈ A ∧ z.1 - z.2 ∈ B} =
      volume.real A * volume.real B :=
  rectangle_real volume hA hB

/-- Equal-length closed arcs may have arbitrary centers. -/
theorem closed_arcs (a b : Circle) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) :
    ((volume : Measure Circle).prod volume).real
      {z : Circle × Circle | z.1 + z.2 ∈ Metric.closedBall a (ℓ / 2) ∧
        z.1 - z.2 ∈ Metric.closedBall b (ℓ / 2)} = ℓ ^ 2 := by
  have h (c : Circle) : volume.real (Metric.closedBall c (ℓ / 2)) = ℓ := by
    rw [Measure.real_def, AddCircle.volume_closedBall,
      show 2 * (ℓ / 2) = ℓ by ring, min_eq_right hℓ', ENNReal.toReal_ofReal hℓ]
  rw [circle_rectangle measurableSet_closedBall measurableSet_closedBall, h a, h b, sq]

end GrossCrossings.Directional.SignFiberHaarPair
