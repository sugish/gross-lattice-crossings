import Twist17
import Multiplicity24
import PrimitiveOrder

/-!
# Counting zeros by a common set of positive ordinates

The cutoff is open on the left and closed on the right. Every ordinate is
included just once. Individual analytic orders account for coincidences and
multiplicities, and vanish at points contributed only by another character.
This file uses no fixed-argument Landau formula.
-/
noncomputable section

namespace Height24
open GrossTail24 DirichletCharacter Multiplicity24 PrimitiveOrder
open Classical

/-- A common set of heights for the eight characters. -/
def heights (T : ℝ) : Finset ℝ :=
  ((Twist17.cuts ⌈2*T⌉₊).image Complex.im).filter (fun t => T < t ∧ t ≤ 2*T)

theorem range {T t : ℝ} (ht : t ∈ heights T) : T < t ∧ t ≤ 2*T :=
  (Finset.mem_filter.mp ht).2

def Count (χ : Char24) (T : ℝ) : ℝ :=
  ∑ t ∈ heights T, (multiplicity χ t : ℝ)

/-- In the shape of the concrete positive-ordinate counts in Zeta23. -/
def N (f : ℂ → ℂ) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | (f ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧ T < ρ.im ∧ ρ.im ≤ 2*T},
    (analyticOrderAt f ρ).toNat

theorem point_injective : Function.Injective point := by
  intro s t he
  simpa only [im_point] using congrArg Complex.im he

/-- The GRH step. A nonzero order in the open strip is supported on the
critical line. The order on the entire function includes the principal case. -/
theorem line (χ : Char24) {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (hm : analyticOrderNatAt (entireL χ) ρ ≠ 0) :
    point ρ.im = ρ := by
  have hr : ρ.re = 1 / 2 := by
    by_contra hoff
    apply hm
    rw [analyticOrderNatAt, GrossProjection24.preserveOrder χ h₁, orderZero 24 χ h₀ h₁ hoff]
    rfl
  exact Complex.ext ((re_point _).trans hr.symm) (im_point _)

/-- Every term with positive multiplicity in the strip occurs in the
image of the finite height set. This also works for an empty interval. -/
theorem inImage (χ : Char24) {T : ℝ} {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (ht : T < ρ.im) (hu : ρ.im ≤ 2*T)
    (hm : analyticOrderNatAt (entireL χ) ρ ≠ 0) :
    ρ ∈ (heights T).image point := by
  have hc : ρ ∈ Twist17.cuts ⌈2*T⌉₊ := by
    have hi : 0 < ρ.im := by linarith
    refine Twist17.memCuts.mpr ⟨⟨h₀,h₁,?_⟩,χ,apply_eq_zero_of_analyticOrderNatAt_ne_zero hm⟩
    rw [abs_of_pos hi]
    exact hu.trans (Nat.le_ceil _)
  refine Finset.mem_image.mpr ⟨ρ.im, ?_, line χ h₀ h₁ hm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ρ, hc, rfl⟩, ht, hu⟩

theorem countEq (χ : Char24) (f : ℂ → ℂ)
    (h : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt (entireL χ) ρ = analyticOrderNatAt f ρ) (T : ℝ) :
    Count χ T = (N f T : ℝ) := by
  have hsum : N f T = ∑ ρ ∈ (heights T).image point, analyticOrderNatAt f ρ := by
    unfold N
    apply finsum_cond_eq_sum_of_cond_iff (fun ρ => analyticOrderNatAt f ρ)
    intro ρ hm
    constructor
    · rintro ⟨⟨_, h₀,h₁⟩, ht,hu⟩
      exact inImage χ h₀ h₁ ht hu (by rwa [h ρ h₀ h₁])
    · intro hmem
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero hm, ?_, ?_⟩, ?_⟩
      · rw [re_point]; norm_num
      · rw [re_point]; norm_num
      · simpa only [im_point] using range ht
  rw [Count, hsum, Finset.sum_image point_injective.injOn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h₀ : 0 < (point t).re := by rw [re_point]; norm_num
  have h₁ : (point t).re < 1 := by rw [re_point]; norm_num
  unfold Multiplicity24.multiplicity
  rw [Int.cast_natCast, h _ h₀ h₁]

theorem countPrimitive (χ : Char24) (T : ℝ) :
    Count χ T =
      (N (@LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter) T : ℝ) :=
  countEq χ _ (fun _ h₀ h₁ => primitiveOrder χ h₀ h₁) T

theorem countZeta (χ : Char24) (hc : χ.conductor = 1) (T : ℝ) :
    Count χ T = (N riemannZeta T : ℝ) :=
  countEq χ _ (fun _ h₀ h₁ => conductorOne χ hc h₀ h₁) T

end Height24
end

#print axioms Height24.countPrimitive
#print axioms Height24.countZeta
