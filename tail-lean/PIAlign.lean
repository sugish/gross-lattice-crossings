import PITerms

/-!
# Primitive-character zero sums at the strict height

The finite Euler factors are units in the open critical strip.  Thus
changing level preserves the entire zero set there, with multiplicity.
The strict inequality on the ordinate is retained, even at a zero height.
-/

noncomputable section
namespace FromPI
open GrossTail24 DirichletCharacter ExplicitInput
open scoped Classical

theorem primitive_zero_iff (χ : Char24) {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter z = 0 ↔
      LFunction χ z = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := PrimitiveOrder.order_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h₀ h₁
  rw [changeLevel_primitiveCharacter] at h
  apply not_iff_not.mp
  rw [← ne_eq, ← ne_eq, ← (analyticInStrip χ.conductor χ.primitiveCharacter h₁).analyticOrderAt_eq_zero,
    ← (analyticInStrip 24 χ h₁).analyticOrderAt_eq_zero, h]

theorem mem_strict (χ : Char24) (T : ℝ) (z : ℂ) :
    z ∈ @PI.ZerosBelow χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter T ↔
      z ∈ (zeros χ T).filter (fun z => |z.im| < T) := by
  rw [Finset.mem_filter, ExplicitInput.mem_zeros]
  constructor
  · rintro ⟨h₀, h₁, ht, hz⟩
    exact ⟨⟨h₀, h₁, ht.le, (primitive_zero_iff χ h₀ h₁).mp hz⟩, ht⟩
  · rintro ⟨⟨h₀, h₁, _, hz⟩, ht⟩
    exact ⟨h₀, h₁, ht, (primitive_zero_iff χ h₀ h₁).mpr hz⟩

theorem align (χ : Char24) (x T : ℝ) (hx : 0 < x) : psum χ x T = strict χ x T := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let F (z : ℂ) := (analyticOrderNatAt (LFunction χ.primitiveCharacter) z : ℂ) *
    ((x : ℂ) ^ z / z)
  have hs : psum χ x T = ∑ z ∈ (zeros χ T).filter (fun z => |z.im| < T), F z := by
    change (∑ᶠ z ∈ PI.ZerosBelow χ.primitiveCharacter T, F z) = _
    apply finsum_cond_eq_sum_of_cond_iff F
    intro z _
    exact mem_strict χ T z
  rw [hs, strict]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨h₀,h₁,_,_⟩ := ExplicitInput.mem_zeros.mp (Finset.mem_filter.mp hz).1
  unfold F
  rw [term, PrimitiveOrder.primitiveOrder χ h₀ h₁,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm (Real.log x : ℂ) z, mul_div_assoc]

end FromPI
end

#print axioms FromPI.primitive_zero_iff
#print axioms FromPI.mem_strict
#print axioms FromPI.align
