import ExplicitInput

/-!
# Align the eight exact zero sums on one finite set

The real cutoff is inclusive. No rounding survives, and the sum keeps the
multiplicity for each character, even at a height shared with others.
Every term on a height contributed only by other characters is zero.
-/

noncomputable section
namespace ExplicitInput
open GrossTail24 DirichletCharacter Multiplicity24 Finset
open scoped Classical

theorem term_order (χ : Char24) {z : ℂ} (_h₀ : 0 < z.re) (h₁ : z.re < 1) :
    analyticOrderNatAt (entireL χ) z = analyticOrderNatAt (LFunction χ) z := by
  unfold analyticOrderNatAt
  rw [GrossProjection24.preserveOrder χ h₁]

theorem term_L (χ : Char24) (x : ℝ) {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    term χ x z = (analyticOrderNatAt (LFunction χ) z : ℂ) *
      Complex.exp (z * (Real.log x : ℂ)) / z := by
  rw [term, term_order χ h₀ h₁]

theorem strip_zero_iff (χ : Char24) {z : ℂ} (h₁ : z.re < 1) :
    entireL χ z = 0 ↔ LFunction χ z = 0 := by
  apply not_iff_not.mp
  rw [← ne_eq, ← ne_eq, ← (analyticAt_entireL χ z).analyticOrderAt_eq_zero,
    ← (analyticInStrip 24 χ h₁).analyticOrderAt_eq_zero, GrossProjection24.preserveOrder χ h₁]

theorem mem_zeros {χ : Char24} {T : ℝ} {z : ℂ} :
    z ∈ zeros χ T ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ LFunction χ z = 0 := by
  rw [zeros, mem_filter, Twist17.memCuts]
  constructor
  · rintro ⟨⟨⟨h₀,h₁,_⟩,_⟩,ht,hz⟩
    exact ⟨h₀,h₁,ht,hz⟩
  · rintro ⟨h₀,h₁,ht,hz⟩
    exact ⟨⟨⟨h₀,h₁,ht.trans (Nat.le_ceil _)⟩, χ, (strip_zero_iff χ h₁).mpr hz⟩, ht, hz⟩

theorem zeros_subset (χ : Char24) (T : ℝ) :
    zeros χ T ⊆ (Spectrum.F T).image point := by
  intro z hz
  obtain ⟨h₀,h₁,hT,hz⟩ := mem_zeros.mp hz
  have hE := (strip_zero_iff χ h₁).mpr hz
  have hm : analyticOrderNatAt (entireL χ) z ≠ 0 :=
    fun he => (tendsto_sub_mul_logDeriv_entireL χ (s := z)).1.mp he hE
  have hi : z.im ≠ 0 := by
    intro he
    have h : (z.re : ℂ) = z := Complex.ext rfl (by simp [he])
    exact Central24.L_nonzero χ h₀ h₁ (h.symm ▸ hz)
  exact mem_image.mpr ⟨z.im, Spectrum.mem_iff.mpr ⟨hT, hi, z, rfl, h₀, h₁, χ, hE⟩,
    Height24.line χ h₀ h₁ hm⟩

theorem align (χ : Char24) (x T : ℝ) :
    zsum χ x T = ∑ t ∈ Spectrum.F T, term χ x (Multiplicity24.point t) := by
  rw [zsum, ← sum_image Height24.point_injective.injOn]
  apply sum_subset (zeros_subset χ T)
  intro z hmem hnot
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hmem
  have h₀ : 0 < (point t).re := by rw [re_point]; norm_num
  have h₁ : (point t).re < 1 := by rw [re_point]; norm_num
  have hT : |(point t).im| ≤ T := by rw [im_point]; exact (Spectrum.mem_iff.mp ht).1
  have hn : LFunction χ (point t) ≠ 0 :=
    fun hz => hnot (mem_zeros.mpr ⟨h₀,h₁,hT,hz⟩)
  rw [term_L χ x h₀ h₁, analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hn)]
  simp

end ExplicitInput
end

#print axioms ExplicitInput.term_order
#print axioms ExplicitInput.term_L
#print axioms ExplicitInput.mem_zeros
#print axioms ExplicitInput.align
