import GrossCrossings.Directional.ShortSliceTwin
import GrossCrossings.Directional.DiagonalEigen

/-!
# Off-diagonal kernel products after division of the determinant

The moduli r and t need only satisfy rt ∣ D. Each corresponding
congruence lattice has minimum λ with r/λ ≤ 2M. Moreover, if λ ≤ L,
then r is at most (U+H)·2L² unless the block lies in the diagonal
or the excluded thin strip. This bounds both small and large prime
losses by a single expression.
-/

namespace GrossCrossings.Directional.SourceMass

open TwinMinima ShortSliceTwin

variable {a b u r t D M U H L : ℤ}

/-- Pointwise box conditions. The support of a vector sum or difference
is contained in the box of radius U. The integer M bounds the row sums
by 2M, while H controls the spread of the diagonal entries. -/
structure Regular (a b u D M U H L : ℤ) : Prop where
  det : a*b-u^2 = D
  prim : Primitive a b u
  row₁ : |a| + |u| ≤ 2*M
  row₂ : |b| + |u| ≤ 2*M
  spread : |b-a| ≤ H
  off : |u| ≤ U
  distinct : a ≠ b
  strip : H * (2*L^2) < |u|

private theorem minimum_control (hg : Regular a b u D M U H L)
    (hr : 0 < r) (hrD : r ∣ D) (hD : 0 < D)
    {ell : ℤ} (h : IsMinimum a b u r ell) :
    r ≤ 2*M*ell ∧ (L ≤ ell ∨ r ≤ (U+H)*(2*L^2)) := by
  obtain ⟨v,hv,hv₀,rfl⟩ := h.1
  constructor
  · obtain ⟨q,hq⟩ := hrD
    have hq₀ : 0 < q := pos_of_mul_pos_right (hq ▸ hD : 0 < r*q) hr.le
    have ht := dual_ne_zero hr hq₀ (hq.symm.trans hg.det.symm) hv hv₀
    exact (le_mul_of_one_le_right hr.le (Int.add_one_le_of_lt (size_pos ht))).trans
      (dual_size hr hg.row₁ hg.row₂ hv)
  by_contra! hlt
  have hx : |v.1| ≤ L := (le_max_left _ _).trans hlt.1.le
  have hy : |v.2| ≤ L := (le_max_right _ _).trans hlt.1.le
  have hh : v.1^2 + v.2^2 ≤ 2*L^2 := by
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hx' hy'
    linarith only [hx',hy']
  have he := DiagonalEigen.eigen_of_large hv.1 hv.2 hg.spread hg.off hh hlt.2
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! hn
    exact hv₀ (Prod.ext hn.1 hn.2)
  have hs := (DiagonalEigen.eigen_cases he hn).resolve_left hg.distinct
  exact hg.strip.not_ge (DiagonalEigen.small_u hg.spread hh hs he)

/-- Real bound for the product of the two minimum terms. -/
private theorem product_min {r t d K x y L : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hL : 0 < L) (hd : r*t ≤ d) (hu : L ≤ x ∨ r ≤ K) (hv : L ≤ y ∨ t ≤ K) :
    r/x*(t/y) ≤ K^2 + d/L := by
  rw [div_mul_div_comm]
  have hd₀ := (mul_nonneg hr ht).trans hd
  by_cases h : L ≤ x*y
  · exact (div_le_div_of_nonneg_left (mul_nonneg hr ht) hL h).trans
      ((div_le_div_of_nonneg_right hd hL.le).trans (le_add_of_nonneg_left (sq_nonneg K)))
  have hr' := hu.resolve_left fun he => h (he.trans
    (le_mul_of_one_le_right (zero_le_one.trans hx) hy))
  have ht' := hv.resolve_left fun he => h (he.trans
    (le_mul_of_one_le_left (zero_le_one.trans hy) hx))
  refine (div_le_self (mul_nonneg hr ht) (one_le_mul_of_one_le_of_one_le hx hy)).trans ?_
  exact (mul_le_mul hr' ht' ht (hr.trans hr')).trans (by
    rw [← sq]
    exact le_add_of_nonneg_right (div_nonneg hd₀ hL.le))

/-- Common price per divisor splitting, before the final division by D. -/
noncomputable def sliceCost (D M U H L : ℝ) : ℝ :=
  144*U^4 + 144*U^3*M + 9*U^2*(((U+H)*(2*L^2))^2 + D/L)

private theorem real_product {X Y r t D M U H L x y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr : 0 < r) (ht : 0 < t)
    (hU : 0 ≤ U) (hL : 0 < L) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : r*t ≤ D)
    (hx' : r ≤ 2*M*x) (hy' : t ≤ 2*M*y)
    (hu : L ≤ x ∨ r ≤ (U+H)*(2*L^2)) (hv : L ≤ y ∨ t ≤ (U+H)*(2*L^2))
    (ha : X ≤ 12*U^2/r + 3*U/x) (hb : Y ≤ 12*U^2/t + 3*U/y) :
    (r*t)*(X*Y) ≤ sliceCost D M U H L := by
  have h₁ : r/x ≤ 2*M := (div_le_iff₀ (zero_lt_one.trans_le hx)).mpr hx'
  have h₂ : t/y ≤ 2*M := (div_le_iff₀ (zero_lt_one.trans_le hy)).mpr hy'
  have h₃ := product_min hr.le ht.le hx hy hL hd hu hv
  calc
    _ ≤ (r*t)*((12*U^2/r + 3*U/x)*(12*U^2/t + 3*U/y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb hY (hX.trans ha)) (by positivity)
    _ = 144*U^4 + 36*U^3*(r/x + t/y) + 9*U^2*(r/x*(t/y)) := by
      have hx₀ := zero_lt_one.trans_le hx
      have hy₀ := zero_lt_one.trans_le hy
      field_simp
      ring
    _ ≤ _ := by
      unfold sliceCost
      refine add_le_add (add_le_add le_rfl ?_)
        (mul_le_mul_of_nonneg_left h₃ (by positivity))
      exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (by positivity : (0 : ℝ) ≤ 36*U^3)).trans_eq (by ring)

/-- Both factors count nonzero points only. There is no assumption on
the gcd of r and t, or on how much of D was removed. -/
theorem slice_product (hg : Regular a b u D M U H L)
    (hr : 0 < r) (ht : 0 < t) (hD : 0 < D) (hL : 0 < L) (hd : r*t ∣ D) :
    ((r:ℝ)*t) * (((points a b u r U).card:ℝ) * (points a b u t U).card) ≤
      sliceCost D M U H L := by
  obtain ⟨x,hx⟩ := exists_minimum a b u hr
  obtain ⟨y,hy⟩ := exists_minimum a b u ht
  obtain ⟨hx',hu⟩ := minimum_control hg hr ((dvd_mul_right r t).trans hd) hD hx
  obtain ⟨hy',hv⟩ := minimum_control hg ht ((dvd_mul_left t r).trans hd) hD hy
  have hU := (abs_nonneg u).trans hg.off
  have h₁ := single_bound hg.prim hr hU hx
  have h₂ := single_bound hg.prim ht hU hy
  have hlx : 1 ≤ x := Int.add_one_le_of_lt (minimum_pos hx)
  have hly : 1 ≤ y := Int.add_one_le_of_lt (minimum_pos hy)
  have he := Int.le_of_dvd hD hd
  exact real_product (by positivity) (by positivity) (by exact_mod_cast hr)
    (by exact_mod_cast ht) (by exact_mod_cast hU) (by exact_mod_cast hL)
    (by exact_mod_cast hlx) (by exact_mod_cast hly) (by exact_mod_cast he)
    (by exact_mod_cast hx') (by exact_mod_cast hy') (by exact_mod_cast hu)
    (by exact_mod_cast hv) h₁ h₂

end GrossCrossings.Directional.SourceMass
