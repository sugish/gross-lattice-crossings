import GrossCrossings.Directional.SourceMassFibres
import GrossCrossings.Directional.PartnerSieveBounds

/-!
# The exceptional fibres occupy a negligible proportion

The ambient rectangle, rather than the inner source patch, determines
which fibres are exceptional. With side lengths O(R^(1/7)) the number
of ordered pairs of diagonal products costs at most O(R^(4/7)).
-/

open Finset Filter
namespace GrossCrossings.Directional.SourceMass
open PartnerSieve CriticalDensity PartnerMultiplicity BlockUnit
open PartnerScale (T Subpower)
noncomputable section

def spread (Ω : Rect) := radius Ω.a₀ Ω.a₁ + radius Ω.b₀ Ω.b₁

theorem spread_nonneg (Ω : Rect) : 0 ≤ spread Ω :=
  add_nonneg (radius_nonneg ..) (radius_nonneg ..)

theorem diag_spread {R : ℝ} (hr : 0 < R) {Ω : Rect} {x : Block} (hx : x ∈ Ω.blocks R) :
    |(x.1.1:ℝ)-R| ≤ spread Ω * side R ∧ |(x.1.2:ℝ)-R| ≤ spread Ω * side R := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1
  have hs : 0 ≤ side R := by unfold side; positivity
  exact ⟨(diag_dist hr ha).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (radius_nonneg ..)) hs),
    (diag_dist hr hb).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (radius_nonneg ..)) hs)⟩

theorem narrow (Ω : Rect) : ∀ᶠ R in atTop, Narrow (Ω.blocks R) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Ω.signed_bounds,
    small_mul (c := 2 * (spread Ω)^2) (by norm_num : (2/7:ℝ) < 1)] with R hr hb hsmall
  have h : 2 * (spread Ω * side R)^2 < R := by
    rw [mul_pow,side,← Real.rpow_mul_natCast hr.le,
      show (1/7:ℝ) * ((2:ℕ):ℝ) = 2/7 by norm_num]
    linarith only [hr,hsmall]
  refine ⟨fun x hx => (hb x hx).2.2.2.1,?_⟩
  intro x hx y hy hp
  obtain ⟨ha,hb⟩ := diag_spread hr hx
  obtain ⟨hc,hd⟩ := diag_spread hr hy
  exact DiagonalTrace.same_trace h ha hb hc hd hp

private theorem upper {x y R : ℝ} (hr : 1 ≤ R) (h : x < y) :
    ((diag x y R).card:ℝ) ≤ (y-x+1)*side R := by
  have hs : 1 ≤ side R := Real.one_le_rpow hr (by norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr h.le) (zero_le_one.trans hs)
  have he := (abs_le.mp (progression_error
    (show R+x*side R ≤ R+y*side R by linarith only [hp]) (by decide : (0:ℤ)<2) 0)).2
  norm_num at he
  unfold PartnerSieve.diag
  linarith only [he,hs,hp]

theorem pairs_scale (Ω : Rect) {R : ℝ} (hr : 1 ≤ R) :
    ((Ω.pairs R).card:ℝ)^2 ≤
      ((Ω.a₁-Ω.a₀+1)*(Ω.b₁-Ω.b₀+1))^2 * R^(4/7:ℝ) := by
  rw [Rect.pairs,card_product,Nat.cast_mul]
  have h := upper hr Ω.ha
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h (upper hr Ω.hb) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h)) 2).trans_eq ?_
  have hs : side R^4 = R^(4/7:ℝ) := by
    rw [side,← Real.rpow_mul_natCast (zero_le_one.trans hr)]
    norm_num
  rw [← hs]
  ring

theorem pair_bound (Ω : Rect) : ∀ᶠ R : ℝ in atTop, ∀ q ∈ Ω.pairs R,
    0 < prod q ∧ prod q ≤ (⌊R^4⌋₊:ℤ) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),diag_range Ω.a₀ Ω.a₁,
    diag_range Ω.b₀ Ω.b₁] with R hr ha hb
  intro q hq
  obtain ⟨hm,hn⟩ := mem_product.mp hq
  have hx := ha _ hm
  have hy := hb _ hn
  have h₀ : 0 < (q.1:ℝ) := by linarith
  have h₁ : 0 < (q.2:ℝ) := by linarith
  have hp : 0 < prod q := by unfold prod; exact_mod_cast mul_pos h₀ h₁
  have ht : (prod q:ℝ) ≤ R^4 := by
    unfold prod
    rw [Int.cast_mul]
    refine (mul_le_mul hx.2 hy.2 h₁.le (h₀.le.trans hx.2)).trans ?_
    have : 4 ≤ R^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg R)]
  have hs : (prod q).toNat ≤ ⌊R^4⌋₊ := Nat.le_floor (by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
    exact ht)
  exact ⟨hp,by omega⟩

theorem excluded_small (Ω : Rect) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R in atTop, Real.log R * ((excluded (Ω.blocks R)).card:ℝ) ≤ c * T R := by
  obtain ⟨C,hC,ht⟩ := PartnerDivisor.tauMax_subpower (by norm_num : (0:ℝ) < 1/28)
  let K := ((Ω.a₁-Ω.a₀+1)*(Ω.b₁-Ω.b₀+1))^2 * (2*C)
  have hK : 0 < K := by
    have := sub_pos.mpr Ω.ha
    have := sub_pos.mpr Ω.hb
    unfold K
    positivity
  have hlim := (Subpower.log_pow 1) (1/7) (by norm_num)
  simp only [pow_one] at hlim
  filter_upwards [eventually_ge_atTop (1:ℝ),pair_bound Ω,
    hlim.eventually (gt_mem_nhds (show 0 < c/K by positivity))] with R hr hq hs
  have hr' := zero_lt_one.trans_le hr
  have hu := excluded_card (Ω.blocks R) (Ω.pairs R)
    (fun _ hm => (mem_product.mp (mem_filter.mp hm).1).1) hq
  have hw : ((excluded (Ω.blocks R)).card:ℝ) ≤ ((Ω.pairs R).card:ℝ)^2 *
      (2*(tauMax ⌊R^4⌋₊:ℝ)) := by exact_mod_cast hu
  have ht' : (tauMax ⌊R^4⌋₊:ℝ) ≤ C * R^(1/7:ℝ) := by
    refine (ht _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ R^4))
      (by norm_num : (0:ℝ) ≤ 1/28)
    rw [← Real.rpow_natCast_mul hr'.le,
      show ((4:ℕ):ℝ) * (1/28) = 1/7 by norm_num] at h
    exact h
  have hscale : Real.log R * K ≤ c * R^(1/7:ℝ) :=
    ((div_lt_div_iff₀ (by positivity) hK).mp hs).le
  have hl := Real.log_nonneg hr
  calc
    _ ≤ Real.log R * (((Ω.a₁-Ω.a₀+1)*(Ω.b₁-Ω.b₀+1))^2 * R^(4/7:ℝ) *
        (2*(C*R^(1/7:ℝ)))) := mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul (pairs_scale Ω hr)
        (mul_le_mul_of_nonneg_left ht' (by norm_num)) (by positivity) (by positivity))) hl
    _ = Real.log R * K * (R^(4/7:ℝ)*R^(1/7:ℝ)) := by unfold K; ring
    _ ≤ c * R^(1/7:ℝ) * (R^(4/7:ℝ)*R^(1/7:ℝ)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = c * T R := by
      rw [mul_assoc,← Real.rpow_add hr',← Real.rpow_add hr',
        show (1/7:ℝ)+(4/7+1/7) = 6/7 by norm_num,PartnerScale.T_eq hr']

end
end GrossCrossings.Directional.SourceMass
