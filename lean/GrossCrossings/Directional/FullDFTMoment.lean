import GrossCrossings.Directional.FullDFTLift
import GrossCrossings.Directional.FourNormWeighted

/-!
# From the original coefficient to a short integer energy

The retained set of frequencies need not be radial. The upper bound
takes the unweighted energy of any enclosing set of lifted vectors.
The error is the fourth power of the mass of discarded linear modes.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ReturnArithmetic

variable {D : ℕ} [NeZero D] {a b u i l : ℤ}

/-- Ordered equal sums of two integer form values. -/
def energy (a b u : ℤ) (W : Finset Vec) : ℕ :=
  (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
    form a b u p.1.1.1 p.1.1.2 + form a b u p.1.2.1 p.1.2.2 =
    form a b u p.2.1.1 p.2.1.2 + form a b u p.2.2.1 p.2.2.2).card

theorem energy_mono (a b u : ℤ) {W V : Finset Vec} (h : W ⊆ V) :
    energy a b u W ≤ energy a b u V := by
  apply card_le_card
  refine filter_subset_filter _ ?_
  exact product_subset_product (product_subset_product h h) (product_subset_product h h)

def part (two A j : (ZMod D)ˣ) (F : ZMod D → ℂ) (T : Finset (ZMod D)) : ℂ :=
  gauss two A j * ∑ r ∈ T, F r * phase two A j r

/-- Use the injection of centered lifts. Only k = 1 is needed, even at
composite D. -/
theorem part_fourth (ho : Odd D) (hm : minor a b u = D)
    (he : IsCoprime (D : ℤ) (form a b u i l)) {A : (ZMod D)ˣ}
    (hA : (A : ZMod D) = (form a b u i l : ℤ))
    (F : ZMod D → ℂ) (T : Finset (ZMod D)) (W : Finset Vec)
    {B : ℝ} (hF : ∀ r ∈ T, ‖F r‖ ≤ B)
    (hW : ∀ r ∈ T, lift a b u i l r ∈ W)
    (hs : ∀ v ∈ W, 0 ≤ form a b u v.1 v.2 ∧ 2 * form a b u v.1 v.2 < (D : ℤ)) :
    (∑ j : (ZMod D)ˣ, ‖part (twoUnit ho) A j F T‖^4) ≤
      B^4 * (energy a b u W : ℝ) / D := by
  let f := lift (D := D) a b u i l
  let g := Function.invFun f
  have hinj : Function.Injective f := lift_injective ho hm he
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hinj
  let V := T.image f
  have hV : V ⊆ W := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    exact hW r hr
  let c := -(twoUnit ho)⁻¹
  let G := gauss (twoUnit ho) A
  let r' (v : Vec) : ℤ := (g v).val
  have ht (j : (ZMod D)ˣ) : part (twoUnit ho) A j F T =
      G j * ∑ v ∈ V, F (g v) * ZMod.stdAddChar
        ((↑(c * j⁻¹) : ZMod D) * (↑(form a b u i l * (r' v)^2) : ZMod D)) := by
    rw [show V = T.image f from rfl, sum_image hinj.injOn]
    unfold part
    congr 1
    refine sum_congr rfl fun r _ => ?_
    simp only [r',hg r,phase,c,hA,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hw : ∀ v ∈ V, ‖F (g v)‖ ≤ B := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    rw [hg r]
    exact hF r hr
  have hd : minor a b u = 1 * (D : ℤ) := hm.trans (one_mul _).symm
  have hu : IsCoprime (1 * (D : ℤ)) (form a b u i l) := by rwa [one_mul]
  have hp (v : Vec) (hv : v ∈ V) :
      pairing a b u i l v.1 v.2 ≡
        2 * 1 * r' v * form a b u i l [ZMOD 1 * (D : ℤ)] := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    simp only [r', hg r, one_mul, mul_one]
    exact lift_congruence hm i l r
  simp_rw [ht]
  refine (FourNormWeighted.adjugate_units V r' (fun v => F (g v)) hw hd hu
    (fun v hv => by rw [one_mul]; exact hs v (hV hv)) hp c G
    (fun j => gauss_sq _ _ j (twoUnit_val ho))).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (energy_mono a b u hV)) (by positivity)

private theorem fourth_add (x y : ℂ) :
    ‖x+y‖^4 ≤ 8 * (‖x‖^4 + ‖y‖^4) := by
  have h : (‖x‖ + ‖y‖)^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
    nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 4).trans ?_
  rw [show (‖x‖ + ‖y‖)^4 = ((‖x‖ + ‖y‖)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖^2 - ‖y‖^2)]

/-- No frequency-count loss beyond the mass of the discarded packet. -/
theorem tail_fourth (ho : Odd D) (A : (ZMod D)ˣ) (F : ZMod D → ℂ)
    (J : Finset (ZMod D)) {L : ℝ} (hL : (∑ r ∈ J, ‖F r‖) ≤ L) :
    (∑ j : (ZMod D)ˣ, ‖part (twoUnit ho) A j F J‖^4) ≤ L^4 / D := by
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  calc
    _ ≤ ∑ _j : (ZMod D)ˣ, ((D : ℝ)⁻¹)^2 * L^4 := by
      refine sum_le_sum fun j _ => ?_
      rw [part,norm_mul,mul_pow,show ‖gauss (twoUnit ho) A j‖^4 = ((D : ℝ)⁻¹)^2 by
        rw [← gauss_sq (twoUnit ho) A j (twoUnit_val ho), ← pow_mul]]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sum_le J _).trans
      simpa only [norm_mul,phase,char_norm,mul_one] using hL
    _ = (Fintype.card (ZMod D)ˣ : ℝ) * (((D : ℝ)⁻¹)^2 * L^4) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (D : ℝ) * (((D : ℝ)⁻¹)^2 * L^4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr ((Fintype.card_le_of_injective
        (fun j : (ZMod D)ˣ => (j : ZMod D)) Units.val_injective).trans_eq (ZMod.card D))
    _ = _ := by field_simp

/-- Fourth moment of the original coefficient at every unit numerator.
The packet error can be estimated before any unit-frequency summation. -/
theorem coefficient_fourth (S : Finset Vec) (w : Vec → ℂ)
    (ho : Odd D) (hm : minor a b u = D) (he : IsCoprime (D : ℤ) (form a b u i l))
    (T : Finset (ZMod D)) (W : Finset Vec) {B L : ℝ}
    (hF : ∀ r ∈ T, ‖packet S (linear D a b u i l) w r‖ ≤ B)
    (hL : (∑ r ∈ univ \ T, ‖packet S (linear D a b u i l) w r‖) ≤ L)
    (hW : ∀ r ∈ T, lift a b u i l r ∈ W)
    (hs : ∀ v ∈ W, 0 ≤ form a b u v.1 v.2 ∧ 2 * form a b u v.1 v.2 < (D : ℤ)) :
    (∑ j : (ZMod D)ˣ, ‖coefficient S (quadratic D a b u) w (twoUnit ho) j‖^4) ≤
      8 * (B^4 * (energy a b u W : ℝ) + L^4) / D := by
  obtain ⟨A,hA⟩ := unit_lift he
  let F := packet S (linear D a b u i l) w
  have h (j : (ZMod D)ˣ) :
      coefficient S (quadratic D a b u) w (twoUnit ho) j =
        part (twoUnit ho) A j F (univ \ T) + part (twoUnit ho) A j F T := by
    rw [block_completion S w ho hm hA j, part, part, ← mul_add, sum_sdiff (subset_univ T)]
  simp_rw [h]
  refine (sum_le_sum fun j _ => fourth_add _ _).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (tail_fourth ho A F _ hL)
    (part_fourth ho hm he hA F T W hF hW hs)) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
  ring

end GrossCrossings.Directional.FullDFT
