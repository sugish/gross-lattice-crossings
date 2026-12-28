import GrossCrossings.Directional.FourthOrthogonality
import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Tactic.FieldSimp

/-!
# Weighted fourth moments of the dual norm phases

All sums here are finite. The enumeration of small vectors and the
upper bound on the integer energy are separate inputs.
-/

open Finset
namespace GrossCrossings.Directional.FourNormWeighted

variable {d : ℕ} [NeZero d] {ι : Type*}

private theorem grouped (W : Finset ι) (f : ι → ZMod d) (w : ι → ℂ) :
    (∑ j : ZMod d, ‖∑ x ∈ W, w x * ZMod.stdAddChar (j * f x)‖^4) =
      (d : ℝ) * ∑ t : ZMod d,
        ‖∑ p ∈ (W ×ˢ W).filter (fun p => f p.1 + f p.2 = t), w p.1 * w p.2‖^2 := by
  let F (p : ι × ι) := f p.1 + f p.2
  let A (t : ZMod d) := ∑ p ∈ (W ×ˢ W).filter (fun p => F p = t), w p.1 * w p.2
  have hs (j : ZMod d) : (∑ x ∈ W, w x * ZMod.stdAddChar (j * f x))^2 =
      CrossDual.packet univ id A j := by
    calc
      _ = ∑ p ∈ W ×ˢ W, w p.1 * w p.2 * ZMod.stdAddChar (j * F p) := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [F, mul_add, AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [← sum_fiberwise (W ×ˢ W) F]
        unfold CrossDual.packet
        refine sum_congr rfl fun t _ => ?_
        unfold A
        rw [Finset.sum_mul]
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, id_eq]
  calc
    _ = ∑ j : ZMod d, ‖CrossDual.packet univ id A j‖^2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← hs j, norm_pow, ← pow_mul]
    _ = _ := CrossDual.packet_parseval univ id A Function.injective_id

/-- Bounded complex weights with no sign or phase restriction. -/
theorem fourth_bound (W : Finset ι) (f : ι → ZMod d) (w : ι → ℂ)
    {B : ℝ} (hw : ∀ x ∈ W, ‖w x‖ ≤ B) :
    (∑ j : ZMod d, ‖∑ x ∈ W, w x * ZMod.stdAddChar (j * f x)‖^4) ≤
      (d : ℝ) * B^4 * (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
        f p.1.1 + f p.1.2 = f p.2.1 + f p.2.2).card := by
  calc
    _ ≤ B^4 * ∑ j : ZMod d, ‖∑ x ∈ W, (1 : ℂ) * ZMod.stdAddChar (j * f x)‖^4 := by
      rw [grouped, grouped, mul_left_comm (B^4)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      let J := (W ×ˢ W).filter fun p => f p.1 + f p.2 = t
      have h : ‖∑ p ∈ J, w p.1 * w p.2‖ ≤ (J.card : ℝ) * B^2 := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _p ∈ J, B^2 := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
            rw [norm_mul, sq]
            exact mul_le_mul (hw p.1 hx) (hw p.2 hy) (norm_nonneg _)
              ((norm_nonneg _).trans (hw p.1 hx))
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
      change _ ≤ B^4 * ‖∑ _p ∈ J, (1 : ℂ) * 1‖^2
      simp only [sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact le_of_eq (by ring)
    _ = _ := by
      simp only [one_mul, FourthOrthogonality.fourth]
      ring

omit [NeZero d] in
/-- An additive phase collision lifts through k by multiplication,
even if k and d have common prime factors. -/
theorem lift_pair {k : ℤ} (W : Finset ι) (t Q : ι → ℤ)
    (hs : ∀ x ∈ W, 0 ≤ Q x ∧ 2 * Q x < k * (d : ℤ))
    (ht : ∀ x ∈ W, Q x ≡ 4 * k^2 * t x [ZMOD k * (d : ℤ)])
    {x y z v : ι} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hv : v ∈ W)
    (he : (t x : ZMod d) + t y = (t z : ZMod d) + t v) :
    Q x + Q y = Q z + Q v := by
  have h (a b : ι) (ha : a ∈ W) (hb : b ∈ W) :
      Q a + Q b ≡ 4 * k^2 * (t a + t b) [ZMOD k * (d : ℤ)] := by
    rw [mul_add]
    exact (ht a ha).add (ht b hb)
  have hm : t x + t y ≡ t z + t v [ZMOD (d : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ d).mp
    rwa [Int.cast_add, Int.cast_add]
  apply ReturnArithmetic.common_norm _ _ _ _ (h x y hx hy) (h z v hz hv) hm
  all_goals linarith [(hs x hx).1, (hs x hx).2, (hs y hy).1, (hs y hy).2,
    (hs z hz).1, (hs z hz).2, (hs v hv).1, (hs v hv).2]

/-- The full additive fourth moment bounded by integer energy.
The phases can be any integer lifts satisfying the indicated congruence. -/
theorem integer_fourth {k : ℤ} (W : Finset ι) (t Q : ι → ℤ) (w : ι → ℂ)
    {B : ℝ} (hw : ∀ x ∈ W, ‖w x‖ ≤ B)
    (hs : ∀ x ∈ W, 0 ≤ Q x ∧ 2 * Q x < k * (d : ℤ))
    (ht : ∀ x ∈ W, Q x ≡ 4 * k^2 * t x [ZMOD k * (d : ℤ)]) :
    (∑ j : ZMod d, ‖∑ x ∈ W, w x * ZMod.stdAddChar (j * (t x : ZMod d))‖^4) ≤
      (d : ℝ) * B^4 * (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
        Q p.1.1 + Q p.1.2 = Q p.2.1 + Q p.2.2).card := by
  apply le_trans (fourth_bound W (fun x => (t x : ZMod d)) w hw)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hm, ?_⟩
  simp only [mem_product] at hm
  exact lift_pair W t Q hs ht hm.1.1 hm.1.2 hm.2.1 hm.2.2 he

/-- The truncated normalized packet on the units. The multiplier c
can be taken to be −1/2 when d is odd. The complex Gauss phase is
arbitrary subject to its squared magnitude. -/
theorem normalized_units {k : ℤ} (W : Finset ι) (t Q : ι → ℤ) (w : ι → ℂ)
    {B : ℝ} (hw : ∀ x ∈ W, ‖w x‖ ≤ B)
    (hs : ∀ x ∈ W, 0 ≤ Q x ∧ 2 * Q x < k * (d : ℤ))
    (ht : ∀ x ∈ W, Q x ≡ 4 * k^2 * t x [ZMOD k * (d : ℤ)])
    (c : (ZMod d)ˣ) (G : (ZMod d)ˣ → ℂ) (hG : ∀ j, ‖G j‖^2 = (d : ℝ)⁻¹) :
    (∑ j : (ZMod d)ˣ, ‖G j * ∑ x ∈ W, w x *
      ZMod.stdAddChar ((↑(c * j⁻¹) : ZMod d) * (t x : ZMod d))‖^4) ≤
      B^4 * (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
        Q p.1.1 + Q p.1.2 = Q p.2.1 + Q p.2.2).card / (d : ℝ) := by
  let σ : (ZMod d)ˣ → ZMod d := fun j => ↑(c * j⁻¹)
  let f (j : ZMod d) := ‖∑ x ∈ W, w x * ZMod.stdAddChar (j * (t x : ZMod d))‖^4
  have hi : Function.Injective σ := by
    intro a b hab
    exact inv_injective (mul_left_cancel (Units.val_injective hab : c * a⁻¹ = c * b⁻¹))
  have hsub : (∑ j : (ZMod d)ˣ, f (σ j)) ≤ ∑ j : ZMod d, f j := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
      unfold f
      positivity
  have hfour (j : (ZMod d)ˣ) : ‖G j‖^4 = ((d : ℝ)⁻¹)^2 := by
    rw [← hG, ← pow_mul]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [norm_mul, mul_pow, hfour, ← mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (hsub.trans (integer_fourth W t Q w hw hs ht)) (sq_nonneg ((d : ℝ)⁻¹))).trans
  exact le_of_eq (by field_simp)

open ReturnArithmetic in
/-- Specialization to the adjugate form. Here r is the integer lift of
the contributing residue after division by k over the integers. -/
theorem adjugate_units {a b u i j k : ℤ} (W : Finset (ℤ × ℤ))
    (r : ℤ × ℤ → ℤ) (w : ℤ × ℤ → ℂ) {B : ℝ}
    (hw : ∀ x ∈ W, ‖w x‖ ≤ B)
    (hD : minor a b u = k * (d : ℤ))
    (hunit : IsCoprime (k * (d : ℤ)) (form a b u i j))
    (hs : ∀ x ∈ W, 0 ≤ form a b u x.1 x.2 ∧ 2 * form a b u x.1 x.2 < k * (d : ℤ))
    (hp : ∀ x ∈ W, pairing a b u i j x.1 x.2 ≡
      2 * k * r x * form a b u i j [ZMOD k * (d : ℤ)])
    (c : (ZMod d)ˣ) (G : (ZMod d)ˣ → ℂ) (hG : ∀ n, ‖G n‖^2 = (d : ℝ)⁻¹) :
    (∑ n : (ZMod d)ˣ, ‖G n * ∑ x ∈ W, w x * ZMod.stdAddChar
      ((↑(c * n⁻¹) : ZMod d) * (↑(form a b u i j * (r x)^2) : ZMod d))‖^4) ≤
      B^4 * (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
        form a b u p.1.1.1 p.1.1.2 + form a b u p.1.2.1 p.1.2.2 =
        form a b u p.2.1.1 p.2.1.2 + form a b u p.2.2.1 p.2.2.2).card / (d : ℝ) :=
  normalized_units W (fun x => form a b u i j * (r x)^2)
    (fun x => form a b u x.1 x.2) w hw hs
    (fun x hx => dual_phase hD hunit (hp x hx)) c G hG

end GrossCrossings.Directional.FourNormWeighted
