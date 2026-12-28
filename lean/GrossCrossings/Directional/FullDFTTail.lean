import GrossCrossings.Directional.FullDFTChord

/-!
# Removing long dual vectors by finite differences

We take steps of length two to preserve each parity class. This explains
the factor of two in the centered representatives used for the lift.
The final tail bound has no factor depending on the number of frequencies.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ReturnArithmetic

/-- All differences through the given order are supported in the same
finite set. Only the highest difference needs a norm bound. -/
def DifferenceBound (S : Finset Vec) (w : Vec → ℂ) (N : ℕ) (L : ℝ) (t : Vec) : Prop :=
  (∀ k ≤ N, ∀ v ∉ S, ((fwdDiff t)^[k] w) v = 0) ∧
    ∑ v ∈ S, ‖((fwdDiff t)^[N] w) v‖ ≤ L

def height (v : Vec) : ℝ := max |(v.1 : ℝ)| |(v.2 : ℝ)|

def SmallBlock (a b u : ℤ) (R : ℝ) : Prop :=
  |(a : ℝ)| ≤ R ∧ |(b : ℝ)| ≤ R ∧ |(u : ℝ)| ≤ R

variable {D : ℕ} [NeZero D] {a b u i l : ℤ} {R V L : ℝ}
  {S : Finset Vec} {w : Vec → ℂ} {N : ℕ}

omit [NeZero D] in
theorem linear_add (a b u i l : ℤ) (v t : Vec) :
    linear D a b u i l (v+t) = linear D a b u i l v + linear D a b u i l t := by
  simp only [linear,pairing,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_mul]
  ring

private theorem axis_estimate (a b u i l : ℤ)
    (hx : DifferenceBound S w N L (2,0)) (hy : DifferenceBound S w N L (0,2))
    (r : ZMod D) :
    (4 * height (freqX a b u i l r, freqY a b u i l r) / D)^N *
      ‖packet S (linear D a b u i l) w r‖ ≤ (D : ℝ)⁻¹ * L := by
  let s := linear D a b u i l
  have h (t : Vec) (ht : DifferenceBound S w N L t) :=
    (packet_chord_bound S s w t (fun v => linear_add _ _ _ _ _ v t) r N ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have ex : r*s (2,0) = 2*r*((b*i-u*l : ℤ) : ZMod D) := by
    simp [s,linear,pairing]
    ring
  have ey : r*s (0,2) = 2*r*((a*l-u*i : ℤ) : ZMod D) := by
    simp [s,linear,pairing]
    ring
  unfold height
  rcases le_total |(freqX a b u i l r : ℝ)| |(freqY a b u i l r : ℝ)| with hxy|hyx
  · rw [max_eq_right hxy]
    simpa only [freqY,ey] using h (0,2) hy
  · rw [max_eq_left hyx]
    simpa only [freqX,ex] using h (2,0) hx

private theorem row_estimate {p q : ℤ} (hp : |(p : ℝ)| ≤ R) (hq : |(q : ℝ)| ≤ R)
    (x y : ℤ) :
    |((p*x + q*y : ℤ) : ℝ)| ≤ 2*R * height (x,y) := by
  push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hr := (abs_nonneg _).trans hp
  apply (add_le_add
    (mul_le_mul hp (le_max_left |(x : ℝ)| |(y : ℝ)|) (abs_nonneg _) hr)
    (mul_le_mul hq (le_max_right |(x : ℝ)| |(y : ℝ)|) (abs_nonneg _) hr)).trans_eq
  unfold height
  ring

theorem height_lift (hm : minor a b u = D) (hR : SmallBlock a b u R) (i l : ℤ)
    (r : ZMod D) :
    D * height (lift a b u i l r) ≤
      2*R * height (freqX a b u i l r, freqY a b u i l r) := by
  obtain ⟨hx,hy⟩ := lift_eq hm i l r
  have h (x : ℤ) : (D:ℝ) * |(x:ℝ)| = |(((D:ℤ)*x:ℤ) : ℝ)| := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul]
    exact congrArg (fun b : ℝ => b * |(x:ℝ)|) (abs_of_nonneg (Nat.cast_nonneg D)).symm
  rw [height, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), h, h, hx, hy]
  exact max_le (row_estimate hR.1 hR.2.2 _ _) (row_estimate hR.2.2 hR.2.1 _ _)

/-- Decay beyond a box of radius V in the integer lift. -/
theorem long_bound (hm : minor a b u = D) (hR : SmallBlock a b u R)
    (hR' : 0 < R) (hV : 0 < V)
    (hx : DifferenceBound S w N L (2,0)) (hy : DifferenceBound S w N L (0,2))
    (r : ZMod D) (hr : V ≤ height (lift a b u i l r)) :
    ‖packet S (linear D a b u i l) w r‖ ≤ (D : ℝ)⁻¹ * (L * (R / (2*V))^N) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hf : 2*V/R ≤ 4 * height (freqX a b u i l r, freqY a b u i l r) / D := by
    rw [div_le_div_iff₀ hR' hd]
    linarith [(mul_le_mul_of_nonneg_left hr hd.le).trans (height_lift hm hR i l r)]
  have he := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf N)
    (norm_nonneg _)).trans (axis_estimate a b u i l hx hy r)
  rw [← mul_assoc, ← inv_div (2*V) R, inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le he)

/-- The normalized discrete transform cancels the trivial count of D
discarded modes. The statement also allows any subset of those modes. -/
theorem tail_bound (hm : minor a b u = D) (hR : SmallBlock a b u R)
    (hR' : 0 < R) (hV : 0 < V)
    (hx : DifferenceBound S w N L (2,0)) (hy : DifferenceBound S w N L (0,2))
    (J : Finset (ZMod D)) (hJ : ∀ r ∈ J, V ≤ height (lift a b u i l r)) :
    ∑ r ∈ J, ‖packet S (linear D a b u i l) w r‖ ≤ L * (R / (2*V))^N := by
  have hL : 0 ≤ L := (sum_nonneg fun _ _ => norm_nonneg _).trans hx.2
  have hd : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  refine (sum_le_sum fun r hr => long_bound hm hR hR' hV hx hy r (hJ r hr)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_univ J).trans_eq (ZMod.card D))) (by positivity)).trans_eq ?_
  rw [mul_inv_cancel_left₀ hd]

end GrossCrossings.Directional.FullDFT
