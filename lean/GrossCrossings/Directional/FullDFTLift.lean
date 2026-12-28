import GrossCrossings.Directional.FullDFTBlock

/-!
# Centered dual representatives at the full modulus

Write F for the adjugate of the binary block C. The centered residue
of 2rFe has the form Fw with w integral. Its pairing satisfies
s(w) = 2rQ(e) modulo D. Every frequency, including zero, is retained.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open ReturnArithmetic

variable {D : ℕ} [NeZero D] {a b u i l : ℤ}

def center (r : ZMod D) : ℤ :=
  if 2*r.val ≤ D then (r.val : ℤ) else (r.val : ℤ) - D

theorem center_cast (r : ZMod D) : (center r : ZMod D) = r := by
  unfold center
  split <;> simp

def freqX (_a b u i l : ℤ) (r : ZMod D) : ℤ :=
  center (2*r*((b*i-u*l : ℤ) : ZMod D))

def freqY (a _b u i l : ℤ) (r : ZMod D) : ℤ :=
  center (2*r*((a*l-u*i : ℤ) : ZMod D))

def lift (a b u i l : ℤ) (r : ZMod D) : Vec :=
  ((a*freqX a b u i l r + u*freqY a b u i l r) / D,
   (u*freqX a b u i l r + b*freqY a b u i l r) / D)

theorem lift_eq (hm : minor a b u = D) (i l : ℤ) (r : ZMod D) :
    (D : ℤ) * (lift a b u i l r).1 = a*freqX a b u i l r + u*freqY a b u i l r ∧
    (D : ℤ) * (lift a b u i l r).2 = u*freqX a b u i l r + b*freqY a b u i l r := by
  have hd : (a : ZMod D) * b - (u : ZMod D)^2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod D)) hm
    simpa only [minor, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_self] using h
  constructor
  · refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp ?_)
    simp only [Int.cast_add, Int.cast_mul, freqX, freqY, center_cast, Int.cast_sub]
    linear_combination 2*r*i * hd
  · refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp ?_)
    simp only [Int.cast_add, Int.cast_mul, freqX, freqY, center_cast, Int.cast_sub]
    linear_combination 2*r*l * hd

theorem center_abs (r : ZMod D) : 2 * |center r| ≤ (D : ℤ) := by
  have := r.val_lt
  unfold center
  split
  · rw [abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ))]
    omega
  · rw [abs_of_nonpos (by omega : (r.val : ℤ) - D ≤ 0)]
    omega

theorem adj_lift (hm : minor a b u = D) (i l : ℤ) (r : ZMod D) :
    b*(lift a b u i l r).1 - u*(lift a b u i l r).2 = freqX a b u i l r ∧
    a*(lift a b u i l r).2 - u*(lift a b u i l r).1 = freqY a b u i l r := by
  obtain ⟨hx,hy⟩ := lift_eq hm i l r
  have hd : (D : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (NeZero.ne D)
  unfold minor at hm
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination b*hx - u*hy + freqX a b u i l r * hm
  · apply mul_left_cancel₀ hd
    linear_combination a*hy - u*hx + freqY a b u i l r * hm

theorem pairing_lift (hm : minor a b u = D) (i l : ℤ) (r : ZMod D) :
    linear D a b u i l (lift a b u i l r) =
      2*r*((form a b u i l : ℤ) : ZMod D) := by
  obtain ⟨hx,hy⟩ := adj_lift hm i l r
  have h : pairing a b u i l (lift a b u i l r).1 (lift a b u i l r).2 =
      i*freqX a b u i l r + l*freqY a b u i l r := by
    unfold pairing
    linear_combination i*hx + l*hy
  simp only [linear,h,Int.cast_add,Int.cast_mul,freqX,freqY,center_cast,form,
    Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  ring

theorem lift_injective (ho : Odd D) (hm : minor a b u = D)
    (he : IsCoprime (D : ℤ) (form a b u i l)) :
    Function.Injective (lift (D := D) a b u i l) := by
  obtain ⟨A,hA⟩ := unit_lift he
  intro r s hrs
  have h := congrArg (linear D a b u i l) hrs
  rw [pairing_lift hm, pairing_lift hm, ← hA, ← twoUnit_val ho] at h
  exact (twoUnit ho).isUnit.mul_left_cancel (A.isUnit.mul_right_cancel h)

theorem lift_congruence (hm : minor a b u = D) (i l : ℤ) (r : ZMod D) :
    pairing a b u i l (lift a b u i l r).1 (lift a b u i l r).2 ≡
      2 * (r.val : ℤ) * form a b u i l [ZMOD (D : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ D).mp
  simpa only [linear, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
    using pairing_lift hm i l r

end GrossCrossings.Directional.FullDFT
