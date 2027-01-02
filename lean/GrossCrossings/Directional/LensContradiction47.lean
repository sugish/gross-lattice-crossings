import GrossCrossings.Directional.LensCartan47
import GrossCrossings.Directional.LensPeriod47
import GrossCrossings.Directional.LensTwoCarries47

/-! # The relative Euler coefficient obstruction

We start with integral coefficients and two reduced-power equations.
The passage from bundles to these equations belongs to the paper proof.
All signs, exact divisions and subsequent arithmetic are proved here.
-/

namespace GrossCrossings.Directional.LensContradiction47

open LensPeriod47 LensCartan47 LensLucas47

variable {p n k : ℕ}

/-- An integral coefficient in p(xF+yG)=(x+y)^k, with alternating signs
removed from F and G. -/
def Lift (p n k : ℕ) (f g : ℕ → ℤ) (i : ℕ) : Prop :=
  (p : ℤ) * (g i - f (i+1)) = (-1 : ℤ)^i * (k.choose (n-i) : ℤ)

def red (p : ℕ) (a : ℕ → ℤ) (i : ℕ) : ZMod p := a i

theorem divide {f g : ℕ → ℤ} {i : ℕ} (hp : p.Prime) (h : Lift p n k f g i) :
    (((k.choose (n-i) / p : ℕ)) : ZMod p) =
    (-1 : ZMod p)^i * (red p g i - red p f (i+1)) := by
  unfold Lift at h
  have he : (k.choose (n-i) : ℤ) = (p : ℤ) * ((-1 : ℤ)^i * (g i - f (i+1))) := by
    rw [mul_left_comm, h, ← mul_assoc, ← mul_pow]
    simp
  have hd : p ∣ k.choose (n-i) := by
    have he' : (p : ℤ) ∣ (k.choose (n-i) : ℤ) := ⟨_,he⟩
    exact_mod_cast he'
  have hh : ((k.choose (n-i) / p : ℕ) : ℤ) = (-1 : ℤ)^i * (g i - f (i+1)) := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, he]
  simpa only [red, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_sub] using congrArg (fun z : ℤ => (z : ZMod p)) hh

theorem clash (hp : p.Prime) (h3 : 3 ≤ p) (f g : ℕ → ℤ)
    (hf : First p (red p f)) (hs : Sparse p (red p f)) (hg : First p (red p g))
    (h₁ : Lift p n k f g (p-2)) (h₂ : Lift p n k f g (2*p-3))
    (hc : ((k.choose (n-(p-2)) / p : ℕ) : ZMod p) ≠
          ((k.choose (n-(2*p-3)) / p : ℕ) : ZMod p)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (periodic hf hs h3).2
  have he' := stride hg 0 (p-2) (by omega) (by omega) (by
    rw [zero_mul, zero_add, sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega)
  rw [zero_mul, zero_add, show p-2+(p-1) = 2*p-3 by omega] at he'
  have hw : (-1 : ZMod p)^(p-1) = 1 := by
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    rw [show p-1 = 2*r by omega, pow_mul]
    simp
  have ho : (-1 : ZMod p)^(2*p-3) = (-1 : ZMod p)^(p-2) := by
    rw [show 2*p-3 = (p-2)+(p-1) by omega, pow_add, hw, mul_one]
  apply hc
  rw [divide hp h₁, divide hp h₂, ho, he', show p-2+1=p-1 by omega, he,
    show 2*p-3+1=2*p-2 by omega]

/-- Even the second sparse power equation (for g) is dispensable. -/
theorem cube (hp : p.Prime) (h3 : 3 ≤ p) (f g : ℕ → ℤ)
    (hf : ∀ i, i ≤ p^2-1 → P1 p (red p f) i)
    (hs : Pp p (red p f))
    (hg : ∀ i, i ≤ p^2-1 → P1 p (red p g) i)
    (h : ∀ i, i < L p → Lift p (m p) (K p) f g i) : False := by
  have hL : 2*p-3 < L p := by
    unfold L w
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right (p+2) h3
    omega
  exact clash hp h3 f g (fun i hi => relation hp h3 _ hi (hf i hi))
    (sum_zero hp h3 _ hs) (fun i hi => relation hp h3 _ hi (hg i hi))
    (h _ (by omega)) (h _ hL) (LensTwoCarries47.residues hp h3)

end GrossCrossings.Directional.LensContradiction47
