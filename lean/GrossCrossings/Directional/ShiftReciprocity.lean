import GrossCrossings.Directional.ReciprocalPhase
import GrossCrossings.Directional.ReciprocalJacobi

/-!
# Two physical gaps, one reciprocal modulus

The full-denominator phase of equation (5) in shift-v22.md.
The gaps can have opposite signs and need not be coprime to one another.
We prove the integer congruences first and then the character identity.
-/

namespace GrossCrossings.Directional.ShiftReciprocity

open GrossCrossings.Directional.ReciprocalGap
open scoped ComplexConjugate

def normPair (D E m n : ℤ) : ℤ := E^2*m + D^2*n

def numerator (D E a b m n : ℤ) : ℤ := -m*a*E + n*b*D

def modulus (p q : ℤ) : ℤ := 4*p*q

def shift (p q B B' : ℤ) : ℤ := B*q - B'*p

section Integer

variable {D E p q j k a b j' k' a' b' : ℤ}

/-- Combine the two fractions without dividing by either block entry. -/
theorem single (gap : p = j*E-k*D)
    (ha : D ∣ 4*j*a-1) (hb : E ∣ 4*k*b-1) (m n : ℤ) :
    D*E ∣ 4*p*numerator D E a b m n + normPair D E m n := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨4*j*n*b+4*k*m*a-m*E*x-n*D*y, ?_⟩
  rw [gap, numerator, normPair]
  linear_combination -m*E^2*hx - n*D^2*hy

/-- The second gap is multiplied by the conjugate at the first gap. -/
theorem paired_congruence (gap : p = j*E-k*D) (gap' : q = j'*E-k'*D)
    (ha : D ∣ 4*j*a-1) (hb : E ∣ 4*k*b-1)
    (ha' : D ∣ 4*j'*a'-1) (hb' : E ∣ 4*k'*b'-1) (m n m' n' : ℤ) :
    D*E ∣ modulus p q * (numerator D E a' b' m' n' - numerator D E a b m n) -
      shift p q (normPair D E m n) (normPair D E m' n') := by
  obtain ⟨x,hx⟩ := single gap ha hb m n
  obtain ⟨y,hy⟩ := single gap' ha' hb' m' n'
  refine ⟨p*y-q*x, ?_⟩
  rw [modulus, shift]
  linear_combination p*hy - q*hx

/-- The correction is an integer period for arbitrary representatives. -/
theorem reciprocal_congruence {M Q T c t : ℤ}
    (h : M ∣ Q*T-c) (ht : Q ∣ M*t-1) :
    M*Q ∣ Q*T + M*c*t - c := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := ht
  refine ⟨t*T-y*x, ?_⟩
  linear_combination (1-M*t)*hx - M*x*hy

end Integer

noncomputable section

def wave (M t : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (M : ℂ))

/-- The signed small modulus and the continuous correction. -/
theorem reciprocal_wave {M Q T c t : ℤ} (hM : M ≠ 0) (hQ : Q ≠ 0)
    (h : M ∣ Q*T-c) (ht : Q ∣ M*t-1) :
    wave M T = wave Q (-c*t) * wave (M*Q) c := by
  obtain ⟨z,hz⟩ := reciprocal_congruence h ht
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM
  have hQ' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ
  have he := congrArg (Int.cast : ℤ → ℂ) hz
  push_cast at he
  have div (W : ℂ) : W*T/M = W*(-(c:ℂ)*t)/Q + W*c/(M*Q) + z*W := by
    field_simp
    linear_combination W * he
  unfold wave
  push_cast
  rw [div, Complex.exp_add _ ((z:ℂ)*_), Complex.exp_int_mul_two_pi_mul_I,
    mul_one, Complex.exp_add]

private theorem phase_four {D : ℕ} [NeZero D] {j a : ℤ}
    (ha : (D:ℤ) ∣ 4*j*a-1) (m : ℤ) :
    phase D (2*j) m = wave D (-m*a) := by
  have hv : ((4*j : ℤ) : ZMod D)⁻¹ = (a : ZMod D) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have he := (ZMod.intCast_eq_intCast_iff 1 (4*j*a) D).mpr (Int.modEq_iff_dvd.mpr ha)
    simpa only [Int.cast_one, Int.cast_mul] using he.symm
  have hi : (2 * ((2*j : ℤ) : ZMod D))⁻¹ = (a : ZMod D) := by
    rw [← hv]
    push_cast
    ring_nf
  rw [phase, hi, wave, Int.cast_natCast, ← ZMod.stdAddChar_coe]
  push_cast
  rfl

def fullPhase (D E : ℕ) [NeZero D] [NeZero E] (j k m n : ℤ) : ℂ :=
  (↑(jacobiSym j D * jacobiSym k E) : ℂ) *
    (phase D (2*j) m * phase E (2*k) (-n))

private theorem full_exp {D E : ℕ} [NeZero D] [NeZero E] {j k a b : ℤ}
    (ha : (D:ℤ) ∣ 4*j*a-1) (hb : (E:ℤ) ∣ 4*k*b-1) (m n : ℤ) :
    fullPhase D E j k m n =
    (↑(jacobiSym j D * jacobiSym k E) : ℂ) *
      wave ((D:ℤ)*E) (numerator D E a b m n) := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have he : (E:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne E
  rw [fullPhase, phase_four ha, phase_four hb, wave, wave, wave,
    ← Complex.exp_add, numerator]
  push_cast
  congr 2
  field_simp

private theorem conj_phase {D : ℕ} [NeZero D] (j m : ℤ) :
    conj (phase D j m) = phase D j (-m) := by
  rw [phase, phase, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
    ← neg_mul, Int.cast_neg]

theorem conj_full (D E : ℕ) [NeZero D] [NeZero E] (j k m n : ℤ) :
    conj (fullPhase D E j k m n) = fullPhase D E j k (-m) (-n) := by
  rw [fullPhase, fullPhase, map_mul, map_mul, conj_phase, conj_phase]
  simp only [map_intCast]

private theorem wave_add (M a b : ℤ) :
    wave M a * wave M b = wave M (a+b) := by
  rw [wave, wave, wave, ← Complex.exp_add, Int.cast_add, mul_add, add_div]

private theorem witness {x y : ℤ} (h : IsCoprime x y) : ∃ z, y ∣ x*z-1 := by
  obtain ⟨u,v,hu⟩ := h
  exact ⟨u,-v,by linear_combination hu⟩

private theorem four {D : ℕ} (ho : Odd D) : IsCoprime (4:ℤ) (D:ℤ) := by
  have h : IsCoprime (2:ℤ) (D:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr ho.coprime_two_left
  exact h.mul_left h

private theorem inverse_exists {D E : ℕ} {p j k : ℤ}
    (hDE : D.Coprime E) (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ))
    (hp : (D:ℤ)*E ∣ j*E-k*D-p) : IsCoprime p ((D:ℤ)*E) := by
  obtain ⟨hd,he⟩ := gap_coprime (h := j*E-k*D) rfl hDE hj hk
  obtain ⟨u,v,h⟩ := hd.mul_right he
  obtain ⟨z,hz⟩ := hp
  exact ⟨u,v+u*z,by linear_combination h - u*hz⟩

/-- Existence of the small-modulus inverse in (5) from the two original
unit labels and the centred gap congruences. -/
theorem unit_modulus {D E : ℕ} {p q j k j' k' : ℤ}
    (hD : Odd D) (hE : Odd E) (hDE : D.Coprime E)
    (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ))
    (hj' : IsCoprime j' (D:ℤ)) (hk' : IsCoprime k' (E:ℤ))
    (hp : (D:ℤ)*E ∣ j*E-k*D-p) (hq : (D:ℤ)*E ∣ j'*E-k'*D-q) :
    ∃ t : ℤ, modulus p q ∣ (D:ℤ)*E*t-1 := by
  have h4 := (four hD).mul_right (four hE)
  have hp' := inverse_exists hDE hj hk hp
  have hq' := inverse_exists hDE hj' hk' hq
  exact witness ((h4.mul_left hp').mul_left hq').symm

private theorem gap_jacobi_mod {D E : ℕ} {p j k : ℤ}
    (hD : D%4 = 3) (hE : E%4 = 3) (hDE : D.Coprime E)
    (hp : (D:ℤ)*E ∣ j*E-k*D-p) :
    jacobiSym j D * jacobiSym k E = jacobiSym p (D*E) := by
  rw [jacobi_gap hD hE hDE (h := j*E-k*D) rfl]
  symm
  apply jacobiSym.mod_left'
  change p ≡ j*E-k*D [ZMOD ((D*E:ℕ):ℤ)]
  rw [Int.modEq_iff_dvd, Nat.cast_mul]
  exact hp

private theorem single_mod {D E p j k a b : ℤ}
    (hp : D*E ∣ j*E-k*D-p) (ha : D ∣ 4*j*a-1) (hb : E ∣ 4*k*b-1) (m n : ℤ) :
    D*E ∣ 4*p*numerator D E a b m n + normPair D E m n := by
  obtain ⟨z,hz⟩ := hp
  obtain ⟨x,hx⟩ := single (p := j*E-k*D) rfl ha hb m n
  refine ⟨x-4*z*numerator D E a b m n, ?_⟩
  linear_combination hx - 4*numerator D E a b m n*hz

/-- Simultaneous reciprocity for two signed gaps, including all four
Jacobi factors. The hypotheses use arbitrary representatives of the
original labels. The inverse supplied by 'unit_modulus' can be used
for 'ht'. No primality or squarefreeness is required. -/
theorem shifted {D E : ℕ} [NeZero D] [NeZero E] {p q j k j' k' t : ℤ}
    (hD : D%4 = 3) (hE : E%4 = 3) (hDE : D.Coprime E)
    (hj : IsCoprime j (D:ℤ)) (hk : IsCoprime k (E:ℤ))
    (hj' : IsCoprime j' (D:ℤ)) (hk' : IsCoprime k' (E:ℤ))
    (hp : (D:ℤ)*E ∣ j*E-k*D-p) (hq : (D:ℤ)*E ∣ j'*E-k'*D-q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (ht : modulus p q ∣ (D:ℤ)*E*t-1)
    (m n m' n' : ℤ) :
    let c := shift p q (normPair D E m n) (normPair D E m' n')
    fullPhase D E j' k' m' n' * conj (fullPhase D E j k m n) =
      (↑(jacobiSym (p*q) (D*E)) : ℂ) *
        (wave (modulus p q) (-c*t) * wave ((D:ℤ)*E*modulus p q) c) := by
  have h4D := four (Nat.odd_iff.mpr (by omega : D%2=1))
  have h4E := four (Nat.odd_iff.mpr (by omega : E%2=1))
  obtain ⟨a,ha⟩ := witness (h4D.mul_left hj)
  obtain ⟨b,hb⟩ := witness (h4E.mul_left hk)
  obtain ⟨a',ha'⟩ := witness (h4D.mul_left hj')
  obtain ⟨b',hb'⟩ := witness (h4E.mul_left hk')
  have hM : (D:ℤ)*E ≠ 0 :=
    mul_ne_zero (by exact_mod_cast NeZero.ne D) (by exact_mod_cast NeZero.ne E)
  have hQ : modulus p q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hp0) hq0
  have hc : (D:ℤ)*E ∣ modulus p q *
      (numerator D E a' b' m' n' + numerator D E a b (-m) (-n)) -
      shift p q (normPair D E m n) (normPair D E m' n') := by
    obtain ⟨x,hx⟩ := single_mod hp ha hb m n
    obtain ⟨y,hy⟩ := single_mod hq ha' hb' m' n'
    refine ⟨p*y-q*x, ?_⟩
    rw [modulus, shift, show numerator D E a b (-m) (-n) = -numerator D E a b m n by
      unfold numerator
      ring]
    linear_combination p*hy - q*hx
  dsimp only
  rw [conj_full, full_exp ha' hb', full_exp ha hb, gap_jacobi_mod hD hE hDE hp,
    gap_jacobi_mod hD hE hDE hq, mul_mul_mul_comm, wave_add,
    reciprocal_wave hM hQ hc ht, jacobiSym.mul_left, Int.cast_mul,
    mul_comm (↑(jacobiSym q (D*E)) : ℂ)]

end

end GrossCrossings.Directional.ShiftReciprocity
