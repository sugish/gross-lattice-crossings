import GrossCrossings.Directional.ReciprocalEven

/-!
# The remaining finite coefficient depends only on small residue classes

Since D and E are both 3 modulo 4, the product is 1 modulo 4.
The odd part of the gap can be put in the denominator of the Jacobi
symbol; the power of two only sees D*E modulo eight.
-/

namespace GrossCrossings.Directional.ReciprocalGap

variable {D E D' E' v r : ℕ} {h : ℤ}

private theorem one_mod_four (hD : D%4=3) (hE : E%4=3) : (D*E)%4=1 := by
  rw [Nat.mul_mod, hD, hE]

theorem small_jacobi (hD : D%4=3) (hE : E%4=3) (hr : Odd r)
    (split : h.natAbs = 2^v * r) :
    jacobiSym h (D*E) = ZMod.χ₈ (D*E) ^ v * jacobiSym (D*E) r := by
  have h4 := one_mod_four hD hE
  have hodd : Odd (D*E) := Nat.odd_iff.mpr (by omega)
  have hpos : jacobiSym h (D*E) = jacobiSym ((2^v*r:ℕ):ℤ) (D*E) := by
    rcases Int.natAbs_eq_iff.mp split with he|he
    · rw [he]
    rw [he, jacobiSym.neg _ hodd, ZMod.χ₄_nat_one_mod_four h4, one_mul]
  rw [hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.pow_left, jacobiSym.at_two hodd,
    jacobiSym.quadratic_reciprocity_one_mod_four' hr h4]
  push_cast
  rfl

theorem jacobi_unit_gap (hD : D%4=3) (hE : E%4=3) (hh : h.natAbs = 1) :
    jacobiSym h (D*E) = 1 := by
  rw [small_jacobi hD hE (by decide : Odd 1) (v := 0) (by simpa using hh)]
  simp [jacobiSym.one_right]

variable [NeZero h.natAbs]

noncomputable def finitePart (h : ℤ) [NeZero h.natAbs] (D E : ℕ) (m n : ℤ) : ℂ :=
  (jacobiSym h (D*E) : ℂ) * residue h D E m n

theorem finite_unit_gap (hD : D%4=3) (hE : E%4=3) (hh : h.natAbs = 1) (m n : ℤ) :
    finitePart h D E m n = 1 := by
  rw [finitePart, jacobi_unit_gap hD hE hh, unit_gap hh, Int.cast_one, one_mul]

/-- For a fixed nonzero signed gap and fixed half norms the finite part
only reads the two original determinants modulo eight times the gap. -/
theorem finite_period (hD : D%4=3) (hE : E%4=3)
    (hd : D ≡ D' [MOD 8*h.natAbs]) (he : E ≡ E' [MOD 8*h.natAbs]) (m n : ℤ) :
    finitePart h D E m n = finitePart h D' E' m n := by
  have h4 : 4 ∣ 8*h.natAbs := dvd_mul_of_dvd_left (by decide) _
  have hD' : D'%4=3 := Eq.trans (hd.of_dvd h4).symm hD
  have hE' : E'%4=3 := Eq.trans (he.of_dvd h4).symm hE
  obtain ⟨v,r,hr,hs⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne h.natAbs)
  have hr' : r ∣ 8*h.natAbs := dvd_trans ⟨2^v,by rw [hs,mul_comm]⟩ (dvd_mul_left _ _)
  have h₈ : (D*E : ZMod 8) = D'*E' := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact (hd.mul he).of_dvd (dvd_mul_right _ _)
  have hsym : jacobiSym (D*E) r = jacobiSym (D'*E') r := by
    apply jacobiSym.mod_left'
    change (D:ℤ)*E ≡ D'*E' [ZMOD (r:ℤ)]
    exact_mod_cast (hd.mul he).of_dvd hr'
  have hrD : (D : ZMod h.natAbs) = D' :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd.of_dvd (dvd_mul_left _ _))
  have hrE : (E : ZMod h.natAbs) = E' :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd (dvd_mul_left _ _))
  rw [finitePart,finitePart,small_jacobi hD hE hr hs, small_jacobi hD' hE' hr hs,h₈,hsym]
  unfold residue
  push_cast
  rw [hrD,hrE]

end GrossCrossings.Directional.ReciprocalGap
