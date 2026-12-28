import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith

/-!
# Jacobi factors in the paired full-denominator return phase

Let a=2A, b=2B and D=ab-u², with u odd and A coprime to u.
The factor (2a/D) equals one. For two such determinants, the minus
sign from h=jE-kD modulo E cancels the reciprocity sign for D,E.
No squarefree hypothesis or primality of the determinants is needed.
-/

namespace GrossCrossings.Directional.ReciprocalGap

variable {A B D E : ℕ} {u h j k : ℤ}

private theorem odd_square (hu : Odd u) : ∃ z : ℤ, u^2 = 8*z+1 := by
  obtain ⟨v,rfl⟩ := hu
  rcases Int.even_or_odd v with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact ⟨2*w^2+w,by ring⟩
  · exact ⟨2*w^2+3*w+1,by ring⟩

theorem det_mod_four (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u) : D%4=3 := by
  obtain ⟨z,hz⟩ := odd_square hu
  rw [hz,mul_assoc] at hD
  omega

private theorem det_two (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u) (ha : 2 ∣ A) :
    jacobiSym 2 D = 1 := by
  have h8 : D%8=7 := by
    obtain ⟨z,hz⟩ := odd_square hu
    obtain ⟨r,rfl⟩ := ha
    rw [hz,Nat.cast_mul,Nat.cast_ofNat,
      show 4*(2*(r:ℤ))*B = 8*(r*B) by ring] at hD
    omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega : D%2=1)),
    ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

private theorem det_odd {r : ℕ} (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u)
    (hc : A.Coprime u.natAbs) (hr : r ∣ A) (ho : Odd r) :
    jacobiSym r D = 1 := by
  have h4 := det_mod_four hD hu
  have hswap : jacobiSym r D = jacobiSym (-(D:ℤ)) r := by
    rw [jacobiSym.neg _ ho]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))]
    · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
        jacobiSym.quadratic_reciprocity_three_mod_four h h4]
  have href : jacobiSym (-(D:ℤ)) r = jacobiSym (u*u) r := by
    apply jacobiSym.mod_left'
    change -(D:ℤ) ≡ u*u [ZMOD (r:ℤ)]
    rw [Int.modEq_iff_dvd, hD, show u*u-( -(4*(A:ℤ)*B-u^2)) = A*(4*B) by ring]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hr : (r:ℤ) ∣ A) _
  have hc' : u.gcd r = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_dvd_left hr hc).symm
  rw [hswap,href,jacobiSym.mul_left,← sq,jacobiSym.sq_one hc']

/-- At a full admissible block the Jacobi sign (2a/D) is trivial. -/
theorem block_jacobi (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u)
    (hc : A.Coprime u.natAbs) : jacobiSym (2*(2*(A:ℤ))) D = 1 := by
  have h4 := det_mod_four hD hu
  have h₀ : A ≠ 0 := by
    intro ha
    rw [ha, Nat.cast_zero, mul_zero, zero_mul] at hD
    have hpos : 0 < (D:ℤ) := by omega
    nlinarith [sq_nonneg u]
  rw [show 2*(2*(A:ℤ)) = 4*A by ring, jacobiSym.mul_left,
    jacobiSym.at_four (Nat.odd_iff.mpr (by omega : D%2=1)), one_mul]
  suffices hh : ∀ r : ℕ, r ∣ A → jacobiSym r D = 1 from hh A dvd_rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    rcases Nat.even_or_odd r with ⟨l,hl⟩|ho
    · have hr' : r ≠ 0 := ne_zero_of_dvd_ne_zero h₀ hr
      have he : r = 2*l := by omega
      have htwo : 2 ∣ A := dvd_trans ⟨l,he⟩ hr
      have hl' : l ∣ A := dvd_trans ⟨2,by omega⟩ hr
      rw [he,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,det_two hD hu htwo,
        ih l (by omega) hl',one_mul]
    exact det_odd hD hu hc hr ho

/-- In the paired sign, the gap contributes the character of modulus D*E. -/
theorem jacobi_gap (hD : D%4=3) (hE : E%4=3) (hDE : D.Coprime E)
    (gap : h = j*E-k*D) : jacobiSym j D * jacobiSym k E = jacobiSym h (D*E) := by
  have h₁ : jacobiSym h D = jacobiSym (j*E) D := by
    apply jacobiSym.mod_left'
    change h ≡ j*E [ZMOD (D:ℤ)]
    rw [Int.modEq_iff_dvd]
    exact ⟨k,by rw [gap]; ring⟩
  have h₂ : jacobiSym h E = jacobiSym (k * -(D:ℤ)) E := by
    apply jacobiSym.mod_left'
    change h ≡ k * -(D:ℤ) [ZMOD (E:ℤ)]
    rw [Int.modEq_iff_dvd]
    exact ⟨-j,by rw [gap]; ring⟩
  have hsq : jacobiSym E D ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hDE.symm)
  rw [jacobiSym.mul_right' h (by omega : D≠0) (by omega : E≠0),h₁,h₂,
    jacobiSym.mul_left j, jacobiSym.mul_left k, jacobiSym.neg _ (Nat.odd_iff.mpr
      (by omega : E%2=1)), ZMod.χ₄_nat_three_mod_four hE,
    jacobiSym.quadratic_reciprocity_three_mod_four hD hE]
  calc
    _ = jacobiSym j D * jacobiSym k E * (jacobiSym E D)^2 := by rw [hsq,mul_one]
    _ = _ := by ring

/-- Both Jacobi factors from (8) before any simplification. -/
theorem paired_jacobi {A' B' : ℕ} {u' : ℤ}
    (hD : (D:ℤ) = 4*A*B-u^2) (hu : Odd u) (hc : A.Coprime u.natAbs)
    (hE : (E:ℤ) = 4*A'*B'-u'^2) (hu' : Odd u') (hc' : A'.Coprime u'.natAbs)
    (hDE : D.Coprime E) (gap : h = j*E-k*D) :
    (jacobiSym (2*j) D * jacobiSym (2*A) D) *
      (jacobiSym (2*k) E * jacobiSym (2*A') E) = jacobiSym h (D*E) := by
  rw [← jacobi_gap (det_mod_four hD hu) (det_mod_four hE hu') hDE gap]
  have h₁ := block_jacobi hD hu hc
  have h₂ := block_jacobi hE hu' hc'
  rw [jacobiSym.mul_left 2] at h₁ h₂
  rw [jacobiSym.mul_left 2 j,jacobiSym.mul_left 2 k]
  calc
    _ = (jacobiSym 2 D * jacobiSym (2*A) D) * (jacobiSym 2 E * jacobiSym (2*A') E) *
        (jacobiSym j D * jacobiSym k E) := by ring
    _ = _ := by rw [h₁,h₂,one_mul,one_mul]

end GrossCrossings.Directional.ReciprocalGap
