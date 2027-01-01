import GrossCrossings.Directional.LensTransfer43

/-!
# Transfer at the heights of the join construction

The dimension checks and the transfer hold for every integer p at
least three and every positive b. Neither primality nor a congruence
condition on b enters this part of the construction.
-/

namespace GrossCrossings.Directional.LensStrideTransfer44

open LensSphere31 LensJoinDomain43 LensPowerSteps43

variable {p b : ℕ}

private theorem growth (hp : 3 ≤ p) (b : ℕ) : b*(p-1)+1 ≤ p^b := by
  have h : 0 < p := by omega
  induction b with
  | zero => simp
  | succ i ih =>
    have h₁ : p-1 ≤ p^i*(p-1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos h)
    have h₂ : p^i*p = p^i + p^i*(p-1) := by
      calc
        _ = p^i*(1+(p-1)) := by rw [Nat.add_sub_of_le h]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.succ_mul, pow_succ]
    omega

private theorem two_le (hp : 3 ≤ p) (hb : 1 ≤ b) : 2 ≤ b*(p-1) :=
  le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ hb)

/-- Both the single-factor and product dimension checks, including b=1. -/
theorem bounds (hp : 3 ≤ p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let P := p^b
    let m := 2*P+2*c-1
    let q := p^(2*c+b)
    m+1 < 4*P ∧ 2*P+3 < 4*P ∧ m < 2*q := by
  intro c P m q
  have hc : 2 ≤ c := two_le hp hb
  have hP : c+1 ≤ P := growth hp b
  have hQ : 2*c < p^(2*c) := Nat.lt_pow_self (by omega)
  have hq : 2*P ≤ q := by
    unfold q
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- A version independent of the enumeration of the roots of unity. -/
theorem powers_of_fintype [Fintype (C p)] (hp : 3 ≤ p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let P := p^b
    let m := 2*P+2*c-1
    let q := p^(2*c+b)
    ∀ j : ℕ, j ≤ 2*c-1 → ∀ f : K p (2*q) m → E P × ℝ, Good (2*P) f →
      ∃ g, Good (2*P+j) g ∧ Steps (2*P-2) j f g := by
  intro c P m q j hj f hf
  have hc : 2 ≤ c := two_le hp hb
  have hP : c+1 ≤ P := growth hp b
  obtain ⟨hd,_,hN⟩ := bounds hp hb
  exact LensTransfer43.powers (by omega) (by omega) (by omega) hN hd hf

/-- With the finite label set supplied internally, the only geometric
input is the initial invariant representative with its vanishing range. -/
theorem powers (hp : 3 ≤ p) (hb : 1 ≤ b) :
    letI : NeZero p := ⟨by omega⟩
    letI : Fintype (C p) := Fintype.ofFinite _
    let c := b*(p-1)
    let P := p^b
    let m := 2*P+2*c-1
    let q := p^(2*c+b)
    ∀ j : ℕ, j ≤ 2*c-1 → ∀ f : K p (2*q) m → E P × ℝ, Good (2*P) f →
      ∃ g, Good (2*P+j) g ∧ Steps (2*P-2) j f g := by
  let _ : NeZero p := ⟨by omega⟩
  let _ : Fintype (C p) := Fintype.ofFinite _
  exact powers_of_fintype hp hb

#print axioms bounds
#print axioms powers_of_fintype
#print axioms powers

end GrossCrossings.Directional.LensStrideTransfer44
