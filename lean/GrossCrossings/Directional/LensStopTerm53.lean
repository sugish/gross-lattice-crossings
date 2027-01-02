import GrossCrossings.Directional.LensStop53
import GrossCrossings.Directional.LensStopProduct53
import GrossCrossings.Directional.LensStopShift53

/-! # One summand of the stopping test

The allowed row forces a < P, so both binomial coefficients ignore
the high block Q-P modulo p. An out-of-support coefficient or a
negative residual index gives zero, before any natural subtraction
could convert a negative index into a spurious constant term.
-/

namespace GrossCrossings.Directional.LensStop53

variable {p B P Q s a i j : ℕ}

/-- The endpoint a = s is possible, for instance p = P = 3 and s = a = 1. -/
theorem left_bounds (hp : p.Prime) (hP : P = p^B)
    (hs : P ≤ s+(p-1)) (ha : 1 ≤ a) (hi : i+(p-1)*a ≤ 2*P-2-s) :
    a < P ∧ a ≤ s := by
  have hp₂ := hp.two_le
  have hw := Nat.mul_le_mul_left (p-1) ha
  rw [Nat.mul_one] at hw
  have h₁ : 1 < P := by omega
  have hpP : p ≤ P := by
    cases B with
    | zero => rw [pow_zero] at hP; omega
    | succ b =>
      rw [hP,pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have hₛ : 1 ≤ s := by omega
  have gap (k : ℕ) (hk : 0 < k) : k+(p-2) ≤ (p-1)*k := by
    have he : (p-1)*k = (p-2)*k+k := by
      rw [← Nat.succ_mul,show (p-2).succ = p-1 by omega]
    have := Nat.le_mul_of_pos_right (p-2) hk
    omega
  constructor
  · by_contra! h
    have := (gap P (by omega)).trans (Nat.mul_le_mul_left _ h)
    omega
  · by_contra! h
    have ht := Nat.mul_le_mul_left (p-1) (show s+1 ≤ a from h)
    rw [Nat.mul_add,Nat.mul_one] at ht
    have := gap s hₛ
    omega

/-- Absorb the two high blocks, then count the same pair of subsets
by the size j of their intersection. -/
theorem left_term (hp : p.Prime) (hP : P = p^B) (hQ : Q = p*P)
    (hs : P ≤ s+(p-1)) (ha : 1 ≤ a) (hi : i+(p-1)*a ≤ 2*P-2-s)
    (hiP : i < P) (hj : j ≤ a) :
    (row P s (i+(p-1)*j) : ZMod p) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((Q-P+s+1+i+(p-1)*j-P).choose (a-j) : ZMod p) =
    (s.choose a : ZMod p) * ((a.choose j : ZMod p) *
      (if p*j ≤ P-1-i then ((s-a).choose (P-1-i-p*j) : ZMod p) else 0)) := by
  obtain ⟨haP,has⟩ := left_bounds hp hP hs ha hi
  have hQP : P ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hp.pos
  have hm : p^B ∣ Q-P := by
    rw [← hP,hQ,show p*P-P = (p-1)*P by rw [Nat.sub_mul,Nat.one_mul]]
    exact dvd_mul_left _ _
  have hjP : j < p^B := by omega
  have haj : a-j < p^B := by omega
  have hadd : (p-1)*j + j = p*j := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
  let u := i+(p-1)*j
  have hu : u+j = i+p*j := by unfold u; rw [Nat.add_assoc,hadd]
  rw [Nat.add_assoc (Q-P+s+1) i ((p-1)*j)]
  change (row P s u : ZMod p) * ((Q-1-u).choose j : ZMod p) *
    ((Q-P+s+1+u-P).choose (a-j) : ZMod p) = _
  by_cases h : u < P
  · let t := P-1-u
    have h₀ : t = P-1-u := rfl
    have h₁ : Q-1-u = Q-P+t := by omega
    rw [row,if_pos h,← h₀,h₁,choose_shift hp hm hjP]
    by_cases ht : j ≤ t
    · rw [if_pos (show p*j ≤ P-1-i by omega),show P-1-i-p*j = t-j by omega]
      by_cases hs' : t ≤ s
      · have h₂ : Q-P+s+1+u-P = Q-P+(s-t) := by omega
        rw [h₂,choose_shift hp hm haj]
        have he := congrArg (fun z : ℕ => (z : ZMod p)) (triple (s := s) ht hj)
        simpa only [Nat.cast_mul,mul_assoc] using he
      · rw [Nat.choose_eq_zero_of_lt (show s < t by omega),
          Nat.choose_eq_zero_of_lt (show s-a < t-j by omega)]
        simp
    · rw [if_neg (show ¬p*j ≤ P-1-i by omega), Nat.choose_eq_zero_of_lt (show t < j by omega)]
      simp
  · rw [row,if_neg h,if_neg (show ¬p*j ≤ P-1-i by omega)]
    simp

#print axioms left_bounds
#print axioms left_term

end GrossCrossings.Directional.LensStop53
