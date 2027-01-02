import GrossCrossings.Directional.LensSpecial46

/-! # Admissibility and the original cutoff for the prime-power family

The first and second inequalities in `range` are the hypotheses on the
source dimension index and detection parameter in Minowa's Lemma 5.1.
`initial` uses the cutoff and nested quotient as printed in that lemma.
This file concerns the arithmetic test only.
-/

namespace GrossCrossings.Directional.LensSpecial46

open LensData46

variable {p h s H A i d : ℕ}

def initial (p A d : ℕ) : Prop :=
  ∃ i : ℕ, i < d+1-(d+1)/(p+1) ∧
    ¬(p : ℤ) ^ (i/(p-1)/p+1) ∣ C p A i

theorem cutoff (hp : 0 < p) :
    i < d+1-(d+1)/(p+1) ↔ i+i/p ≤ d := by
  have hd := Nat.zero_le ((d+1)/(p+1))
  have hi := Nat.zero_le (i/p)
  have h₁ : i < d+1-(d+1)/(p+1) ↔ (d+1)/(p+1) < d+1-i := by omega
  have h₂ : i+i/p ≤ d ↔ i/p < d+1-i := by omega
  rw [h₁, h₂, Nat.div_lt_iff_lt_mul (Nat.succ_pos _), Nat.div_lt_iff_lt_mul hp,
      Nat.mul_succ]
  by_cases h : i ≤ d+1
  · omega
  · rw [Nat.sub_eq_zero_of_le (by omega : d+1 ≤ i), Nat.zero_mul]
    omega

theorem initial_iff_head (hp : 0 < p) : initial p A d ↔ head p A d := by
  unfold initial head
  simp only [cutoff hp, Nat.div_div_eq_div_mul, Nat.mul_comm (p-1) p]

theorem initial_iff (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : initial p (s+h) d ↔ (p+1)*H-2 ≤ d :=
  (initial_iff_head hp.pos).trans (head_iff hp hh hH hs)

theorem range (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) :
    p-1 ≤ p^(s+h)-1 ∧ (p+1)*H-2 ≤ p^(s+h)-1-1 ∧
      2*(p^(s+h)-1)-((p+1)*H-2) = 2*p^(s+h)-(p+1)*H := by
  have hH' : 1 < H := by
    rw [hH]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have hs' : 0 < s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, Nat.mul_zero] at hs
    omega)
  have hpow : p*H = p^h := by rw [hH, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp' := hp.two_le
  have hle : p+1 ≤ p*p := by
    have htw := Nat.mul_le_mul_right p hp.two_le
    omega
  have hlow : p+1 ≤ (p+1)*H := Nat.le_mul_of_pos_right _ (by omega)
  have hsize : (p+1)*H ≤ p^(s+h) := by
    refine (Nat.mul_le_mul_right H hle).trans ?_
    rw [Nat.mul_assoc, hpow, ← pow_succ']
    exact Nat.pow_le_pow_right hp.pos (by omega)
  omega

private theorem primeFive : Nat.Prime 5 := by decide

private theorem five_initial (d : ℕ) : initial 5 3 d ↔ 28 ≤ d := by
  have he := initial_iff (H := 5) (h := 2) (s := 1) (d := d) primeFive (by decide) rfl rfl
  exact he

private theorem five_full (d : ℕ) : full 5 3 d ↔ 28 ≤ d := by
  have he := full_iff (H := 5) (h := 2) (s := 1) (d := d) primeFive (by decide) rfl rfl
  exact he

private theorem five_index : IsLeast {i : ℕ | ¬ (5 : ℤ) ^ (i / 20 + 1) ∣ C 5 3 i} 24 := by
  have he := least_index (H := 5) (h := 2) (s := 1) primeFive (by decide) rfl rfl
  exact he

/-- At p=5 the first eligible d is 28 and the least witnessing i
is 24. The nondivisibility is deduced from the exact valuation
argument, without invoking a native decision procedure. -/
theorem five :
    (∀ d : ℕ, (initial 5 3 d ↔ 28 ≤ d) ∧ (full 5 3 d ↔ 28 ≤ d)) ∧
    IsLeast {i : ℕ | ¬ (5 : ℤ) ^ (i / 20 + 1) ∣ C 5 3 i} 24 ∧
    2*(2*(125-1)-28) = (440 : ℕ) :=
  ⟨fun d => ⟨five_initial d, five_full d⟩, five_index, rfl⟩

#print axioms cutoff
#print axioms initial_iff
#print axioms range
#print axioms five

end GrossCrossings.Directional.LensSpecial46
