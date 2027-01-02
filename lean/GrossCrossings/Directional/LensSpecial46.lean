import GrossCrossings.Directional.LensSpecial46Binomial

/-! # First coefficient obstruction for an infinite family of prime powers

The first nonzero residue occurs when the final reflected index reaches
the power p^h. This argument does not require an asymptotic size cutoff.
It proves the exact threshold for both the initial and full arithmetic
tests. No claim about existence of an axial map follows from a failed test.
-/

namespace GrossCrossings.Directional.LensSpecial46

open LensData46

variable {p h s H d : ℕ}

private theorem floor_split {a u v b : ℕ} (hv : v < b) (ha : a = u*b+v) : a/b = u := by
  have hb : 0 < b := Nat.zero_lt_of_lt hv
  have hlo : u ≤ a/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hhi : a/b < u+1 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega)
  omega

private theorem arithmetic (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) :
    0 < s ∧ p*H-1+1 = p^h ∧ (p*H-1)/(p*(p-1)) = s ∧
      (p*H-1) + (p*H-1)/p = (p+1)*H-2 := by
  have hp' := hp.one_lt
  have hh' : 1 < H := by
    rw [hH]
    exact Nat.one_lt_pow (by omega) hp'
  have hs' : 0 < s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, Nat.mul_zero] at hs
    omega)
  have hpow : p*H = p^h := by rw [hH, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpos : 0 < p*H := Nat.mul_pos hp.pos (by omega)
  have eq1 : p*H = s*(p*(p-1))+p := by
    calc
      _ = p*((p-1)*s+1) := by rw [hs]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm _ s]
  have eq2 : p*H = (H-1)*p+p := by
    rw [← Nat.succ_mul, show (H-1).succ = H by omega, Nat.mul_comm]
  have hdiv : (p*H-1)/p = H-1 := floor_split (v := p-1) (by omega) (by omega)
  refine ⟨hs', by omega, floor_split (v := p-1) ?_ (by omega), ?_⟩
  · have hmul := Nat.mul_le_mul_right (p-1) hp.two_le
    omega
  · rw [hdiv, Nat.succ_mul]
    omega

/-- All smaller indices fail and the stated index succeeds. -/
theorem least_index (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : IsLeast
    {i : ℕ | ¬ (p : ℤ) ^ (i / (p*(p-1)) + 1) ∣ C p (s+h) i} (p*H-1) := by
  obtain ⟨hs', hpow, hval, _⟩ := arithmetic hp hh hH hs
  constructor
  · show ¬ (p : ℤ) ^ ((p*H-1) / (p*(p-1)) + 1) ∣ C p (s+h) (p*H-1)
    rw [hval]
    exact C_exact hp hs' hpow
  · intro i hi
    by_contra! hlt
    have hdiv : i / (p*(p-1)) ≤ s := (Nat.div_le_div_right hlt.le).trans hval.le
    exact hi (C_dvd (h := h) hp (by omega) (by omega) (by omega))

theorem head_iff (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : head p (s+h) d ↔ (p+1)*H-2 ≤ d := by
  obtain ⟨_, _, _, hcut⟩ := arithmetic hp hh hH hs
  have hleast := least_index hp hh hH hs
  rw [← hcut]
  constructor
  · rintro ⟨i, hid, hi⟩
    have hle := hleast.2 hi
    exact (Nat.add_le_add hle (Nat.div_le_div_right hle)).trans hid
  · exact fun hd => ⟨_, hd, hleast.1⟩

theorem full_iff (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : full p (s+h) d ↔ (p+1)*H-2 ≤ d := by
  obtain ⟨hs', hpow, hval, hcut⟩ := arithmetic hp hh hH hs
  have hp' := hp.one_lt
  have hH' : 0 < H := by rw [hH]; exact pow_pos hp.pos _
  have hpos : 0 < p*H := Nat.mul_pos hp.pos hH'
  rw [Nat.mul_comm (p-1) s] at hs
  constructor
  · rintro ⟨i, hid, hi⟩
    by_contra! hlt
    apply hi
    by_cases ha : i < p*H-1
    · have hdiv : i / (p*(p-1)) ≤ s := (Nat.div_le_div_right ha.le).trans hval.le
      exact C_dvd (h := h) hp (by omega) (by omega) (by omega)
    · have hhi : i+1 < p^(h+1) := by
        rw [pow_succ', ← hpow, Nat.sub_add_cancel hpos, ← Nat.mul_assoc]
        have hle : p+1 ≤ p*p := by
          have htw := Nat.mul_le_mul_right p (show 2 ≤ p from hp.two_le)
          omega
        exact lt_of_lt_of_le (show i+1 < (p+1)*H by omega) (Nat.mul_le_mul_right H hle)
      have hdiv : (d-i)/(p-1) < s := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p-1)).mpr
        rw [Nat.succ_mul] at hlt
        omega
      exact C_dvd hp hhi (by omega) (by omega)
  · intro hd
    have hdiv : s ≤ (d-(p*H-1))/(p-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
      rw [Nat.succ_mul] at hd
      omega
    refine ⟨p*H-1, (Nat.le_add_right _ _).trans (hcut.le.trans hd), ?_⟩
    rw [hval, min_eq_left hdiv]
    exact C_exact hp hs' hpow

theorem geometric (hp : p.Prime) (n : ℕ) :
    (p-1)*((p^n-1)/(p-1))+1 = p^n := by
  have hdiv : p-1 ∣ p^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos := pow_pos hp.pos n
      have he : p^(n+1)-1 = p*(p^n-1)+(p-1) := by
        have hx := Nat.mul_sub_left_distrib p (p^n) 1
        rw [Nat.mul_one] at hx
        rw [pow_succ', hx]
        have := Nat.mul_le_mul_left p hpos
        rw [Nat.mul_one] at this
        have := hp.pos
        omega
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_right ih p) (dvd_refl _)
  exact (congrArg (· + 1) (Nat.mul_div_cancel' hdiv)).trans
    (Nat.sub_add_cancel (show 1 ≤ p^n from pow_pos hp.pos _))

/-- Simultaneous thresholds for the two coefficient tests, with no
assumption about the presentation or its topological interpretation. -/
theorem thresholds (hp : p.Prime) (hh : 2 ≤ h) (d : ℕ) :
    let H := p^(h-1)
    let s := (H-1)/(p-1)
    (head p (s+h) d ↔ (p+1)*H-2 ≤ d) ∧ (full p (s+h) d ↔ (p+1)*H-2 ≤ d) := by
  exact ⟨head_iff hp hh rfl (geometric hp _), full_iff hp hh rfl (geometric hp _)⟩

#print axioms thresholds
#print axioms least_index
#print axioms head_iff
#print axioms full_iff

end GrossCrossings.Directional.LensSpecial46
