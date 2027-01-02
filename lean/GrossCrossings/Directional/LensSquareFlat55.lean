import GrossCrossings.Directional.LensSquareData55

/-! # Flatness up to the next multiple of p

Each step decreases the residue by one. The last value may be a
multiple of p, but no step begins at such a value.
-/

namespace GrossCrossings.Directional.LensSquare55

open LensContradiction47

theorem flat_seq {p : ℕ} {f : ℕ → ℤ} (hp : p.Prime) (hf : Flat p f)
    (i j : ℕ) (hj : j ≤ i%p) : red p f (i+(p-1)*j) = red p f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp : j < p := lt_trans hj (Nat.mod_lt _ hp.pos)
    have hn : ¬ p ∣ i+(p-1)*j := by
      intro hd
      have he : i+(p-1)*j+j = i+p*j := by
        rw [Nat.add_assoc,Nat.sub_mul,Nat.one_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
      have hm : (i+(p-1)*j+j)%p = (i+p*j)%p := congrArg (· % p) he
      rw [Nat.add_mod (i+(p-1)*j),Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt hjp,Nat.add_mod i,Nat.mod_eq_zero_of_dvd (dvd_mul_right p j),
        add_zero,Nat.mod_mod] at hm
      omega
    rw [Nat.mul_succ,← Nat.add_assoc,hf _ hn,ih (by omega)]

#print axioms flat_seq

end GrossCrossings.Directional.LensSquare55
