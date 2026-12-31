import GrossCrossings.Directional.LensGrowth31

/-!
# Carry gain for a prime-power modulus

The shift `u` absorbs the length of a block of `e` ordinary valuation
steps. Below the shift an extra block remains. At and above it, the
number of complete blocks in `j` compensates for the logarithmic loss.
The numerical estimate uses only the lower bound on the base.
-/

namespace GrossCrossings.Directional.LensUnified33

/-- Uniform gain with block size `e` and logarithmic shift `u`. -/
theorem gain {p e u B d j : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) (hu : e ≤ p ^ u)
    (hB : 1 ≤ B) (hd : e * B + e - 1 + u ≤ d)
    (hj : 1 ≤ j) (hjC : j < e * (1 + B * (p - 1))) :
    let r := Nat.log p j
    let s := (d - r) / e
    let t := j / e
    let h := 2 * (p - 1)
    1 ≤ s ∧ h * B + 1 ≤ h * s - 1 + 2 * t := by
  intro r s t h
  rcases lt_or_ge r u with hr | hr
  · have hs : B + 1 ≤ s := by
      apply (Nat.le_div_iff_mul_le he).mpr
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B e]
      omega
    have hm := Nat.mul_le_mul_left h hs
    rw [Nat.mul_succ] at hm
    have hh : 2 ≤ h := by unfold h; omega
    omega
  have ht : p ^ (r - u) ≤ t := by
    apply (Nat.le_div_iff_mul_le he).mpr
    calc
      _ ≤ p ^ (r - u) * p ^ u := Nat.mul_le_mul_left _ hu
      _ = p ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
      _ ≤ j := Nat.pow_log_le_self _ (by omega)
  have hlin := (LensGrowth31.linear_le_pow (by omega : 1 ≤ p) (r - u)).trans ht
  have hcut : t < 1 + B * (p - 1) := by
    apply (Nat.div_lt_iff_lt_mul he).mpr
    rw [Nat.mul_comm]
    exact hjC
  have hk : r - u < B := by
    apply Nat.lt_of_not_le
    intro hle
    have hm := Nat.mul_le_mul_right (p - 1) hle
    omega
  have hs : B - (r - u) / e ≤ s := by
    apply (Nat.le_div_iff_mul_le he).mpr
    rw [Nat.mul_comm, Nat.mul_sub]
    have hrem := Nat.mod_lt (r - u) he
    have hsplit := Nat.mod_add_div (r - u) e
    omega
  have hk' := Nat.div_le_self (r - u) e
  have hsum : B ≤ s + (r - u) := by omega
  have hm := Nat.mul_le_mul_left h hsum
  rw [Nat.mul_add, show h * (r - u) = 2 * ((r - u) * (p - 1)) by
    unfold h
    rw [Nat.mul_assoc, Nat.mul_comm (p - 1)]] at hm
  omega

#print axioms gain

end GrossCrossings.Directional.LensUnified33
