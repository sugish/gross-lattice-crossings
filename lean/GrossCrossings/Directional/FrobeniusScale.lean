import GrossCrossings.Directional.FrobeniusWitness

/-!
# Removing a common divisor from all generators except one

The scaled last gap is exact. In the positive-coefficient convention
there is no additive correction term.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusScale

variable {ι : Type*} [Fintype ι] {x : ι → ℕ} {k v z m : ℕ}

/-- Separate the special coefficient from a positive representation. -/
theorem rep_block_iff :
    Rep (block v x z) (v * k) m ↔
      ∃ c l : ℕ, 0 < c ∧ Rep x k l ∧ z*c + v*l = m := by
  constructor
  · rintro ⟨y, t, hy, ht, he⟩
    refine ⟨y none, _, hy none, ⟨fun i => y (some i), t, fun i => hy (some i), ht, rfl⟩, ?_⟩
    rw [Fintype.sum_option] at he
    simpa only [block, mul_add, mul_sum, mul_assoc, add_assoc] using he
  · rintro ⟨c, l, hc, ⟨y, t, hy, ht, rfl⟩, he⟩
    let Y : Option ι → ℕ := fun i => i.elim c y
    refine ⟨Y, t, ?_, ht, ?_⟩
    · intro i
      cases i with
      | none => exact hc
      | some i => exact hy i
    · rw [Fintype.sum_option]
      change z*c + (∑ i, v * x i * y i) + v*k*t = m
      simpa only [mul_add, mul_sum, mul_assoc, add_assoc] using he

theorem rep_single_iff :
    Rep (block 1 x z) k m ↔ ∃ c l : ℕ, 0 < c ∧ Rep x k l ∧ z*c + l = m := by
  simpa only [one_mul] using
    (rep_block_iff (v := 1) (x := x) (z := z) (k := k) (m := m))

/-- For a target divisible by v, its special coefficient is divisible by v. -/
theorem descend (hv : 0 < v) (hz : z.Coprime v)
    (hr : Rep (block v x z) (v*k) (v*m)) :
    Rep (block 1 x z) k m := by
  obtain ⟨c, l, hc, hl, he⟩ := rep_block_iff.mp hr
  have hd : v ∣ z*c := (Nat.dvd_add_iff_left (dvd_mul_right v l)).mpr
    ⟨m, he⟩
  obtain ⟨d, rfl⟩ := hz.symm.dvd_of_dvd_mul_left hd
  refine rep_single_iff.mpr ⟨d, l, Nat.pos_of_mul_pos_left hc, hl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hv
  rw [mul_add, mul_left_comm]
  exact he

/-- An overshoot of fewer than v special generators can be removed
from a lifted representation, keeping its special coefficient positive. -/
theorem lift {r N : ℕ} (hr : r < v) (hN : N + z*r = v*m)
    (hm : Rep (block 1 x z) k m) : Rep (block v x z) (v*k) N := by
  obtain ⟨c, l, hc, hl, rfl⟩ := rep_single_iff.mp hm
  have hcr : r < v*c := lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hc)
  refine rep_block_iff.mpr ⟨v*c-r, l, Nat.sub_pos_of_lt hcr, hl, ?_⟩
  apply Nat.add_right_cancel (m := z*r)
  rw [hN, add_right_comm, ← mul_add, Nat.sub_add_cancel hcr.le]
  ring

omit [Fintype ι] in
private theorem residue_shift (hv : 0 < v) (hz : z.Coprime v) (N : ℕ) :
    ∃ r < v, v ∣ N + z*r := by
  let _ : NeZero v := ⟨hv.ne'⟩
  let r : ZMod v := (z : ZMod v)⁻¹ * -(N : ZMod v)
  refine ⟨r.val, r.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [r]
  rw [← mul_assoc, ZMod.coe_mul_inv_eq_one z hz, one_mul, add_neg_cancel]

theorem f_scale (hv : 0 < v) (hk : 0 < k) (hx : Primitive x k) (hz : z.Coprime v) :
    f (block v x z) (v*k) = v * f (block 1 x z) k := by
  have hp := primitive_block (q := v*k) rfl hx hz
  have h1 := primitive_block (q := k) (v := 1) (one_mul k).symm hx (Nat.coprime_one_right z)
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨r, hr, m, hm⟩ := residue_shift hv hz (f (block v x z) (v*k))
    have hm' : f (block 1 x z) k < m := by
      apply Nat.lt_of_mul_lt_mul_left (a := v)
      omega
    exact last_gap hp (Nat.mul_pos hv hk) (lift hr hm (rep_of_lt h1 hm'))
  · exact gap_le hp (fun h => last_gap h1 hk (descend hv hz h))

theorem f_scale_bounds (hv : 0 < v) (hk : 0 < k) (hx : Primitive x k) (hz : z.Coprime v) :
    v*z ≤ f (block v x z) (v*k) ∧ f (block v x z) (v*k) ≤ v * (z + f x k) := by
  refine ⟨vz_le_f (Nat.mul_pos hv hk) rfl hx hz, ?_⟩
  rw [f_scale hv hk hx hz]
  apply Nat.mul_le_mul_left
  by_contra! hgt
  have h1 := primitive_block (q := k) (v := 1) (one_mul k).symm hx (Nat.coprime_one_right z)
  exact last_gap h1 hk (rep_single_iff.mpr
    ⟨1, f (block 1 x z) k-z, by decide, rep_of_lt hx (by omega), by rw [mul_one]; omega⟩)

end GrossCrossings.Directional.FrobeniusScale
