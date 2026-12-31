import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Lucas

/-!
# A multiple with no carries in its double

Two of the first `R+1` geometric sums have the same residue modulo `R`.
Their difference has just one block of base-`p` digits equal to one.
Lucas's theorem computes the central binomial coefficient modulo `p`
even when `R` is divisible by `p`.
-/

namespace GrossCrossings.Directional.LensMultiple34

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + p * geom p n

private theorem geom_add (p i k : ℕ) :
    geom p (i + k) = geom p i + p ^ i * geom p k := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [Nat.succ_add, geom, ih, Nat.mul_add, geom, Nat.pow_succ',
      Nat.mul_assoc, Nat.add_assoc]

private theorem geom_choose {p : ℕ} (hp : p.Prime) (h3 : 2 < p) (k : ℕ) :
    Nat.ModEq p ((2 * geom p k).choose (geom p k)) (2 ^ k) := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp [geom, Nat.ModEq]
  | succ k ih =>
    rw [geom, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm 2 p (geom p k)]
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt hp.one_lt, Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt h3, Nat.div_eq_of_lt hp.one_lt, Nat.zero_add, Nat.zero_add,
      Nat.choose_one_right, Nat.pow_succ']
    exact ih.mul_left 2

/-- The modulus `R` may be any positive integer. -/
theorem exists_multiple {p : ℕ} (hp : p.Prime) (ho : Odd p) (R : ℕ) (hr : 0 < R) :
    ∃ q : ℕ, 0 < q ∧ R ∣ q ∧ ¬p ∣ (2 * q).choose q := by
  let : Fact p.Prime := ⟨hp⟩
  let f : Fin (R + 1) → Fin R := fun t => ⟨geom p t.val % R, Nat.mod_lt _ hr⟩
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he : Nat.ModEq R (geom p x.val) (geom p y.val) := congrArg Fin.val hxy
  obtain ⟨i, j, hij, hmod⟩ : ∃ i j : ℕ, i < j ∧ Nat.ModEq R (geom p j) (geom p i) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x.val, y.val, h, he.symm⟩
    · exact ⟨y.val, x.val, h, he⟩
  let k := j - i
  have hk : 0 < k := Nat.sub_pos_of_lt hij
  have hg : 0 < geom p k := by
    revert hk
    cases k with
    | zero => omega
    | succ k => rw [geom]; omega
  refine ⟨p ^ i * geom p k, Nat.mul_pos (Nat.pow_pos hp.pos) hg, ?_, ?_⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' (geom p i)
    rw [← geom_add, show i + k = j by unfold k; omega, Nat.add_zero]
    exact hmod
  · have h3 : 2 < p := by
      have := hp.two_le
      obtain ⟨t, ht⟩ := ho
      omega
    rw [Nat.mul_left_comm 2 (p ^ i)]
    have hval := (Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := p) (k := i) (a := 2 * geom p k) (b := geom p k)).trans (geom_choose hp h3 k)
    intro hd
    exact h3.not_ge (Nat.le_of_dvd (by decide : 0 < 2)
      (hp.dvd_of_dvd_pow ((hval.dvd_iff dvd_rfl).mp hd)))

#print axioms exists_multiple

end GrossCrossings.Directional.LensMultiple34
