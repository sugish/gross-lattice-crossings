import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! The two glue coordinates in an even ternary completion have a common sign.
The square residues modulo 4k depend only on the coordinates modulo 2k. -/

namespace GrossCrossings.Directional

theorem residue (k a : ℤ) (hk : 1 ≤ k) :
    ∃ r : Fin (2*k).toNat, a ≡ (r.val : ℤ) [ZMOD 2*k] := by
  have hp : 0 < 2*k := by omega
  have h0 := Int.emod_nonneg a hp.ne'
  have h1 := Int.emod_lt_of_pos a hp
  refine ⟨⟨(a % (2*k)).toNat, by omega⟩, ?_⟩
  change a % (2*k) = ((a % (2*k)).toNat : ℤ) % (2*k)
  rw [Int.toNat_of_nonneg h0, Int.emod_emod]

theorem lift_square {k a b : ℤ} (h : a ≡ b [ZMOD 2*k]) :
    a^2 ≡ b^2 [ZMOD 4*k] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨t, ht⟩ := h
  rw [show b = a + 2*k*t by omega]
  exact ⟨t*(a+k*t), by ring⟩

set_option maxHeartbeats 2000000 in
private theorem small_sign (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 3) :
    ∀ x y z w : Fin (2*k).toNat,
      (z.val : ℤ)^2 ≡ (x.val : ℤ)^2 [ZMOD 4*k] →
      (w.val : ℤ)^2 ≡ (y.val : ℤ)^2 [ZMOD 4*k] →
      (z.val : ℤ)*w.val ≡ (x.val : ℤ)*y.val [ZMOD 2*k] →
      ((x.val : ℤ) ≡ z.val [ZMOD 2*k] ∧ (y.val : ℤ) ≡ w.val [ZMOD 2*k]) ∨
      (-(x.val : ℤ) ≡ z.val [ZMOD 2*k] ∧ -(y.val : ℤ) ≡ w.val [ZMOD 2*k]) := by
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl <;> decide +kernel

theorem plane_sign {k x y z w : ℤ} (hk : 1 ≤ k ∧ k ≤ 3)
    (hx : 4*k ∣ x^2-z^2) (hy : 4*k ∣ y^2-w^2) (hxy : 2*k ∣ x*y-z*w) :
    (2*k ∣ z-x ∧ 2*k ∣ w-y) ∨ (2*k ∣ z+x ∧ 2*k ∣ w+y) := by
  obtain ⟨X, ax⟩ := residue k x hk.1
  obtain ⟨Y, ay⟩ := residue k y hk.1
  obtain ⟨Z, az⟩ := residue k z hk.1
  obtain ⟨W, aw⟩ := residue k w hk.1
  rw [← Int.modEq_iff_dvd] at hx hy hxy
  rcases small_sign k hk X Y Z W
    ((lift_square az).symm.trans (hx.trans (lift_square ax)))
    ((lift_square aw).symm.trans (hy.trans (lift_square ay)))
    ((az.mul aw).symm.trans (hxy.trans (ax.mul ay))) with ⟨h, g⟩ | ⟨h, g⟩
  · exact Or.inl ⟨Int.modEq_iff_dvd.mp (ax.trans (h.trans az.symm)),
                  Int.modEq_iff_dvd.mp (ay.trans (g.trans aw.symm))⟩
  · right
    simpa only [sub_neg_eq_add] using
      And.intro (Int.modEq_iff_dvd.mp (ax.neg.trans (h.trans az.symm)))
                (Int.modEq_iff_dvd.mp (ay.neg.trans (g.trans aw.symm)))

end GrossCrossings.Directional
