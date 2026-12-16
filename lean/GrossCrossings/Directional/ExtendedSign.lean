import GrossCrossings.Directional.PlaneSign

/-! At index four, both glue coordinates being even must be excluded.
At index five, the square and product congruences suffice. -/

namespace GrossCrossings.Directional

set_option maxHeartbeats 4000000 in
private theorem glue_sign (k : ℤ) (hk : 4 ≤ k ∧ k ≤ 5) :
    ∀ x z : Fin (2*k).toNat,
      (z.val : ℤ)^2 ≡ (x.val : ℤ)^2 [ZMOD 4*k] →
    ∀ y w : Fin (2*k).toNat,
      (w.val : ℤ)^2 ≡ (y.val : ℤ)^2 [ZMOD 4*k] →
      (z.val : ℤ)*w.val ≡ (x.val : ℤ)*y.val [ZMOD 2*k] →
      (k = 4 → ¬(2 ∣ (x.val : ℤ) ∧ 2 ∣ (y.val : ℤ))) →
      ((x.val : ℤ) ≡ z.val [ZMOD 2*k] ∧ (y.val : ℤ) ≡ w.val [ZMOD 2*k]) ∨
      (-(x.val : ℤ) ≡ z.val [ZMOD 2*k] ∧ -(y.val : ℤ) ≡ w.val [ZMOD 2*k]) := by
  rcases show k = 4 ∨ k = 5 by omega with rfl | rfl <;> decide +kernel

theorem extended_sign {k x y z w : ℤ} (hk : 4 ≤ k ∧ k ≤ 5)
    (hodd : k = 4 → ¬(2 ∣ x ∧ 2 ∣ y))
    (hx : 4*k ∣ x^2-z^2) (hy : 4*k ∣ y^2-w^2) (hxy : 2*k ∣ x*y-z*w) :
    (2*k ∣ z-x ∧ 2*k ∣ w-y) ∨ (2*k ∣ z+x ∧ 2*k ∣ w+y) := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨X, ax⟩ := residue k x hk'
  obtain ⟨Y, ay⟩ := residue k y hk'
  obtain ⟨Z, az⟩ := residue k z hk'
  obtain ⟨W, aw⟩ := residue k w hk'
  have hd : (2:ℤ) ∣ 2*k := dvd_mul_right 2 k
  have ho : k = 4 → ¬(2 ∣ (X.val : ℤ) ∧ 2 ∣ (Y.val : ℤ)) := fun h e =>
    hodd h ⟨(ax.of_dvd hd).dvd_iff.mpr e.1, (ay.of_dvd hd).dvd_iff.mpr e.2⟩
  rw [← Int.modEq_iff_dvd] at hx hy hxy
  rcases glue_sign k hk X Z ((lift_square az).symm.trans (hx.trans (lift_square ax)))
    Y W ((lift_square aw).symm.trans (hy.trans (lift_square ay)))
    ((az.mul aw).symm.trans (hxy.trans (ax.mul ay))) ho with ⟨h, g⟩ | ⟨h, g⟩
  · exact Or.inl ⟨(ax.trans (h.trans az.symm)).dvd, (ay.trans (g.trans aw.symm)).dvd⟩
  · right
    simpa only [sub_neg_eq_add] using
      And.intro (ax.neg.trans (h.trans az.symm)).dvd (ay.neg.trans (g.trans aw.symm)).dvd

end GrossCrossings.Directional
