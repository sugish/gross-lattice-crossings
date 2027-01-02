import Mathlib.Data.Nat.Choose.Basic

/-! # Count an ordered pair of subsets by either marginal

Choose the intersection first, then two disjoint remainders. The
disjoint count includes the case when the union would be too large.
-/

namespace GrossCrossings.Directional.LensStop53

theorem disjoint_count (s u v : ℕ) :
    s.choose u * (s-u).choose v = s.choose v * (s-v).choose u := by
  have h₁ := Nat.choose_mul (n := s) (Nat.le_add_right u v)
  have h₂ := Nat.choose_mul (n := s) (Nat.le_add_left v u)
  rw [Nat.choose_symm_of_eq_add (show u+v = u+v by rfl), Nat.add_sub_cancel_left] at h₁
  rw [Nat.add_sub_cancel] at h₂
  exact h₁.symm.trans h₂

/-- The intersection has size j. No bound on either marginal in
terms of s is needed since the corresponding binomial is already zero. -/
theorem triple {s r a j : ℕ} (hr : j ≤ r) (ha : j ≤ a) :
    s.choose r * r.choose j * (s-r).choose (a-j) =
      s.choose a * a.choose j * (s-a).choose (r-j) := by
  have h := disjoint_count (s-j) (r-j) (a-j)
  rw [show s-j-(r-j) = s-r by omega, show s-j-(a-j) = s-a by omega] at h
  rw [Nat.choose_mul (n := s) hr,Nat.choose_mul (n := s) ha,
    Nat.mul_assoc, Nat.mul_assoc (s.choose j), h]

#print axioms disjoint_count
#print axioms triple

end GrossCrossings.Directional.LensStop53
