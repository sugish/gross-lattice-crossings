import GrossCrossings.Directional.LensLogMove31

/-!
# A logarithmic descent for the iterated expansion

The two rules below separate the algebra of the expansion from its
arithmetic. A branch either vanishes above the cutoff or descends to
all surviving terms one level lower. The invariant controls every
branch independently of the length of the descent.
-/

namespace GrossCrossings.Directional.LensTree31

open LensLogMove31

/-- The terminal and recursive conditions on a family indexed by the
block level b, error exponent j and transfer exponent s, in that order. -/
structure Rules (p u L h C : ℕ) (Good : ℕ → ℕ → ℕ → Prop) : Prop where
  stop : ∀ b j s : ℕ, u ≤ b → b ≤ L → 0 < j → j < C → 1 ≤ s →
    h * L - 2 < (s * h - 1) + 2 * j → Good b j s
  step : ∀ b j s : ℕ, u < b → b ≤ L → 0 < j → j < C → 1 ≤ s →
    h * L - 2 < (s * h - 1) + h * (b - 1) →
    (∀ c : ℕ, c ≤ j → ∀ j' : ℕ, 0 < j' → j' < C → p * c ≤ j' →
      Good (b - 1) j' (s + j - c)) → Good b j s

variable {p a u L h C : ℕ} {Good : ℕ → ℕ → ℕ → Prop}

/-- Every branch satisfying the logarithmic invariant closes by level u. -/
theorem tree (hp : 3 ≤ p) (hu : 1 ≤ u) (hsize : (p - 1) * a + 1 ≤ p ^ u)
    (hL : L = a - u) (hh : h = 2 * (p - 1)) (hC : C = (p - 1) * L)
    (rules : Rules p u L h C Good)
    {b j s : ℕ} (hub : u ≤ b) (hbL : b ≤ L) (hj : 0 < j) (hjC : j < C)
    (hs : 1 ≤ s) (ha : a ≤ s + b + Nat.log p j) : Good b j s := by
  induction b generalizing j s with
  | zero => omega
  | succ b ih =>
    obtain ⟨hcut, hlast⟩ := log_bounds hp hsize hL hs hub hbL hj
      (by rw [← hC]; exact hjC) ha hh
    rcases eq_or_lt_of_le hub with hend | hmore
    · exact rules.stop _ _ _ hub hbL hj hjC hs (hlast hend.symm)
    · apply rules.step _ _ _ hmore hbL hj hjC hs hcut
      intro c hc j' hj' hj'C hpc
      have hnext := log_move hp hj hc hj' hpc (hu.trans hub) ha
      exact ih (by omega) (by omega) hj' hj'C (by omega) hnext

/-- At level L the initial exponent supplied by Kummer's carry estimate
is u − logₚ j. This is positive for every surviving j. -/
theorem top (hp : 3 ≤ p) (hu : 1 ≤ u) (hsize : (p - 1) * a + 1 ≤ p ^ u)
    (hL : L = a - u) (huL : u ≤ L) (hh : h = 2 * (p - 1)) (hC : C = (p - 1) * L)
    (rules : Rules p u L h C Good)
    {j : ℕ} (hj : 0 < j) (hjC : j < C) : Good L j (u - Nat.log p j) := by
  have hprod : (p - 1) * L ≤ (p - 1) * a := Nat.mul_le_mul_left _ (by omega)
  have hlog : Nat.log p j < u := Nat.log_lt_of_lt_pow hj.ne' (by omega)
  exact tree hp hu hsize hL hh hC rules huL le_rfl hj hjC (by omega) (by omega)

#print axioms tree
#print axioms top

end GrossCrossings.Directional.LensTree31
