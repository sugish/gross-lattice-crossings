import GrossCrossings.Directional.LensPolyBase56

/-! # The mixed polynomial equation below degree Q -/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial

/-- Below degree Q the pure x term survives both truncations.
Its coefficient is one on the right and divisible by p on the left. -/
theorem below {p Q k : ℕ} (hp : p.Prime) (hk : k < Q) (F G : Polynomial ℤ) :
    ¬Agrees Q k (C (p : ℤ) * (X*F+G)) ((X+1)^k) := by
  intro h
  have he := h k hk (by omega) le_rfl
  rw [coeff_C_mul, coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one] at he
  have hd : (p : ℤ) ∣ (1 : ℤ) := ⟨_, he.symm⟩
  exact hp.not_dvd_one (by exact_mod_cast hd)

#print axioms below

end GrossCrossings.Directional.LensPoly56
