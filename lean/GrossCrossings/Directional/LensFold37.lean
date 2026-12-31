import GrossCrossings.Directional.LensBorsuk37
import GrossCrossings.Directional.LensCut37

/-! Folding a symmetric additive expression using the prime-power carry bound. -/

namespace GrossCrossings.Directional.LensFold37

open List (replicate)

variable {A B : Type*} [AddCommGroup A] [AddCommMonoid B] {p w d : ℕ}

/-- Only positive multipliers are needed, so additivity suffices even when
the target has no cancellation law. -/
private theorem smul_first (Ψ : List A → B)
    (add : ∀ x y xs, Ψ ((x + y) :: xs) = Ψ (x :: xs) + Ψ (y :: xs))
    (x : A) (xs : List A) (m : ℕ) (hm : 1 ≤ m) :
    Ψ ((m • x) :: xs) = m • Ψ (x :: xs) := by
  induction m, hm using Nat.le_induction with
  | base => rw [one_smul, one_smul]
  | succ i _ ih => rw [succ_nsmul, add, ih, succ_nsmul]

/-- For an interior term with j errors the second binomial coefficient supplies
a factor p^(w+1-j), sufficient to annihilate the term via its first X. -/
theorem fold_zero (Ψ : List A → B)
    (sym : ∀ l l' : List A, l.Perm l' → Ψ l = Ψ l')
    (add : ∀ x y xs, Ψ ((x + y) :: xs) = Ψ (x :: xs) + Ψ (y :: xs))
    (hp : p.Prime) (hw : w ≤ d) (X Y E : A)
    (hcut : ∀ k l j : ℕ, k + l + j = 2 * p^d - 1 → (p^d ≤ k ∨ p^d ≤ l ∨ w < j) →
      Ψ (replicate k X ++ replicate l Y ++ replicate j E) = 0)
    (hkill : ∀ k l j s : ℕ, k + l + j = 2 * p^d - 1 → 0 < k → w < s + j →
      Ψ (((p^s : ℕ) • X) :: (replicate (k-1) X ++ replicate l Y ++ replicate j E)) = 0) :
    Ψ (replicate (2 * p^d - 1) (X + Y + E)) = 0 := by
  rw [← List.append_nil (replicate (2 * p^d - 1) (X + Y + E))]
  apply LensBorsuk37.expand_zero Ψ sym add
  intro j k l h
  rw [List.append_nil]
  by_cases hcase : p^d ≤ k ∨ p^d ≤ l ∨ w < j
  · rw [hcut k l j h hcase, smul_zero]
  have hQ : d < p^d := Nat.lt_pow_self hp.one_lt
  obtain ⟨hk, z, hz⟩ := LensCut37.carry (j := j) (k := k) (l := l) hp hw
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsupp : (p ^ (w+1-j) : ℕ) • Ψ (replicate k X ++ replicate l Y ++ replicate j E) = 0 := by
    have hz0 := hkill k l j (w+1-j) h hk (by omega)
    rw [smul_first Ψ add X _ _ (Nat.pow_pos hp.pos)] at hz0
    have he : replicate k X = X :: replicate (k-1) X := by
      cases k with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    rw [he, List.cons_append, List.cons_append]
    exact hz0
  rw [show 2 * p^d - 1 - j = k + l by omega, hz, Nat.mul_comm (p^(w+1-j)) z,
    mul_smul, mul_smul, hsupp, smul_zero, smul_zero]

#print axioms fold_zero

end GrossCrossings.Directional.LensFold37
