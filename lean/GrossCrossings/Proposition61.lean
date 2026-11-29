import GrossCrossings.AmbientMaximal
import GrossCrossings.GrossShells
import GrossCrossings.Nonconjugacy
import GrossCrossings.RankFour

/-! Proposition 6.1, stated for actual subrings of a single rational quaternion algebra.
Both representation counts are taken intrinsically on the embedded Gross lattices. -/

namespace GrossCrossings.Proposition61

open Ambient GrossShells

def MinimumFifteen {p : ℤ} (O : Subring (AlgebraAt p)) : Prop :=
  (∃ q ∈ lattice O, (q * star q).re = 15) ∧
  (∀ q ∈ lattice O, q ≠ 0 → 15 ≤ (q * star q).re)

/-- Isometry is ruled out even for an arbitrary norm-preserving bijection. -/
def NormEquivalent {p : ℤ} (A B : Subring (AlgebraAt p)) : Prop :=
  ∃ e : lattice A ≃ lattice B, ∀ x : lattice A,
    ((x : AlgebraAt p) * star (x : AlgebraAt p)).re =
      ((e x : AlgebraAt p) * star (e x : AlgebraAt p)).re

/-- The two-sided first crossings and the order-theoretic conclusions. -/
structure ExactOrderPair {p : ℤ} (A B : Subring (AlgebraAt p)) (pos neg : ℤ) : Prop where
  maximal_left : AmbientMaximal.IsMaximalOrder A
  maximal_right : AmbientMaximal.IsMaximalOrder B
  discriminant_left : Ambient.HasReducedDiscriminant p A
  discriminant_right : Ambient.HasReducedDiscriminant p B
  minimum_left : MinimumFifteen A
  minimum_right : MinimumFifteen B
  indices : 0 < pos ∧ pos < neg ∧ neg < p
  crossings : ∀ flag : Bool, Family.ExactFirstCrossings
    (fun n => (count A flag n : ℤ) - (count B flag n : ℤ)) pos neg
  not_normEquivalent : ¬ NormEquivalent A B
  not_isomorphic : ¬ Nonempty (A ≃+* B)
  not_conjugate : ¬ ∃ g : (AlgebraAt p)ˣ, A.map (Orders.innerConjugation g).toRingHom = B

private theorem ordinary_count_eq {p : ℤ} {A B : Subring (AlgebraAt p)}
    (h : NormEquivalent A B) (n : ℤ) : count A false n = count B false n := by
  obtain ⟨e, he⟩ := h
  simpa [count] using OrderShells.shell_card_congr (lattice A) (lattice B)
    (fun q : AlgebraAt p => (q * star q).re) (fun q : AlgebraAt p => (q * star q).re)
    e he (n : ℚ)

private theorem assemble {p : ℕ} (hp : p.Prime) (hs : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) (f g : Family) (k pos neg : ℤ)
    (hf : f.p k = (p : ℤ)) (hg : g.p k = (p : ℤ))
    (hindices : 0 < pos ∧ pos < neg ∧ neg < (p : ℤ))
    (hc : ∀ flag, Family.ExactFirstCrossings (Family.difference f g k flag) pos neg)
    (hi : ¬ Nonempty (OrderShells.Model f k ≃+* OrderShells.Model g k)) :
    ExactOrderPair (familyOrder f k hf) (familyOrder g k hg) pos neg := by
  let A := familyOrder f k hf
  let B := familyOrder g k hg
  have hx (flag : Bool) : Family.ExactFirstCrossings
      (fun n => (count A flag n : ℤ) - (count B flag n : ℤ)) pos neg := by
    simp only [A, B, count_familyOrder]
    have he : (fun n => (f.repCount k flag n : ℤ) - (g.repCount k flag n : ℤ)) =
        Family.difference f g k flag := by funext n; rfl
    rw [he]
    exact hc flag
  have hab : ¬ Nonempty (A ≃+* B) := by
    rintro ⟨e⟩
    exact hi ⟨((familyOrderEquiv f k hf).trans e).trans (familyOrderEquiv g k hg).symm⟩
  refine ⟨AmbientMaximal.familyOrder_maximal hp hs hr f k hf,
    AmbientMaximal.familyOrder_maximal hp hs hr g k hg,
    familyOrder_reducedDiscriminant f k hf, familyOrder_reducedDiscriminant g k hg,
    minimum_familyOrder f k hf (by exact_mod_cast hs),
    minimum_familyOrder g k hg (by exact_mod_cast hs), hindices, hx, ?_, hab,
    Orders.not_conjugate_of_not_isomorphic hab⟩
  intro h
  have he := ordinary_count_eq h pos
  have hdiff : (count A false pos : ℤ) - (count B false pos : ℤ) = 2 := (hx false).1
  change count A false pos = count B false pos at he
  omega

/-- The row `p ≡ 14 mod 15`. -/
theorem residue14 (p : ℕ) (hp : p.Prime) (hs : 59 ≤ p) (hr : p % 15 = 14) :
    ∃ A B : Subring (AlgebraAt (p : ℤ)),
      ExactOrderPair A B ((4*(p : ℤ)+4)/15) ((4*(p : ℤ)+49)/15) := by
  let k := ((p : ℤ) + 1) / 15
  have hr' : (p : ℤ) % 15 = 14 := by exact_mod_cast hr
  have hf : Family.a14.p k = (p : ℤ) := by change 15*k-1 = _; dsimp [k]; omega
  have hg : Family.b14.p k = (p : ℤ) := hf
  refine ⟨_, _, assemble hp hs (Or.inr hr) .a14 .b14 k _ _ hf hg (by omega) ?_ ?_⟩
  · exact Family.first_crossings_at_residue14 p (by exact_mod_cast hs) hr'
  · apply Orders.no_isomorphism_mod14
    change 15 * k - 1 = (p : ℤ) at hf
    omega

/-- The row `p ≡ 11 mod 15`. -/
theorem residue11 (p : ℕ) (hp : p.Prime) (hs : 59 ≤ p) (hr : p % 15 = 11) :
    ∃ A B : Subring (AlgebraAt (p : ℤ)),
      ExactOrderPair A B ((4*(p : ℤ)+1)/15) ((4*(p : ℤ)+16)/15) := by
  let k := ((p : ℤ) + 4) / 15
  have hr' : (p : ℤ) % 15 = 11 := by exact_mod_cast hr
  have hf : Family.a11.p k = (p : ℤ) := by change 15*k-4 = _; dsimp [k]; omega
  have hg : Family.b11.p k = (p : ℤ) := hf
  refine ⟨_, _, assemble hp hs (Or.inl hr) .a11 .b11 k _ _ hf hg (by omega) ?_ ?_⟩
  · exact Family.first_crossings_at_residue11 p (by exact_mod_cast hs) hr'
  · apply Orders.no_isomorphism_mod11
    change 15 * k - 4 = (p : ℤ) at hf
    omega

/-- Proposition 6.1 for all primes in either of the two progressions. -/
theorem proposition_6_1 (p : ℕ) (hp : p.Prime) (hs : 59 ≤ p)
    (hr : p % 15 = 14 ∨ p % 15 = 11) :
    ∃ A B : Subring (AlgebraAt (p : ℤ)), ExactOrderPair A B
      (if p % 15 = 14 then (4*(p : ℤ)+4)/15 else (4*(p : ℤ)+1)/15)
      (if p % 15 = 14 then (4*(p : ℤ)+49)/15 else (4*(p : ℤ)+16)/15) := by
  rcases hr with h | h
  · simpa only [if_pos h] using residue14 p hp hs h
  · simpa only [if_neg (show p % 15 ≠ 14 by omega)] using residue11 p hp hs h

end GrossCrossings.Proposition61
