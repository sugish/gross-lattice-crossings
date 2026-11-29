import GrossCrossings.LocalSymbols
import Mathlib.Data.Nat.Factorization.Basic

/-! Arithmetic evaluation of the local Hilbert-symbol formulas for (-15,-p).

The formulas on nonzero integral arguments are the usual odd and dyadic
formulas (Voight, *Quaternion Algebras*, §12.4). The conclusion concerns
their values. Identifying the value +1 with a split quaternion algebra
over the corresponding completion uses the classical local theorem.
-/

namespace GrossCrossings.Ramification

/-- The arithmetic formula for the Hilbert symbol at a finite prime.
For nonzero a and b, α and β are valuations and u and v are the unit parts. -/
def finiteFormula (q : ℕ) [Fact q.Prime] (a b : ℤ) : ℤ :=
  let α := a.natAbs.factorization q
  let β := b.natAbs.factorization q
  let u := a / (q : ℤ)^α
  let v := b / (q : ℤ)^β
  if q = 2 then
    let e := ((u-1)/2)*((v-1)/2) + (α : ℤ)*((v^2-1)/8) + (β : ℤ)*((u^2-1)/8)
    if e % 2 = 0 then 1 else -1
  else
    (-1 : ℤ)^(α*β*((q-1)/2)) * (legendreSym q u)^β * (legendreSym q v)^α

/-- The sign formula for a real place on nonzero integer arguments. -/
def realFormula (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

private theorem val15 (q : ℕ) :
    (15 : ℕ).factorization q = (if q = 3 then 1 else 0) + (if q = 5 then 1 else 0) := by
  rw [show (15 : ℕ) = 3*5 by decide, Nat.factorization_mul (by decide) (by decide),
    Nat.prime_three.factorization, (show Nat.Prime 5 by decide).factorization]
  simp [Finsupp.single_apply, eq_comm]

private theorem valprime {q p : ℕ} (hp : p.Prime) :
    p.factorization q = if q = p then 1 else 0 := by
  simp [hp.factorization, Finsupp.single_apply, eq_comm]

/-- All finite prime places, including 2. -/
theorem finite_places {p : ℕ} [Fact p.Prime] (hp : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) (q : ℕ) [Fact q.Prime] :
    finiteFormula q (-15) (-(p : ℤ)) = if q = p then -1 else 1 := by
  have hprime : p.Prime := Fact.out
  unfold finiteFormula
  dsimp only
  rw [show (-15 : ℤ).natAbs = 15 by decide, Int.natAbs_neg, Int.natAbs_natCast,
    val15, valprime hprime]
  by_cases h2 : q = 2
  · subst q
    have h2p : 2 ≠ p := by omega
    simp [h2p]
    omega
  by_cases h3 : q = 3
  · subst q
    have h3p : 3 ≠ p := by omega
    simpa [h3p] using LocalSymbols.at_three hr
  by_cases h5 : q = 5
  · subst q
    have h5p : 5 ≠ p := by omega
    simpa [h5p] using LocalSymbols.at_five hr
  by_cases hqp : q = p
  · subst q
    simpa [h2,h3,h5] using LocalSymbols.at_characteristic hp hr
  · simp [h2,h3,h5,hqp]

/-- The infinite place always has negative sign in these families. -/
theorem infinite_place {p : ℕ} (hp : 0 < p) : realFormula (-15) (-(p : ℤ)) = -1 := by
  simp [realFormula, hp]

end GrossCrossings.Ramification
