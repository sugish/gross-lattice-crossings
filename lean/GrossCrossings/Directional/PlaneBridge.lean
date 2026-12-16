import GrossCrossings.Directional.PlaneCoset
import GrossCrossings.Directional.PlaneLocal
import GrossCrossings.Directional.PlaneLog
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From a small prime in a coset to the supply of planes

Only the local and finite-group implications are used to pass from a
small coset representative to a plane. The analytic input at the end
is isolated as a proposition, with the same statement as the Lean
formalization of Lamzouri--Li--Soundararajan, Theorem 1.4.
-/

open Real Filter

namespace GrossCrossings.Directional

/-- For q congruent to 23 modulo 24, the two reciprocity signs give
(p/q) = (-q/p) and (-6/q) = -1. -/
theorem plane_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : 3 < p)
    (hq : q % 24 = 23) (hs : legendreSym p (-(q:ℤ)) = -1) :
    legendreSym q (-6 * (p:ℤ)) = 1 := by
  have hp' : p ≠ 2 := by omega
  have hq' : q ≠ 2 := by omega
  have h4 : q % 4 = 3 := by omega
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out (p := p.Prime))).mpr hp'
  have hr : legendreSym q p = -1 := by
    rw [legendreSym.at_neg hp', ZMod.χ₄_eq_neg_one_pow hodd] at hs
    rw [legendreSym.quadratic_reciprocity' hp' hq', mul_comm (p/2), pow_mul,
      ZMod.neg_one_pow_div_two_of_three_mod_four h4]
    exact hs
  have h2 : legendreSym q (-2) = -1 := by
    rw [legendreSym.at_neg_two hq', ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [show q % 8 = 7 by omega]
    omega
  have h3 : legendreSym q 3 = 1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (by decide) h4
    rw [legendreSym.mod 3 (q:ℤ), show (q:ℤ) % (3:ℕ) = 2 by omega,
      legendreSym.at_two (p := 3) (by decide),ZMod.χ₈_nat_eq_if_mod_eight] at h
    norm_num at h
    exact h
  rw [legendreSym.mul, show (-6:ℤ) = -2*3 by decide, legendreSym.mul, h2, h3, hr]
  norm_num

/-- One coset suffices. Every small prime in this same coset supplies
a plane, without any analytic assumption. -/
theorem one_coset_for_planes {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∃ (H : Subgroup (ZMod (216*p))ˣ) (a : (ZMod (216*p))ˣ), H.index = 144 ∧
      ∀ (q : ℕ), q.Prime → ∀ hq : q.Coprime (216*p),
        a⁻¹ * ZMod.unitOfCoprime q hq ∈ H → q^2 ≤ 24*p → PlaneSupply p := by
  obtain ⟨H,a,hi,ha⟩ := plane_coset hp
  refine ⟨H,a,hi,?_⟩
  intro q hq hcop hm hs
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hr,hn⟩ := ha q hcop hm
  have h24 : q % 24 = 23 := by omega
  exact planeSupply_of_legendre (by omega) h24 hs (plane_reciprocity hp h24 hn)

/-- Localize the general small-prime assertion at modulus 216p and index 144. -/
theorem planeSupply_of_coset {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hsmall : ∀ H : Subgroup (ZMod (216*p))ˣ, H.index = 144 →
      ∀ a : (ZMod (216*p))ˣ, ∃ q : ℕ, q.Prime ∧ ∃ hq : q.Coprime (216*p),
        a⁻¹ * ZMod.unitOfCoprime q hq ∈ H ∧ q^2 ≤ 24*p) :
    PlaneSupply p := by
  obtain ⟨H,a,hi,ha⟩ := one_coset_for_planes hp
  obtain ⟨q,hq,hcop,hm,hs⟩ := hsmall H hi a
  exact ha q hq hcop hm hs

/-- External input used only as a hypothesis. See
https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Statement.lean#L58-L63
for the statement of `LLS.LeastPrimeInCoset`. -/
def LeastPrimeInCoset : Prop :=
  ∀ q : ℕ, 20000 ≤ q → ∀ H : Subgroup (ZMod q)ˣ, 1 < H.index → ∀ a : (ZMod q)ˣ,
    ∃ p : ℕ, p.Prime ∧ ∃ hp : p.Coprime q, a⁻¹ * ZMod.unitOfCoprime p hp ∈ H ∧
      ((p : ℝ) ≤ 10 ^ 9 ∨
        (p : ℝ) ≤ ((H.index - 1 : ℝ) * log q + 3 * (H.index + 1 : ℝ)
          + 5 / 2 * log (log q) ^ 2) ^ 2)

/-- The numeric bound is separated from the arithmetic implication. -/
theorem planeSupply_of_LLS (hleast : LeastPrimeInCoset)
    {p : ℕ} [Fact p.Prime] (hp : 20000 ≤ 216*p)
    (hbound : ∀ q : ℕ, ((q : ℝ) ≤ 10 ^ 9 ∨
      (q : ℝ) ≤ (((144:ℝ) - 1) * log (↑(216*p) : ℝ) + 3 * ((144:ℝ) + 1)
        + 5 / 2 * log (log (↑(216*p) : ℝ)) ^ 2) ^ 2) → q^2 ≤ 24*p) :
    PlaneSupply p := by
  apply planeSupply_of_coset (by omega : 3 < p)
  intro H hi a
  obtain ⟨q,hq,hcop,hm,hb⟩ := hleast (216*p) hp H (by omega) a
  rw [hi] at hb
  exact ⟨q,hq,hcop,hm,hbound q (by simpa only [Nat.cast_ofNat] using hb)⟩

/-- Explicit range conditional on the displayed small-prime input. -/
theorem planeSupply_of_LLS_of_size (hleast : LeastPrimeInCoset)
    {p : ℕ} (hp : p.Prime) (hs : 10^18 ≤ 24*p) : PlaneSupply p := by
  have : Fact p.Prime := ⟨hp⟩
  exact planeSupply_of_LLS hleast (by omega) (plane_log_of_size hs)

theorem planeSupply_eventually_of_LLS (hleast : LeastPrimeInCoset) :
    ∀ᶠ p : ℕ in atTop, p.Prime → PlaneSupply p := by
  filter_upwards [eventually_ge_atTop (10^18 : ℕ)] with p hp
  exact fun h => planeSupply_of_LLS_of_size hleast h (by omega)

end GrossCrossings.Directional
