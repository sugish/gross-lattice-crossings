import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Isolating one short axis by reciprocity

The congruences below are written out so the arithmetic argument can be
checked independently of the existence of primes in the progression.
The final section derives the local obstruction from a nonscalar element
in an algebra over the p-adic field without zero divisors.
-/

namespace GrossCrossings.Directional

private theorem symbol_of_residue {q : ℕ} [Fact q.Prime] (n r : ℕ) (h : n % q = r) :
    legendreSym q n = legendreSym q r := by
  unfold legendreSym
  rw [Int.cast_natCast, Int.cast_natCast, ← h, ZMod.natCast_mod]

private theorem other_prime {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (h8 : p % 8 = 1) (hc : q ≠ 2 → p % q = 1) :
    legendreSym p q = 1 := by
  by_cases hq2 : q = 2
  · subst q
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, legendreSym.at_two (by omega),
      ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p % 2 ≠ 0 by omega, h8]
  · let : Fact q.Prime := ⟨hq⟩
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (show p % 4 = 1 by omega) hq2,
      symbol_of_residue p 1 (hc hq2)]
    exact legendreSym.at_one q

/-- All positive d < 2D except D have (-d/p) = 1. -/
theorem symbol_off_axis {D p : ℕ} [Fact p.Prime]
    (h8 : p % 8 = 1)
    (hc : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≤ 2*D → q ≠ D → p % q = 1)
    {d : ℕ} (hd : 0 < d) (hsmall : d < 2*D) (hne : d ≠ D) :
    legendreSym p (-(d : ℤ)) = 1 := by
  have hD : ¬D ∣ d := by
    rintro ⟨a, ha⟩
    have h2 : a < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_right D h
      rw [Nat.mul_comm D] at ha
      omega
    rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> simp_all
  have aux : ∀ n : ℕ, n ∣ d → legendreSym p n = 1 := by
    apply induction_on_primes
    · rintro ⟨a, ha⟩
      rw [zero_mul] at ha
      exact False.elim (hd.ne' ha)
    · exact fun _ => legendreSym.at_one p
    · intro q n hq ih hn
      have hqd := dvd_trans (dvd_mul_right q n) hn
      have hqp : legendreSym p q = 1 := by
        apply other_prime hq h8
        exact fun hq2 => hc q hq hq2 ((Nat.le_of_dvd hd hqd).trans hsmall.le)
          (by rintro rfl; contradiction)
      rw [Int.natCast_mul, legendreSym.mul, hqp, one_mul]
      exact ih (dvd_trans (dvd_mul_left n q) hn)
  rw [legendreSym.at_neg (by omega), ZMod.χ₄_nat_one_mod_four (show p % 4 = 1 by omega),
    one_mul, aux d (dvd_refl _)]

/-- Hence a positive short norm passing the local obstruction is exactly D. -/
theorem isolate_axis {D p : ℕ} [Fact p.Prime]
    (h8 : p % 8 = 1)
    (hc : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≤ 2*D → q ≠ D → p % q = 1)
    {d : ℕ} (hd : 0 < d) (hsmall : d < 2*D)
    (hloc : legendreSym p (-(d : ℤ)) ≠ 1) : d = D := by
  by_contra hne
  exact hloc (symbol_off_axis h8 hc hd hsmall hne)

/-- At D the residue -6 makes the sign negative, since 6 is a square
modulo every prime congruent to 23 modulo 24. -/
theorem symbol_at_axis {D p : ℕ} [Fact D.Prime] [Fact p.Prime]
    (hD : D % 24 = 23) (h8 : p % 8 = 1) (hp : (p + 6) % D = 0) :
    legendreSym p (-(D : ℤ)) = -1 := by
  have hpD : legendreSym D p = legendreSym D (-6) := by
    have hz := (ZMod.natCast_eq_zero_iff (p+6) D).mpr (Nat.dvd_of_mod_eq_zero hp)
    push_cast at hz
    unfold legendreSym
    push_cast
    rw [eq_neg_of_add_eq_zero_left hz]
  have h3 : legendreSym D (3 : ℕ) = 1 := by
    rw [legendreSym.quadratic_reciprocity_three_mod_four (show 3 % 4 = 3 by decide)
      (show D % 4 = 3 by omega), symbol_of_residue D 2 (show D % 3 = 2 by omega)]
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, legendreSym.at_two (by decide)]
    decide
  have h2 : legendreSym D 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show D % 2 ≠ 0 by omega, show D % 8 = 7 by omega]
  have h4 : p % 4 = 1 := by omega
  rw [legendreSym.at_neg (by omega), ZMod.χ₄_nat_one_mod_four h4, one_mul,
    ← legendreSym.quadratic_reciprocity_one_mod_four h4 (show D ≠ 2 by omega),
    hpD, legendreSym.at_neg (by omega), ZMod.χ₄_nat_three_mod_four (show D % 4 = 3 by omega),
    show (6 : ℤ) = 2 * ((3 : ℕ) : ℤ) by rfl, legendreSym.mul, h2, h3, one_mul, mul_one]

section LocalObstruction

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem small_iff (z : ℤ_[p]) :
    ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

/-- The square root of a nonzero square modulo an odd prime lifts. -/
private theorem lift_unit_square (hp : 2 < p) (a : ℤ) (ha : (a : ZMod p) ≠ 0)
    (hs : IsSquare (a : ZMod p)) : ∃ t : ℚ_[p], t^2 = (a : ℚ_[p]) := by
  obtain ⟨x,hx⟩ := hs
  have hx0 : x ≠ 0 := by
    intro h
    exact ha (by simpa [h] using hx)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  let z : ℤ_[p] := x.val
  have hz : PadicInt.toZMod z = x := by simp [z]
  let F : Polynomial ℤ_[p] := X^2 - C (a : ℤ_[p])
  have heval (t : ℤ_[p]) : F.aeval t = t^2 - (a : ℤ_[p]) := by simp [F]
  have hder : F.derivative.aeval z = 2*z := by simp [F, derivative_pow]
  have hsmall : ‖F.aeval z‖ < 1 := by
    apply (small_iff _).2
    rw [heval]
    simp [hz, hx, sq]
  have hunit : ‖F.derivative.aeval z‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! hn
    have hh := (small_iff _).1 hn
    rw [hder] at hh
    exact (mul_ne_zero h2 hx0) (by simpa only [map_mul, map_ofNat, hz] using hh)
  have hH : ‖F.aeval z‖ < ‖F.derivative.aeval z‖^2 := by rwa [hunit, one_pow]
  obtain ⟨t, ht, _⟩ := hensels_lemma hH
  have ht' : t^2 = (a : ℤ_[p]) := sub_eq_zero.mp ((heval t).symm.trans ht)
  refine ⟨PadicInt.Coe.ringHom t, ?_⟩
  simpa only [map_pow, map_intCast] using congrArg (PadicInt.Coe.ringHom (p := p)) ht'

variable {A : Type*} [Ring A] [NoZeroDivisors A] [Algebra ℚ_[p] A]

/-- The local division obstruction. A nonscalar element squaring to -d
precludes a scalar root. No classification of quaternion algebras is needed. -/
theorem local_obstruction (hp : 2 < p) {d : ℕ} (hd : 0 < d) (hdp : d < p)
    (v : A) (hv : v^2 = -(d : A))
    (hns : ∀ t : ℚ_[p], v ≠ algebraMap ℚ_[p] A t) :
    legendreSym p (-(d : ℤ)) ≠ 1 := by
  intro he
  have hd0 : (↑(-(d : ℤ)) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd hdp
  obtain ⟨t,ht⟩ := lift_unit_square hp _ hd0 ((legendreSym.eq_one_iff p hd0).mp he)
  let r := algebraMap ℚ_[p] A t
  have hr : r^2 = -(d : A) := by
    unfold r
    rw [← map_pow, ht, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
  have hcomm : v*r = r*v := (Algebra.commutes t v).symm
  have hprod : (v-r)*(v+r) = 0 := by
    rw [sub_mul, mul_add, mul_add, hcomm, ← sq v, ← sq r, hv, hr, add_comm (r*v), sub_self]
  rcases mul_eq_zero.mp hprod with h | h
  · exact hns t (sub_eq_zero.mp h)
  · exact hns (-t) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)

/-- An application of the sieve directly to represented norms. -/
theorem represented_axis {D d : ℕ} (hp : 2*D < p)
    (h8 : p % 8 = 1)
    (hc : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≤ 2*D → q ≠ D → p % q = 1)
    (hd : 0 < d) (hsmall : d < 2*D)
    (v : A) (hv : v^2 = -(d : A))
    (hns : ∀ t : ℚ_[p], v ≠ algebraMap ℚ_[p] A t) :
    d = D :=
  isolate_axis h8 hc hd hsmall (local_obstruction (by omega) hd (by omega) v hv hns)

/-- For a pure nonzero vector it suffices to know a linear trace
functional whose value on 1 is nonzero. -/
theorem pure_axis {D d : ℕ} (hp : 2*D < p)
    (h8 : p % 8 = 1)
    (hc : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≤ 2*D → q ≠ D → p % q = 1)
    (hd : 0 < d) (hsmall : d < 2*D)
    (v : A) (hv : v^2 = -(d : A)) (hv0 : v ≠ 0)
    (tr : A →ₗ[ℚ_[p]] ℚ_[p]) (htr : tr 1 ≠ 0) (hpure : tr v = 0) :
    d = D := by
  apply represented_axis hp h8 hc hd hsmall v hv
  intro t ht
  rw [ht, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at hpure
  have ht0 := (mul_eq_zero.mp hpure).resolve_right htr
  exact hv0 (by rw [ht, ht0, map_zero])

end LocalObstruction

end GrossCrossings.Directional
