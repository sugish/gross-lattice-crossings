import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import GrossCrossings.LocalSymbols
import GrossCrossings.FiniteConic

/-! Smooth points on the diagonal conic lift from the residue field to the
local field, including at the odd primes dividing 15. -/

namespace GrossCrossings.OddLocalSolubility

open Polynomial

variable {q : ℕ} [Fact q.Prime]

private theorem small_iff (z : ℤ_[q]) :
    ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private theorem lift_first (a b : ℤ) (x y : ZMod q)
    (h : (a : ZMod q)*x^2+(b : ZMod q)*y^2=1)
    (hder : (2 : ZMod q)*a*x ≠ 0) :
    ∃ X Y : ℚ_[q], (a : ℚ_[q])*X^2+(b : ℚ_[q])*Y^2=1 := by
  let X₀ : ℤ_[q] := x.val
  let Y₀ : ℤ_[q] := y.val
  have hx : PadicInt.toZMod X₀ = x := by simp [X₀]
  have hy : PadicInt.toZMod Y₀ = y := by simp [Y₀]
  let F : Polynomial ℤ_[q] := C (a : ℤ_[q])*X^2+C ((b : ℤ_[q])*Y₀^2-1)
  have heval (t : ℤ_[q]) :
      F.aeval t = (a : ℤ_[q])*t^2 + (b : ℤ_[q])*Y₀^2-1 := by simp [F]; ring
  have hdiff : F.derivative.aeval X₀ = 2*(a : ℤ_[q])*X₀ := by
    simp [F, derivative_mul, derivative_pow]; ring
  have hv : ‖F.aeval X₀‖ < 1 := by
    apply (small_iff _).2
    rw [heval]
    simp [hx, hy, h]
  have hd : ‖F.derivative.aeval X₀‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! hn
    have hh := (small_iff _).1 hn
    rw [hdiff] at hh
    exact hder (by simpa only [map_mul, map_ofNat, map_intCast, hx] using hh)
  have hH : ‖F.aeval X₀‖ < ‖F.derivative.aeval X₀‖^2 := by rwa [hd, one_pow]
  obtain ⟨t, ht, _⟩ := hensels_lemma hH
  have ht' : (a : ℤ_[q])*t^2+(b : ℤ_[q])*Y₀^2=1 := sub_eq_zero.mp ((heval t).symm.trans ht)
  refine ⟨PadicInt.Coe.ringHom t, PadicInt.Coe.ringHom Y₀, ?_⟩
  have hc := congrArg (PadicInt.Coe.ringHom (p := q)) ht'
  simpa only [map_add, map_mul, map_intCast, map_pow, map_one] using hc

/-- Either nonzero partial derivative suffices. The other coordinate remains
the integer representative of the original residue class. -/
theorem lift_smooth (a b : ℤ) (x y : ZMod q)
    (h : (a : ZMod q)*x^2+(b : ZMod q)*y^2=1)
    (hd : (2 : ZMod q)*a*x ≠ 0 ∨ (2 : ZMod q)*b*y ≠ 0) :
    ∃ X Y : ℚ_[q], (a : ℚ_[q])*X^2+(b : ℚ_[q])*Y^2=1 := by
  rcases hd with hx | hy
  · exact lift_first a b x y h hx
  · obtain ⟨Y,X,H⟩ := lift_first b a y x (by simpa [add_comm] using h) hy
    exact ⟨X,Y,by simpa [add_comm] using H⟩

private theorem cast_prime_ne_zero {p : ℕ} (hp : p.Prime) (hne : q ≠ p) :
    (p : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hp]
  exact hne

private theorem of_square (a b : ℤ) (h2 : (2 : ZMod q) ≠ 0)
    (hb : (b : ZMod q) ≠ 0) (hs : IsSquare (b : ZMod q)) :
    ∃ X Y : ℚ_[q], (a : ℚ_[q])*X^2+(b : ℚ_[q])*Y^2=1 := by
  obtain ⟨r, hr⟩ := hs
  have hr0 : r ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hr)
  apply lift_smooth a b 0 r⁻¹
  · rw [hr]
    simp [pow_two, mul_assoc, hr0]
  · exact Or.inr (mul_ne_zero (mul_ne_zero h2 hb) (inv_ne_zero hr0))

/-- The two odd primes dividing 15 use the quadratic residue of the second
coefficient in the respective progression. -/
theorem at_three_or_five (p : ℕ) (hp : p.Prime) (hr : p % 15 = 11 ∨ p % 15 = 14)
    (hne : q ≠ p) (hq : q = 3 ∨ q = 5) :
    ∃ X Y : ℚ_[q], (-15 : ℚ_[q])*X^2-(p : ℚ_[q])*Y^2=1 := by
  let b : ℤ := -(p : ℤ)
  have hb : (b : ZMod q) ≠ 0 := by simpa [b] using cast_prime_ne_zero hp hne
  have hs : IsSquare (b : ZMod q) := by
    rcases hq with rfl | rfl
    · exact (legendreSym.eq_one_iff 3 hb).1 (LocalSymbols.at_three hr)
    · exact (legendreSym.eq_one_iff 5 hb).1 (LocalSymbols.at_five hr)
  have hq2 : q ≠ 2 := by omega
  have h2 : (2 : ZMod q) ≠ 0 := cast_prime_ne_zero Nat.prime_two hq2
  simpa [b, sub_eq_add_neg] using of_square (-15) b h2 hb hs

/-- At every odd prime different from the parameter prime, the conic has a
point over the local field. -/
theorem exists_solution (p : ℕ) (hp : p.Prime) (hr : p % 15 = 11 ∨ p % 15 = 14)
    (hq2 : q ≠ 2) (hne : q ≠ p) :
    ∃ X Y : ℚ_[q], (-15 : ℚ_[q])*X^2-(p : ℚ_[q])*Y^2=1 := by
  by_cases hq : q = 3 ∨ q = 5
  · exact at_three_or_five p hp hr hne hq
  let a : ℤ := -15
  let b : ℤ := -(p : ℤ)
  have ha : (a : ZMod q) ≠ 0 := by
    have h₃ := cast_prime_ne_zero (q := q) Nat.prime_three (fun h => hq (.inl h))
    have h₅ := cast_prime_ne_zero (q := q) (by decide : Nat.Prime 5) (fun h => hq (.inr h))
    have hh := mul_ne_zero h₃ h₅
    norm_num [a] at hh ⊢
    exact hh
  have hb : (b : ZMod q) ≠ 0 := by simpa [b] using cast_prime_ne_zero hp hne
  obtain ⟨x,y,h,hd⟩ := FiniteConic.exists_smooth q hq2 _ _ ha hb
  simpa [a, b, sub_eq_add_neg] using lift_smooth a b x y h hd

end GrossCrossings.OddLocalSolubility
