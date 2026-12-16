import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Local constraints on prime progressions

The primes are indexed from zero. The sign search below uses the
one-based offsets 1,5,9,... up to and including k.
-/
namespace GrossCrossings.Directional

variable {u v k ℓ q i : ℕ}

/-- Every term of the progression is prime and exceeds its length. -/
def PrimeRun (u v k : ℕ) : Prop :=
  ∀ i < k, (u + i * v).Prime ∧ k < u + i * v

/-- Otherwise the first ℓ terms include a zero residue modulo ℓ. -/
theorem PrimeRun.dvd_step (h : PrimeRun u v k) (hp : ℓ.Prime) (hle : ℓ ≤ k) :
    ℓ ∣ v := by
  let : Fact ℓ.Prime := ⟨hp⟩
  by_contra hnd
  have hv : (v : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff v ℓ).mp hnd
  let x : ZMod ℓ := -(u : ZMod ℓ) / v
  have hz : ℓ ∣ u + x.val * v := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold x
    rw [div_mul_cancel₀ _ hv, add_neg_cancel]
  obtain ⟨ht, hb⟩ := h x.val (x.val_lt.trans_le hle)
  exact (hle.trans_lt hb).ne ((ht.eq_one_or_self_of_dvd ℓ hz).resolve_left hp.ne_one)

theorem PrimeRun.mod24 (h : PrimeRun u v k) (hk : 3 ≤ k) (i : ℕ) :
    (u + i * v) % 24 = (u + (i + 4) * v) % 24 := by
  obtain ⟨a, ha⟩ := h.dvd_step Nat.prime_two (by omega)
  obtain ⟨b, hb⟩ := h.dvd_step Nat.prime_three hk
  rw [add_mul]
  omega

/-- The signs with a small prime denominator are constant on the whole run. -/
theorem PrimeRun.same_symbol (h : PrimeRun u v k) [hp : Fact ℓ.Prime]
    (hle : ℓ ≤ k) (i j : ℕ) :
    legendreSym ℓ (u + i * v : ℕ) = legendreSym ℓ (u + j * v : ℕ) := by
  have hz := (ZMod.natCast_eq_zero_iff v ℓ).mpr (h.dvd_step hp.out hle)
  unfold legendreSym
  push_cast
  rw [hz, mul_zero, mul_zero]

private theorem same_reciprocal {p r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime]
    [hl : Fact ℓ.Prime] (h24 : p % 24 = r % 24) (hp2 : p ≠ 2) (hr2 : r ≠ 2)
    (hs : legendreSym ℓ p = legendreSym ℓ r) :
    legendreSym p ℓ = legendreSym r ℓ := by
  have hop := hp.out.eq_two_or_odd.resolve_left hp2
  have hor := hr.out.eq_two_or_odd.resolve_left hr2
  by_cases hl2 : ℓ = 2
  · subst ℓ
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, legendreSym.at_two hp2, legendreSym.at_two hr2,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight,
      show p % 2 = r % 2 by omega, show p % 8 = r % 8 by omega]
  have hol := hl.out.eq_two_or_odd.resolve_left hl2
  by_cases hl4 : ℓ % 4 = 1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four hl4 hp2,
      legendreSym.quadratic_reciprocity_one_mod_four hl4 hr2, hs]
  by_cases hp4 : p % 4 = 1
  · rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hl2,
      ← legendreSym.quadratic_reciprocity_one_mod_four (show r % 4 = 1 by omega) hl2, hs]
  have hl3 : ℓ % 4 = 3 := by omega
  rw [legendreSym.quadratic_reciprocity_three_mod_four hl3 (show p % 4 = 3 by omega),
    legendreSym.quadratic_reciprocity_three_mod_four hl3 (show r % 4 = 3 by omega), hs]

/-- Both local symbols agree four places apart, even for a k-smooth d
larger than the progression length. -/
theorem PrimeRun.smooth_symbols (h : PrimeRun u v k) (hi : i + 4 < k)
    {d : ℕ} (hd : 0 < d) (hs : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ℓ ≤ k) :
    letI : Fact (u + i * v).Prime := ⟨(h i (by omega)).1⟩
    letI : Fact (u + (i + 4) * v).Prime := ⟨(h _ hi).1⟩
    legendreSym (u + i * v) d = legendreSym (u + (i + 4) * v) d ∧
      legendreSym (u + i * v) (-(d : ℤ)) = legendreSym (u + (i + 4) * v) (-(d : ℤ)) := by
  let p := u + i * v
  let r := u + (i + 4) * v
  let hp : Fact p.Prime := ⟨(h i (by omega)).1⟩
  let hr : Fact r.Prime := ⟨(h _ hi).1⟩
  have hp2 : p ≠ 2 := by
    have hh : k < p := (h i (by omega)).2
    omega
  have hr2 : r ≠ 2 := by
    have hh : k < r := (h _ hi).2
    omega
  have h24 : p % 24 = r % 24 := h.mod24 (by omega) i
  have aux : ∀ n : ℕ, n ∣ d → legendreSym p n = legendreSym r n := by
    apply induction_on_primes
    · intro hz
      have := Nat.eq_zero_of_zero_dvd hz
      omega
    · intro _
      rw [Nat.cast_one, legendreSym.at_one, legendreSym.at_one]
    · intro ℓ n hl ih hn
      let : Fact ℓ.Prime := ⟨hl⟩
      have hle := hs ℓ hl (dvd_trans (dvd_mul_right ℓ n) hn)
      have hsym : legendreSym p ℓ = legendreSym r ℓ :=
        same_reciprocal h24 hp2 hr2 (h.same_symbol hle i (i + 4))
      rw [Int.natCast_mul, legendreSym.mul, legendreSym.mul, hsym,
        ih (dvd_trans (dvd_mul_left n ℓ) hn)]
  change legendreSym p d = legendreSym r d ∧
    legendreSym p (-(d : ℤ)) = legendreSym r (-(d : ℤ))
  refine ⟨aux d (dvd_refl _), ?_⟩
  rw [legendreSym.at_neg hp2, legendreSym.at_neg hr2, aux d (dvd_refl _)]
  have hop := hp.out.eq_two_or_odd.resolve_left hp2
  have hpor : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hpor with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1, ZMod.χ₄_nat_one_mod_four (show r % 4 = 1 by omega)]
  · rw [ZMod.χ₄_nat_three_mod_four h3, ZMod.χ₄_nat_three_mod_four (show r % 4 = 3 by omega)]

/-- Specialize to every positive norm up to the progression length. -/
theorem PrimeRun.short_symbols (h : PrimeRun u v k) (hi : i + 4 < k)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ k) :
    letI : Fact (u + i * v).Prime := ⟨(h i (by omega)).1⟩
    letI : Fact (u + (i + 4) * v).Prime := ⟨(h _ hi).1⟩
    legendreSym (u + i * v) d = legendreSym (u + (i + 4) * v) d ∧
      legendreSym (u + i * v) (-(d : ℤ)) = legendreSym (u + (i + 4) * v) (-(d : ℤ)) :=
  h.smooth_symbols hi hd (fun _ _ hl => (Nat.le_of_dvd hd hl).trans hd')

section Switch
variable [Fact q.Prime]

private theorem symbol_sign {n : ℕ} (hn : 0 < n) (hlt : n < q) :
    legendreSym q n = 1 ∨ legendreSym q n = -1 := by
  apply legendreSym.eq_one_or_neg_one
  rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h => hlt.not_ge (Nat.le_of_dvd hn h)

/-- The offsets start with +1. A single negative sign forces a transition
from +1 to -1 between consecutive offsets, regardless of q modulo 24. -/
theorem sign_switch (hk : k < q)
    (hneg : ∃ n : ℕ, n ≤ k ∧ n % 4 = 1 ∧ legendreSym q n = -1) :
    ∃ n : ℕ, n % 4 = 1 ∧ n + 4 ≤ k ∧ legendreSym q n = 1 ∧
      legendreSym q (n + 4 : ℕ) = -1 := by
  classical
  let t := Nat.find hneg
  obtain ⟨ht, ht4, hts⟩ : t ≤ k ∧ t % 4 = 1 ∧ legendreSym q t = -1 :=
    Nat.find_spec hneg
  have ht5 : 5 ≤ t := by
    by_contra! hh
    rw [show t = 1 by omega, Nat.cast_one, legendreSym.at_one] at hts
    norm_num at hts
  refine ⟨t - 4, by omega, by omega, ?_, ?_⟩
  · apply (symbol_sign (show 0 < t - 4 by omega) (show t - 4 < q by omega)).resolve_right
    intro hbad
    exact Nat.find_min hneg (show t - 4 < t by omega) ⟨by omega, by omega, hbad⟩
  · rwa [show t - 4 + 4 = t by omega]

/-- The neighboring offsets a = 8⌊q/24⌋+5 and a+4 satisfy
a + 2(a+4) = q. Since (-2/q) = -1 the signs are opposite. -/
theorem explicit_flip (hq : q % 24 = 23) :
    let a := 8 * (q / 24) + 5
    legendreSym q a = -legendreSym q (a + 4 : ℕ) := by
  intro a
  have ha : a + 2 * (a + 4) = q := by unfold a; omega
  have hz : (a : ZMod q) + 2 * ((a + 4 : ℕ) : ZMod q) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a + 2 * (a + 4)) q).mpr
      (ha ▸ dvd_refl q : q ∣ a + 2 * (a + 4))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have he : legendreSym q a = legendreSym q (-((2 : ℤ) * (a + 4 : ℕ))) := by
    unfold legendreSym
    rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast,
      eq_neg_of_add_eq_zero_left hz]
  have h2 : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show q % 2 ≠ 0 by omega, show q % 8 = 7 by omega]
  rw [he, legendreSym.at_neg (by omega),
    ZMod.χ₄_nat_three_mod_four (show q % 4 = 3 by omega), legendreSym.mul, h2, one_mul, neg_one_mul]

/-- The short explicit pair fits as soon as q+4 ≤ 3k. -/
theorem sign_switch_explicit (hk : k < q) (hq : q % 24 = 23) (hsize : q + 4 ≤ 3 * k) :
    ∃ n : ℕ, n % 4 = 1 ∧ n + 4 ≤ k ∧ legendreSym q n = 1 ∧
      legendreSym q (n + 4 : ℕ) = -1 := by
  let a := 8 * (q / 24) + 5
  have ha : a + 4 ≤ k := by unfold a; omega
  have he : legendreSym q a = -legendreSym q (a + 4 : ℕ) := explicit_flip hq
  apply sign_switch hk
  rcases symbol_sign (show 0 < a by unfold a; omega) (show a < q by omega) with h | h
  · exact ⟨a + 4, ha, by unfold a; omega, by omega⟩
  · exact ⟨a, by omega, by unfold a; omega, h⟩

theorem sign_switch_half (hk : k < q) (hq : q % 24 = 23) (hsize : q / 2 ≤ k) :
    ∃ n : ℕ, n % 4 = 1 ∧ n + 4 ≤ k ∧ legendreSym q n = 1 ∧
      legendreSym q (n + 4 : ℕ) = -1 :=
  sign_switch_explicit hk hq (by omega)

end Switch

end GrossCrossings.Directional
