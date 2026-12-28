import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

/-!
# An integral CRT witness for a primitive adjugate form

Only the distinct primes dividing the modulus enter the construction.
Avoidance at these primes is equivalent to a unit modulo the entire
modulus. No squarefreeness or coprime diagonal entry is required.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic

/-- The three integer entries have no common prime factor. -/
def Primitive (a b u : ℤ) : Prop := (a.natAbs.gcd b.natAbs).Coprime u.natAbs

variable {a b u : ℤ} {D q : ℕ}

theorem primitive_at_prime (hc : Primitive a b u) (hq : q.Prime)
    (ha : (q : ℤ) ∣ a) (hb : (q : ℤ) ∣ b) : ¬ (q : ℤ) ∣ u := by
  intro hu
  have hd {z : ℤ} (hz : (q : ℤ) ∣ z) : q ∣ z.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hz
  have hh := Nat.dvd_gcd (Nat.dvd_gcd (hd ha) (hd hb)) (hd hu)
  rw [show Nat.gcd (Nat.gcd a.natAbs b.natAbs) u.natAbs = 1 from hc] at hh
  exact hq.ne_one (Nat.dvd_one.mp hh)

/-- The two axes and their sum suffice at each odd prime. -/
theorem local_choice (hc : Primitive a b u) (hq : q.Prime) (ho : q ≠ 2) :
    ∃ x y : ℕ, ¬ (q : ℤ) ∣ form a b u x y := by
  by_cases ha : (q : ℤ) ∣ a
  · by_cases hb : (q : ℤ) ∣ b
    · refine ⟨1, 1, ?_⟩
      simp only [form, Nat.cast_one, one_pow, mul_one]
      intro h
      have hprod : (q : ℤ) ∣ 2*u := by
        rw [show 2*u = b+a-(b-2*u+a) by ring]
        exact dvd_sub (dvd_add hb ha) h
      have hprod' : q ∣ 2 * u.natAbs := by
        simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hprod
      rcases hq.dvd_mul.mp hprod' with hq2|hu
      · exact ho (((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one)
      exact primitive_at_prime hc hq ha hb (Int.natAbs_dvd_natAbs.mp (by simpa using hu))
    exact ⟨1, 0, by simpa [form] using hb⟩
  exact ⟨0, 1, by simpa [form] using ha⟩

private theorem crt (D : ℕ) (f : ℕ → ℕ) :
    ∃ x : ℤ, ∀ q ∈ D.primeFactors, x ≡ f q [ZMOD (q : ℤ)] := by
  have hn : ∀ q ∈ D.primeFactors, q ≠ 0 :=
    fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hp : Set.Pairwise (↑D.primeFactors : Set ℕ) Nat.Coprime :=
    fun _ hq _ hr hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne
  let x := Nat.chineseRemainderOfFinset f id D.primeFactors hn hp
  refine ⟨x.val, ?_⟩
  intro q hq
  have hx : x.val % q = f q % q := x.property q hq
  change (x.val:ℤ) % (q:ℤ) = (f q:ℤ) % (q:ℤ)
  exact_mod_cast hx

theorem coprime_of_avoid {v : ℤ} (hD : D ≠ 0)
    (hav : ∀ q ∈ D.primeFactors, ¬ (q : ℤ) ∣ v) :
    IsCoprime (D:ℤ) v := by
  have h : D.Coprime v.natAbs := by
    by_contra hn
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
    apply hav q (Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Nat.gcd_dvd_left ..), hD⟩)
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hqd.trans (Nat.gcd_dvd_right ..))
  have hg : Int.gcd D v = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact h
  refine ⟨Int.gcdA D v, Int.gcdB D v, ?_⟩
  rw [mul_comm _ (D:ℤ), mul_comm _ v, ← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]

/-- Choose one integer vector simultaneously at every prime dividing D. -/
theorem exists_unit (hc : Primitive a b u) (hD : Odd D) :
    ∃ i j : ℤ, IsCoprime (D:ℤ) (form a b u i j) := by
  have hpos : D ≠ 0 := by obtain ⟨n, hn⟩ := hD; omega
  have hp (q : ℕ) : ∃ x y : ℕ, q ∈ D.primeFactors → ¬ (q:ℤ) ∣ form a b u x y := by
    by_cases hq : q ∈ D.primeFactors
    · obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
      have hne : q ≠ 2 := by obtain ⟨n, hn⟩ := hD; intro he; subst q; omega
      obtain ⟨x, y, hxy⟩ := local_choice hc hprime hne
      exact ⟨x, y, fun _ => hxy⟩
    exact ⟨0, 0, fun h => (hq h).elim⟩
  choose x y hxy using hp
  obtain ⟨i, hi⟩ := crt D x
  obtain ⟨j, hj⟩ := crt D y
  refine ⟨i, j, coprime_of_avoid hpos ?_⟩
  intro q hq hd
  have hx := hi q hq
  have hy := hj q hq
  have hf : form a b u i j ≡ form a b u (x q) (y q) [ZMOD (q : ℤ)] :=
    (((hx.pow 2).mul_left b).sub ((hx.mul_left (2*u)).mul hy)).add ((hy.pow 2).mul_left a)
  have hsum := dvd_add (Int.modEq_iff_dvd.mp hf) hd
  rw [sub_add_cancel] at hsum
  exact hxy q hq hsum

end GrossCrossings.Directional.BlockUnit
