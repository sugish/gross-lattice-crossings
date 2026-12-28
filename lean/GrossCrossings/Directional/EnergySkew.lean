import GrossCrossings.Directional.EnergySelect
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! Determinant and content constraints in the sublattice energy proof. -/
namespace GrossCrossings.Directional.EnergySelect

def xx (a b : V) := a.1^2 + b.1^2
def xy (a b : V) := a.1*a.2 + b.1*b.2
def yy (a b : V) := a.2^2 + b.2^2
def skew (a b c d : V) := area c a + area d b

/-- The factorization uses the sum and difference on each of the two columns. -/
theorem factor (a b c d : V) :
    ((a+c).1*(a-c).1 + (b+d).1*(b-d).1 = xx a b - xx c d) ∧
    ((a+c).1*(a-c).2 + (b+d).1*(b-d).2 = xy a b - xy c d + skew a b c d) ∧
    ((a+c).2*(a-c).1 + (b+d).2*(b-d).1 = xy a b - xy c d - skew a b c d) ∧
    ((a+c).2*(a-c).2 + (b+d).2*(b-d).2 = yy a b - yy c d) := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    xx, xy, yy, skew, area]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem det_factor (a b c d : V) :
    area (a+c) (b+d) * area (a-c) (b-d) =
      (xx a b - xx c d)*(yy a b - yy c d) -
      (xy a b - xy c d)^2 + (skew a b c d)^2 := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    xx, xy, yy, skew, area]
  ring

def normForm (i j u : ℤ) (v : V) :=
  j*v.1^2 - 2*u*v.1*v.2 + i*v.2^2

theorem plane_iff (a b c d : V) (i j u : ℤ) :
    normForm i j u a + normForm i j u b = normForm i j u c + normForm i j u d ↔
    j*(xx a b - xx c d) - 2*u*(xy a b - xy c d) + i*(yy a b - yy c d) = 0 := by
  unfold normForm xx xy yy
  rw [← sub_eq_zero]
  ring_nf

/-- After a unimodular coordinate change the quotient map is reduction of
the second coordinate. This is where the index enters both determinants. -/
theorem scaled {a b c d : V} {k : ℤ} (ha : k ∣ a.2) (hb : k ∣ b.2)
    (hc : k ∣ c.2) (hd : k ∣ d.2) :
    k ∣ area (a+c) (b+d) ∧ k ∣ skew a b c d ∧
    k ∣ xy a b - xy c d ∧ k^2 ∣ yy a b - yy c d := by
  have t {x y : V} (hx : k ∣ x.2) (hy : k ∣ y.2) : k ∣ area x y :=
    dvd_sub (dvd_mul_of_dvd_right hy x.1) (dvd_mul_of_dvd_left hx y.1)
  exact ⟨t (dvd_add ha hc) (dvd_add hb hd), dvd_add (t hc ha) (t hd hb),
    dvd_sub (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)),
    dvd_sub (dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2))
      (dvd_add (pow_dvd_pow_of_dvd hc 2) (pow_dvd_pow_of_dvd hd 2))⟩

/-- A common divisor of the index and relative matrix entries
imposes one residue condition and divides a fixed nonzero coordinate. -/
theorem contents {a b c z k n g : ℤ} (hk : k ≠ 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hn : g ∣ n) (ha : g ∣ a)
    (hu : g ∣ k*(b+z)) (hv : g ∣ b-z) (hc : g ∣ k*c) :
    g ∣ n ∧ g ∣ z-b ∧ g ∣ a ∧ g ∣ 2*k*b ∧ g ∣ k*c ∧
      (a ≠ 0 ∨ 2*k*b ≠ 0 ∨ k*c ≠ 0) := by
  refine ⟨hn, dvd_neg.mp (by rw [neg_sub]; exact hv), ha, ?_, hc, ?_⟩
  · rw [show 2*k*b = k*(b+z) + k*(b-z) by ring]
    exact dvd_add hu (dvd_mul_of_dvd_right hv k)
  · rcases hne with h | h | h
    · exact .inl h
    · exact .inr (.inl (mul_ne_zero (mul_ne_zero (by decide) hk) h))
    exact .inr (.inr (mul_ne_zero hk h))

theorem singular {a b c k x y : ℤ} (hk : k ≠ 0)
    (hx : a*c - b^2 + (k*x)^2 = 0) (hy : a*c - b^2 + (k*y)^2 = 0) :
    x = y ∨ x = -y := by
  have : k^2*((x-y)*(x+y)) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hk)) with h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

end GrossCrossings.Directional.EnergySelect
