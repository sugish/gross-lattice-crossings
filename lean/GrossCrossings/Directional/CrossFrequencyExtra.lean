import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended range of the rational witnesses

The first two identities concern actual signed integers. In all later
lemmas the letters are real base-P exponents as in CrossFrequency.
In particular u,d,l are the exponents of U,D,L, and t is a dyadic
denominator exponent. The estimates for the exponential sums, Poisson
summation, the large sieve and the subpower error terms remain paper
inputs from cross-lower-extended.md.
-/

namespace GrossCrossings.Directional.CrossFrequencyExtra

/-- Shifting by A t in the sum with frequency c gives frequency
h = c + 8 t and a constant A (h² - c²) / 16 modulo d.
No division modulo an even d is used. -/
theorem gauss_shift {a A d l : ℤ} (hinv : a * A = 1 + l * d)
    (c t z : ℤ) :
    4 * a * (z + A*t)^2 + c * (z + A*t) =
    4 * a * z^2 + (c + 8*t) * z + A * t * (c + 4*t) +
      d*l*(8*z*t + 4*A*t^2) := by
  calc
    _ = 4 * a * z^2 + c * z + (a*A) * (8*z*t + 4*A*t^2) + c*A*t := by ring
    _ = _ := by rw [hinv]; ring

/-- Clearing the denominators of the phase change in (3), including
the sign needed when solving for G(h) in terms of G(c). -/
theorem split_phase {A d k p q : ℤ} (hk : p * A = k * d - q) (c t : ℤ) :
    -16 * p * (A * t * (c + 4*t)) =
      q * ((c + 8*t)^2 - c^2) - k * d * ((c + 8*t)^2 - c^2) := by
  calc
    _ = -16 * (p*A) * t * (c + 4*t) := by ring
    _ = _ := by rw [hk]; ring

def x (u : ℝ) : ℝ := u - 0.250125
def y (u : ℝ) : ℝ := 1 - u - 0.250125

/-- The two lists of Poisson frequencies cost at most 0.00325 in
the exponent, apart from arbitrarily small truncation allowances. -/
def lists (t : ℝ) : ℝ := 2 * max 0 (t - 0.249875)

theorem list_bound {t : ℝ} (ht : t ≤ 0.2515) :
    lists t ≤ 0.00325 ∧ 0.05 - 0.125 + lists t < -0.00025 := by
  have h : max 0 (t - 0.249875) ≤ (0.001625 : ℝ) :=
    max_le (by norm_num) (by linarith)
  unfold lists
  exact ⟨by linarith, by linarith⟩

/-- Exponents of Λ and of N on a fixed progression. Here j is the
exponent of the signed residual's absolute value and b that of
the nonzero absolute difference of the two squares. -/
def curvature (t j b : ℝ) : ℝ := 0.5 + 2*j + 0.125 + b - 4*t
def count (t j : ℝ) : ℝ := t - j - 0.125

theorem third_derivative {t j b : ℝ} (ht : 0.24 ≤ t) (ht' : t ≤ 0.2515)
    (hj : j ≤ 0.00475) (hb : 0.05 ≤ b) (hb' : b ≤ 0.25 + lists t) :
    curvature t j b ≤ -0.075 ∧ 0.04375 ≤ 3 * count t j + curvature t j b ∧
    max (curvature t j b / 6) (-(3*count t j + curvature t j b) / 6) +
        lists t ≤ -0.00375 := by
  have h := (list_bound ht').1
  have hm : lists t ≤ 2 * (t - 0.24) := by
    unfold lists
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by norm_num)
  unfold curvature count
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith) (by linarith)

/-- A₁ and the two main scale exponents in Section 2. -/
def gain (d : ℝ) : ℝ := max (-0.00025) (d - 0.25)
def energy (d l : ℝ) : ℝ := max (d + 2*l - 0.249875) (2*(d+l) - 0.499625)
noncomputable def mixed (d l : ℝ) : ℝ :=
  0.000125 + l + d/2 - 0.125 + gain d / 2

theorem improvement {d l : ℝ} (hd : 0.24 ≤ d) (hl : l ≤ 0.00475) :
    0.00025 + 2*l - 0.125 + max (2*l) (d + 0.125 - 0.249875) + gain d =
      energy d l ∧ mixed d l = energy d l / 2 - 0.0000625 := by
  unfold energy mixed gain
  rw [max_eq_right (show 2*l ≤ d + 0.125 - 0.249875 by linarith)]
  rcases le_total d 0.24975 with h | h
  · rw [max_eq_left (show d - 0.25 ≤ -0.00025 by linarith),
        max_eq_left (show 2*(d+l) - 0.499625 ≤ d + 2*l - 0.249875 by linarith)]
    exact ⟨by ring, by ring⟩
  · rw [max_eq_right (show -0.00025 ≤ d - 0.25 by linarith),
        max_eq_right (show d + 2*l - 0.249875 ≤ 2*(d+l) - 0.499625 by linarith)]
    exact ⟨by ring, by ring⟩

def total (d l : ℝ) : ℝ := max (-0.009625 + 2*l) (energy d l)

theorem saving {d l δ : ℝ} (hl : l ≤ 0.00475) (hδ : 0 < δ)
    (h₁ : d + 2*l ≤ 0.249875 - δ) (h₂ : d + l ≤ 0.2498125 - δ) :
    total d l ≤ -min 0.000125 δ := by
  have ha := min_le_left (0.000125 : ℝ) δ
  have hb := min_le_right (0.000125 : ℝ) δ
  unfold total energy
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem examples : total 0.2498 0 = -0.000025 ∧ total 0.247 0.0008 = -0.001275 := by
  norm_num [total, energy, max_def]

/-- Necessary congruence before the four differences. -/
theorem row_congruence {a b c d g p q u t : ℤ}
    (hp : a*q + p = d*b) (hc : a*u = g*c + d*t) :
    g*c*q + p*u = d*(b*u - t*q) := by
  calc
    _ = (a*q + p)*u - d*t*q := by
      rw [show g*c = a*u - d*t by linarith only [hc]]
      ring
    _ = _ := by rw [hp]; ring

/-- Fourth differencing uses the same shift scale at every step. -/
noncomputable def shifts (v : ℝ) : ℝ := 0.125 + (0.085 - v) / 4

theorem fourth_differences {u t j l : ℝ}
    (hu : 0.3754 ≤ u) (hu' : u ≤ 0.49)
    (ht : 0.247 ≤ t) (ht' : t ≤ 0.2515)
    (hl : l ≤ 0.0008) (hj : 0 ≤ j) (hj' : j ≤ l + 0.0052) :
    l + x u - t ≤ -0.006325 ∧
    0.1239 ≤ j + u - t ∧ j + u - t ≤ 0.249 ∧
    0.084 ≤ shifts (j + u - t) ∧ shifts (j + u - t) < 0.125 ∧
    j + u - t + 4 * shifts (j + u - t) - 5*0.125 = -0.04 ∧
    max (-(shifts (j + u - t))) (4*0.125 - (j + u - t) -
      4 * shifts (j + u - t)) / 16 ≤ -0.00525 := by
  unfold x shifts
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by ring, ?_⟩
  rw [div_le_iff₀ (show (0 : ℝ) < 16 by norm_num)]
  exact max_le (by linarith) (by linarith)

/-- The exponent of the arc radius W in Section 3. -/
def width (u t l : ℝ) : ℝ := max (-(y u)) (l + u - t - 0.5)

/-- The g-dependent parts in the row multiplicity and coefficient
norm cancel, leaving the saving in (5). Here g is the exponent of G
and D has been enlarged to the stated cap. -/
theorem unbalanced {u d t l g : ℝ} (hu : 0.3754 ≤ u)
    (hl : l ≤ 0.0008) (hg : 0 ≤ g) (ht : t ≤ d) (hd : d + l = 0.2515) :
    (1-u) - 2*(0.125 + 0.249875 + 0.24975) + y u +
      (-0.0052 + 0.125 + 2*l + g + max 0 (2*t - 2*g + width u t l)) +
      (0.125 + u + l - g - 2*0.5 + 0.24975 + d) ≤ -0.0002 := by
  unfold width y
  have hw : 2*t - 2*g + max (-(1-u-0.250125)) (l+u-t-0.5) ≤
      2*d - (1-u-0.250125) := by
    rw [← le_sub_iff_add_le']
    exact max_le (by linarith) (by linarith)
  have hz := max_le (show 0 ≤ 2*d - (1-u-0.250125) by linarith) hw
  linarith only [hz, hd]

end GrossCrossings.Directional.CrossFrequencyExtra
