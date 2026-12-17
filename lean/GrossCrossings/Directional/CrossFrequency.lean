import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selected additive frequencies of the moving rows

Finite parts of cross-lower.md. The variables u, d, l, t, e, g in the
exponent lemmas denote base-P exponents of U, D, L, D₁, e, gcd(e,p).
All inequalities concern principal exponents, with no subpower losses.
The exponential sum estimates, the passage to scale exponents and the
application of the large sieve are paper inputs.
-/

namespace GrossCrossings.Directional.CrossFrequency

/-- Reduced positive witnesses cannot collide when both cross-products
are smaller than the modulus. -/
theorem unique_witness {p d p' d' q : ℕ} (hd : 0 < d)
    (h : p.Coprime d) (h' : p'.Coprime d')
    (h₁ : p * d' < q) (h₂ : p' * d < q)
    (hc : (p * d') % q = (p' * d) % q) :
    p = p' ∧ d = d' := by
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hc
  have hdd : d ∣ d' := h.symm.dvd_of_dvd_mul_left (hc.symm ▸ dvd_mul_left d p')
  have hdd' : d' ∣ d := h'.symm.dvd_of_dvd_mul_left (hc ▸ dvd_mul_left d' p)
  have he := Nat.dvd_antisymm hdd hdd'
  rw [← he] at hc
  exact ⟨Nat.eq_of_mul_eq_mul_right hd hc, he⟩

/-- The small denominator congruence works for a signed residual p and
also for the reduced fraction 0/1. -/
theorem progression {a b c e k m p q t : ℤ}
    (hp : e * k * b - a * q = p) (hc : a * m = c + t * e) :
    p * m + c * q = e * (k * b * m - t * q) := by
  calc
    _ = e * k * b * m - (a * m) * q + c * q := by rw [← hp]; ring
    _ = _ := by rw [hc]; ring

/-- A finite substitute for averaging over independent row signs.
Only the parallelogram identity and the value at zero are needed. -/
theorem signs {α V : Type*} [AddCommGroup V] (E : V → ℝ)
    (h₀ : E 0 = 0) (hpar : ∀ x y, E (x + y) + E (-x + y) = 2 * (E x + E y))
    (z : α → V) (s : Finset α) :
    ∃ σ : α → Bool, ∑ i ∈ s, E (z i) ≤ E (∑ i ∈ s, if σ i then z i else -z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simp [h₀]⟩
  | @insert i s hi ih =>
    obtain ⟨σ, hσ⟩ := ih
    let y := ∑ j ∈ s, if σ j then z j else -z j
    have he (b : Bool) :
        (∑ j ∈ insert i s, if (Function.update σ i b) j then z j else -z j) =
          (if b then z i else -z i) + y := by
      rw [Finset.sum_insert hi, Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [Finset.sum_insert hi]
    change _ ≤ E y at hσ
    rcases le_total (E (z i + y)) (E (-z i + y)) with h | h
    · refine ⟨Function.update σ i false, ?_⟩
      rw [he]
      change _ ≤ E (-z i + y)
      linarith only [h, hσ, hpar (z i) y]
    · refine ⟨Function.update σ i true, ?_⟩
      rw [he]
      change _ ≤ E (z i + y)
      linarith only [h, hσ, hpar (z i) y]

/-- The diagonal estimate follows from the same uniform signed bound. -/
theorem diagonal {α V : Type*} [AddCommGroup V] {E : V → ℝ} {B : ℝ}
    (h₀ : E 0 = 0) (hpar : ∀ x y, E (x + y) + E (-x + y) = 2 * (E x + E y))
    {z : α → V} {s : Finset α}
    (hs : ∀ σ : α → Bool, E (∑ i ∈ s, if σ i then z i else -z i) ≤ B) :
    ∑ i ∈ s, E (z i) ≤ B := by
  obtain ⟨σ, hσ⟩ := signs E h₀ hpar z s
  exact hσ.trans (hs σ)

/-- Scale restrictions of the proposition. -/
structure Range (u d l : ℝ) : Prop where
  low : 0.3754 ≤ u
  high : u ≤ 1/2
  large : 0.24 ≤ d
  residual : 0 ≤ l
  budget : d + 2*l ≤ 0.249625

def x (u : ℝ) : ℝ := u - 0.250125
def y (u : ℝ) : ℝ := 1 - u - 0.250125
def target (u d : ℝ) : ℝ := x u + d - 0.249875
def curvature (u t e g : ℝ) : ℝ := 3*t - e - 2*g - 2*u
def count (u : ℝ) : ℝ := 0.5 - y u

/-- The large reduced denominators use D₁² W ≪ X, with both summands
kept separately. -/
theorem spacing {u d l t : ℝ} (h : Range u d l) (ht : t ≤ d) :
    2*t - y u ≤ x u ∧ l + t + u - 0.5 ≤ x u ∧
    t - y u ≤ 0 ∧ l + x u - 0.5 ≤ 0 := by
  rcases h with ⟨_, hu, _, hl, hb⟩
  unfold y x
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

/-- Small denominators, first branch. These exponents correspond to
1, D₁/(eT), D₁²/(eH) after discarding the factor 1/|p| ≤ 1. -/
theorem short_branch {u d l t e : ℝ} (h : Range u d l)
    (he : 0 ≤ e) (hcase : 2*t ≤ e + x u + d) :
    0 ≤ target u d ∧ t - e - 0.250125 ≤ target u d ∧
    2*t - e - 0.249875 ≤ target u d := by
  rcases h with ⟨hu, _, hd, hl, hb⟩
  unfold target x
  unfold x at hcase
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Second branch of the small denominators. The first two inequalities
justify small curvature and width. The other three compare the terms of
(7) with XD/H, including the margins on the two derivative terms. -/
theorem derivative_branch {u d l t e g : ℝ} (h : Range u d l)
    (ht : t ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g) (hg' : g ≤ l)
    (hcase : e + x u + d ≤ 2*t) :
    curvature u t e g ≤ -0.001925 ∧ t - e - 0.250125 ≤ -0.0005 ∧
    count u + t - e - 0.250125 ≤ target u d ∧
    count u + curvature u t e g / 3 ≤ target u d - 17/120000 ∧
    -(curvature u t e g)/2 ≤ target u d - 0.00914375 := by
  rcases h with ⟨hu, _, hd, hl, hb⟩
  unfold curvature count y target x
  unfold x at hcase
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Main exponents after substituting the mass K H J₀ and the block
count T in (2). -/
def energy (d l : ℝ) : ℝ :=
  0.00025 + 2*l - 0.125 + max (2*l) (d + 0.125 - 0.249875)
noncomputable def mixed (d l : ℝ) : ℝ := 0.000125 + l + d/2 - 0.125

theorem normalization {u d l : ℝ} (h : Range u d l) :
    (1-u) - 2*(0.125 + 0.249875 + 0.24975) +
      0.250125 + y u + x u + l + max (2*l) (d + 0.125 - 0.249875) +
      (0.125 + x u + 2*0.249875 + l - 2*0.5) = energy d l ∧
    (1-u) - (0.125 + 0.249875 + 0.24975) +
      x u + 0.249875 + l + d/2 - 0.5 = mixed d l ∧
    energy d l = d + 2*l - 0.249625 ∧ energy d l ≤ 0 ∧
    mixed d l = energy d l / 2 - 0.0000625 := by
  rcases h with ⟨_, _, hd, _, hb⟩
  unfold x y energy mixed
  rw [max_eq_right (show 2*l ≤ d + 0.125 - 0.249875 by linarith)]
  exact ⟨by ring, by ring, by ring, by linarith, by ring⟩

/-- The square-root cross term can be absorbed at the scale
b (1 + a²), where a and b stand for the two nonnegative norms. -/
theorem absorb (a b : ℝ) (hb : 0 ≤ b) :
    2 * a * b ≤ b * (1 + a ^ 2) := by
  linarith only [mul_nonneg hb (sq_nonneg (a - 1))]

theorem examples :
    energy 0.24 0.001 = -0.007625 ∧ mixed 0.24 0.001 = -0.003875 ∧
    energy 0.24 0.001 / 2 < -0.0038 ∧
    energy 0.248 0.0001 = -0.001425 ∧ mixed 0.248 0.0001 = -0.000775 := by
  norm_num [energy, mixed, max_def]

end GrossCrossings.Directional.CrossFrequency
