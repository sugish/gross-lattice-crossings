import GrossCrossings.Directional.LensWeak31
import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensPowers32

/-!
# Sparse jumps from a linear filtration estimate

At exponent `a = 2 * (b * (p-1)) + b` the filtration width is exactly
`a-b`. Only these layers are required. The input for the first Euler
class is linear in the exponent of the scalar `p`. No transfer element
or invariance condition is used.

The implication from vanishing to a continuous difference map remains
an explicit geometric hypothesis. The planning bound and the exact value
at the next prime power are supplied by the existing theorems.
-/

namespace GrossCrossings.Directional.LensSparse33

open LensProfile31
open LensData31 (Difference)

/-- The input to the linear filtration argument and its geometric comparison.
The sign of the second pure class is incorporated into `Y`. -/
structure Layer (p a b c : ℕ) [NeZero p] where
  R : Type
  A : Type
  [rr : CommRing R]
  [ra : CommRing A]
  φ : R →+* A
  F : ℕ → Ideal R
  X : R
  Y : R
  E : R
  descending : Antitone F
  multiply : ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  cutoff : F (2 * c - 1) = ⊥
  linear : ∀ s : ℕ, (p : R) ^ s * X ∈ F s
  error : E ∈ F 1
  first : φ X ^ (p ^ (a - b)) = 0
  second : φ Y ^ (p ^ (a - b)) = 0
  section_of_vanishing :
    φ (X + Y + E) ^ (2 * p ^ (a - b) - 1) = 0 →
    Difference p (p ^ a) (2 * p ^ a - c)

/-- The model is only needed along a subsequence of the powers. -/
def Layers (p : ℕ) [NeZero p] : Prop :=
  ∀ b : ℕ, 1 ≤ b → Nonempty (Layer p (2 * (b * (p - 1)) + b) b (1 + b * (p - 1)))

variable {p a b c : ℕ} [NeZero p]

/-- A single layer suffices whenever the carry budget covers the filtration width. -/
theorem Layer.difference (D : Layer p a b c) (hp : p.Prime) (hc : 0 < c)
    (hwidth : 2 * c - 2 ≤ a - b) : Difference p (p ^ a) (2 * p ^ a - c) := by
  let := D.rr
  let := D.ra
  apply D.section_of_vanishing
  have hend : D.F (2 * c - 2 + 1) = ⊥ := by
    rw [show 2 * c - 2 + 1 = 2 * c - 1 by omega]
    exact D.cutoff
  exact LensWeak31.euler_power D.φ hp hwidth D.descending D.multiply hend
    D.linear D.error D.first D.second

/-- The upper bound at the predecessor of a selected power. -/
theorem before (hp : p.Prime) (ho : Odd p) (hD : Layers p) (hb : 1 ≤ b)
    (ha : a = 2 * (b * (p - 1)) + b) :
    T p (p ^ a - 1) ≤ ((2 * (2 * p ^ a - (1 + b * (p - 1))) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨D⟩ := hD b hb
  rw [← ha] at D
  have hd := D.difference hp (by omega) (by omega)
  have hpow : a < p ^ a := Nat.lt_pow_self hp.one_lt
  unfold T
  rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos)]
  exact LensDiffPlan31.from_difference hp ho (by omega) hd

/-- Quantitative jump at every selected power. -/
theorem gap (hp : p.Prime) (ho : Odd p) (hD : Layers p) (hb : 1 ≤ b)
    (ha : a = 2 * (b * (p - 1)) + b) :
    T p (p ^ a - 1) + ((2 * (b * (p - 1)) + 4 : ℕ) : ℕ∞) ≤ T p (p ^ a) := by
  have hpow : a < p ^ a := Nat.lt_pow_self hp.one_lt
  refine le_trans (add_le_add (before hp ho hD hb ha) le_rfl) ?_
  rw [← Nat.cast_add, LensPowers32.at_powers hp ho,
    show 2 * (2 * p ^ a - (1 + b * (p - 1))) - 1 + (2 * (b * (p - 1)) + 4) =
      4 * p ^ a + 1 by omega]

/-- For every cutoff and threshold there is a later jump exceeding the threshold. -/
theorem unbounded {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (hD : Layers p)
    (N M : ℕ) : ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧
      T p (p ^ a - 1) + M < T p (p ^ a) := by
  let b := N + M + 1
  let a := 2 * (b * (p - 1)) + b
  have hb : 1 ≤ b := by unfold b; omega
  have hsize : b ≤ b * (p - 1) := Nat.le_mul_of_pos_right b (Nat.sub_pos_of_lt hp.one_lt)
  have hpow : a < p ^ a := Nat.lt_pow_self hp.one_lt
  have ha : a = 2 * (b * (p - 1)) + b := rfl
  have hcut : N + M < b := Nat.lt_succ_self _
  refine ⟨a, by omega, by omega, ?_⟩
  refine lt_of_le_of_lt (add_le_add (before hp ho hD hb ha) le_rfl) ?_
  rw [← Nat.cast_add, LensPowers32.at_powers hp ho]
  exact_mod_cast (show 2 * (2 * p ^ a - (1 + b * (p - 1))) - 1 + M < 4 * p ^ a + 1 by omega)

#print axioms Layer.difference
#print axioms gap
#print axioms unbounded

end GrossCrossings.Directional.LensSparse33
