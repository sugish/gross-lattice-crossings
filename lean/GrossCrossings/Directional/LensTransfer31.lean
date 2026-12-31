import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.Ring.Equiv

/-!
# A filtration bound for powers of a fixed transfer class

The exceptional graded indices are `0` and `-1` modulo `h`. Multiplication by a
class of filtration at least `h-1` takes filtration `s*h-1` to `(s+1)*h-2`.
A single nonexceptional step then restores the missing degree.
-/

namespace GrossCrossings.Directional.LensTransfer31

variable {R : Type*} [CommRing R] {F : ℕ → Ideal R} {t : R} {h s : ℕ}

/-- Elementwise multiplicativity of a filtration. -/
def Multiplicative (F : ℕ → Ideal R) : Prop :=
  ∀ i j : ℕ, ∀ x y : R, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)

/-- Powers of the class have zero image in each nonexceptional graded piece. -/
def Jump (F : ℕ → Ideal R) (t : R) (h : ℕ) : Prop :=
  ∀ s i : ℕ, 0 < s → 0 < i → i % h ≠ 0 → (i + 1) % h ≠ 0 →
    t ^ s ∈ F i → t ^ s ∈ F (i + 1)

/-- The automorphism and scalar may depend on the degree. Only injectivity
of multiplication by `1 - u` on that graded piece is needed. -/
theorem jump_of_scalar_injective
    (hact : ∀ i : ℕ, 0 < i → i % h ≠ 0 → (i + 1) % h ≠ 0 →
      ∃ (σ : R ≃+* R) (u : R), σ t = t ∧
        (∀ x ∈ F i, σ x - u * x ∈ F (i + 1)) ∧
        (∀ x ∈ F i, (1 - u) * x ∈ F (i + 1) → x ∈ F (i + 1))) :
    Jump F t h := by
  intro s i _ hi ha hb hx
  obtain ⟨σ, u, hfix, hsc, hinj⟩ := hact i hi ha hb
  apply hinj _ hx
  have hz := hsc _ hx
  rw [map_pow, hfix] at hz
  rw [sub_mul, one_mul]
  exact hz

/-- A unit scalar difference guarantees the required injectivity. -/
theorem jump_of_scalar
    (hact : ∀ i : ℕ, 0 < i → i % h ≠ 0 → (i + 1) % h ≠ 0 →
      ∃ (σ : R ≃+* R) (u : R), σ t = t ∧ IsUnit (1 - u) ∧
        (∀ x ∈ F i, σ x - u * x ∈ F (i + 1))) :
    Jump F t h := by
  apply jump_of_scalar_injective
  intro i hi ha hb
  obtain ⟨σ, u, hfix, ⟨v, hv⟩, hsc⟩ := hact i hi ha hb
  refine ⟨σ, u, hfix, hsc, ?_⟩
  intro x _ hx
  rw [← hv] at hx
  have hz := (F (i + 1)).mul_mem_left (↑(v⁻¹) : R) hx
  rwa [← mul_assoc, Units.inv_mul, one_mul] at hz

private theorem mod_pos_offset (r j : ℕ) (hj : 0 < j) (hlt : j < h) :
    (r * h + j) % h ≠ 0 := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  exact hj.ne'

/-- The initial gain comes from all the degrees strictly below `h-1`. -/
theorem first_gain (hh : 4 ≤ h) (hj : Jump F t h) (ht : t ∈ F 1) :
    t ∈ F (h - 1) := by
  have aux (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ h - 1) : t ∈ F k := by
    induction k, hk using Nat.le_induction with
    | base => exact ht
    | succ i hi ih =>
      have ha : i % h ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega : i < h)]
        omega
      have hb : (i + 1) % h ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega : i + 1 < h)]
        omega
      have hz := hj 1 i (by decide) hi ha hb (by simpa only [pow_one] using ih (by omega))
      simpa only [pow_one] using hz
  exact aux (h - 1) (by omega) le_rfl

/-- Exact target membership requires no nesting assumption on the ideals. -/
theorem transfer_gain (hh : 4 ≤ h) (hmul : Multiplicative F) (hj : Jump F t h)
    (ht : t ∈ F 1) (hs : 1 ≤ s) : t ^ s ∈ F (s * h - 1) := by
  have ht' := first_gain hh hj ht
  induction s, hs using Nat.le_induction with
  | base => simpa only [one_mul, pow_one] using ht'
  | succ r hr ih =>
    have hrh : h ≤ r * h := Nat.le_mul_of_pos_left _ hr
    let i := r * h + (h - 2)
    have hnext : i + 1 = r * h + (h - 1) := by unfold i; omega
    have ha : i % h ≠ 0 := mod_pos_offset r (h - 2) (by omega) (by omega)
    have hb : (i + 1) % h ≠ 0 := by
      rw [hnext]
      exact mod_pos_offset r (h - 1) (by omega) (by omega)
    have hx : t ^ (r + 1) ∈ F i := by
      rw [pow_succ, show i = r * h - 1 + (h - 1) by unfold i; omega]
      exact hmul _ _ _ _ ih ht'
    have heq : (r + 1) * h - 1 = i + 1 := by rw [Nat.succ_mul]; omega
    rw [heq]
    exact hj (r + 1) i (by omega) (by omega) ha hb hx

/-- Restrict to any smaller degree in a descending filtration. -/
theorem transfer_gain_le (hanti : Antitone F) (hh : 4 ≤ h) (hmul : Multiplicative F)
    (hj : Jump F t h) (ht : t ∈ F 1) (hs : 1 ≤ s) {i : ℕ} (hi : i ≤ s * h - 1) :
    t ^ s ∈ F i :=
  hanti hi (transfer_gain hh hmul hj ht hs)

end GrossCrossings.Directional.LensTransfer31
