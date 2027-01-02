import GrossCrossings.Directional.LensPlanner52
import GrossCrossings.Directional.LensObstruction47
import GrossCrossings.Directional.LensPowers32

/-!
# The remaining relative Euler input for the odd-prime power bound

The hypothesis SectionLift is the passage from an actual section of the
difference bundle to the integral and mod-p equations of v48, §§2–3.
It includes conjugating one factor to use the sum convention in those
equations. This file does not formalize the relative Thom or power operations.
The rest of the deduction uses the actual motion-planning definition of TC.
-/

namespace GrossCrossings.Directional.LensRelative52

open LensProfile31 LensCartan47 LensContradiction47 LensTwoCarriesGeneral47

/-- Coefficient range for degree K−1 on two copies of CP^(n−1). -/
def width (n k : ℕ) : ℕ := 2 * n - k - 1

/-- Needed reduced-power identities for one list of signed integral
coefficients. The input polynomial has monomials
(-1)^i h_i x^(n−1−i) y^(n−1−width+i).
Only the extreme coefficient of the power of index p is needed. -/
def Rows (p n k : ℕ) (h : ℕ → ℤ) : Prop :=
  (∀ i, i + (p - 1) ≤ width n k →
    P1Raw p (n - 1) (n - 1 - width n k) k (red p h) i) ∧
  (p * (p - 1) ≤ width n k →
    PpRaw p (n - 1) (n - 1 - width n k) k (red p h))

/-- The two reductions use the very same integer lifts as the mixed equation. -/
def Coefficients (p n k : ℕ) : Prop :=
  ∃ f g : ℕ → ℤ, Rows p n k f ∧ Rows p n k g ∧
    ∀ i, i < width n k → Lift p (n - 1) k f g i

/-- The outstanding geometric implication, recorded separately for each
source, group order and rank. No such implication is assumed as an axiom. -/
def SectionLift (p n k : ℕ) [NeZero p] : Prop :=
  LensSection36.HasSection p n k → Coefficients p n k

variable {p A : ℕ}

theorem power_width (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    width (p^A) (K p A) = p^(A-1) + p - 2 := by
  have hbase : p ≤ p^(A-1) := Nat.le_self_pow (by omega) _
  have hstep : p^(A-1) ≤ p^A :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  unfold width K
  omega

/-- A pure coefficient theorem, with no geometric hypothesis. -/
theorem no_coefficients (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    ¬ Coefficients p (p^A) (K p A) := by
  rintro ⟨f, g, ⟨hf, hs⟩, ⟨hg, _⟩, hm⟩
  have hsq : p^2 ≤ p^(A-1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpos : 0 < p^2 := pow_pos hp.pos 2
  rw [power_width h3 hA] at hf hs hg hm
  exact LensObstruction47.power hp h3 hA f g
    (fun i hi => hf i (by omega))
    (hs (by rw [Nat.mul_sub_left_distrib, mul_one, ← pow_two]; omega))
    (fun i hi => hg i (by omega)) hm

variable [NeZero p]

/-- Conditional only on the passage from a section to these coefficient
identities. The obstruction to open motion planning is formalized. -/
theorem power_lower (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A)
    (hs : SectionLift p (p^A) (K p A)) :
    ((4*p^A - 2*p^(A-1) - 2*p + 2 : ℕ) : ℕ∞) ≤ T p (p^A - 1) := by
  have ho := hp.odd_of_ne_two (by omega)
  have hn : ¬ LensSection36.HasSection p (p^A) (K p A) :=
    fun h => no_coefficients hp h3 hA (hs h)
  have hbound := LensPlanner52.lower_of_no_section ho hn
  rw [T, Nat.sub_add_cancel (show 1 ≤ p^A from pow_pos hp.pos A)]
  exact (ENat.natCast_le_natCast.mpr (by unfold K; omega)).trans hbound

/-- Additive version of the conditional jump bound, without subtraction
in the extended naturals. -/
theorem power_jump (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A)
    (hs : SectionLift p (p^A) (K p A)) :
    T p (p^A) ≤ T p (p^A - 1) + ((2*p^(A-1) + 2*p - 1 : ℕ) : ℕ∞) := by
  rw [LensPowers32.at_powers hp (hp.odd_of_ne_two (by omega)) A]
  refine le_trans ?_ (add_le_add (power_lower hp h3 hA hs) le_rfl)
  rw [← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- The conditional numerical instance at the first target in v47. -/
theorem five (hs : SectionLift 5 125 221) :
    (442 : ℕ∞) ≤ T 5 124 ∧ T 5 125 ≤ T 5 124 + 59 := by
  exact ⟨power_lower (A := 3) (by decide : Nat.Prime 5) (by decide) (by decide) hs,
    power_jump (A := 3) (by decide : Nat.Prime 5) (by decide) (by decide) hs⟩

#print axioms no_coefficients
#print axioms power_lower
#print axioms power_jump
#print axioms five

end GrossCrossings.Directional.LensRelative52
