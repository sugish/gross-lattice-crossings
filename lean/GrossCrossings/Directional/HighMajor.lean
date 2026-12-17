import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Four bounds for the additive test near rational centres

All quantities denote logarithmic exponents, before subpower losses.
The parameters u,w,m correspond to U,W,M. The analytic estimates
(2)–(5), including the divisor average in (5), are inputs. The two
exponents of M in cost account for Cauchy and the number of k.
-/

namespace GrossCrossings.Directional.HighMajor
noncomputable section

def Q : ℝ := 1 / 2
def R : ℝ := 1 / 8
def K : ℝ := 1 / 8
def T : ℝ := 250125 / 1000000
def H : ℝ := 249875 / 1000000
def X (u : ℝ) : ℝ := u - T
def Y (u : ℝ) : ℝ := 1 - u - T

def tolerance (u w m : ℝ) : ℝ := max (w + X u - Q) (m - Y u)
def copies (u w : ℝ) : ℝ := max 0 (Q - w - Y u)

/-- The two bounds for D_*² from (2). -/
def short (w : ℝ) : ℝ := Q - w
def long (w m : ℝ) : ℝ := m + 2 * (Q - w - H) + H - R

/-- Multiplicities (3), (4), and (5) after averaging over k. -/
def arc3 (u w : ℝ) : ℝ := w + max 0 (w + Q - (1 - u)) + copies u w
def arc4 (u w m : ℝ) : ℝ :=
  copies u w + max (max m w) (K + w + tolerance u w m / 2)
def arc5 (u w m : ℝ) : ℝ :=
  K + copies u w + max 0 (w + tolerance u w m)

/-- Squared relative cost of one block of k and W. -/
def cost (u w m d arc : ℝ) : ℝ :=
  2 * m + d - 4995 / 10000 + w - K - X u + arc

theorem first {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hw : w ≤ 415 / 10000) :
    cost u w m (short w) (arc3 u w) ≤ -(75 / 100000) := by
  unfold cost short arc3 copies X Y K T Q
  simp only [add_max, max_add, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem second {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hlo : 415 / 10000 ≤ w) (hhi : w ≤ 833 / 10000) :
    tolerance u w m ≤ -(166825 / 1000000) ∧
    cost u w m (short w) (arc4 u w m) ≤ -(6625 / 10000000) := by
  have hd : tolerance u w m ≤ -(166825 / 1000000) := by
    unfold tolerance X Y Q T
    exact max_le (by linarith) (by linarith)
  refine ⟨hd, ?_⟩
  have hc : copies u w = Q - w - Y u := by
    unfold copies Q Y T
    exact max_eq_right (by linarith)
  unfold cost short arc4
  rw [hc, max_eq_right (show m ≤ w by linarith)]
  unfold X Y K T Q
  rw [add_max, add_max, max_le_iff]
  constructor <;> linarith

theorem third {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hlo : 833 / 10000 ≤ w) (hhi : w ≤ 1665 / 10000) :
    cost u w m (short w) (arc5 u w m) ≤ -(55 / 100000) := by
  unfold cost short arc5 copies tolerance X Y K T Q
  simp only [add_max, max_add, max_le_iff]
  repeat' first | constructor | linarith

theorem fourth {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hlo : 1665 / 10000 ≤ w) (hhi : w ≤ T) :
    cost u w m (long w m) (arc5 u w m) ≤ -(125 / 100000) := by
  unfold T at hhi
  unfold cost long arc5 copies tolerance X Y K T Q H R
  simp only [add_max, max_add, max_le_iff]
  repeat' first | constructor | linarith

/-- Supporting exponent comparisons for the choices in (2)–(5). -/
theorem scales {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hlo : 0 ≤ w) (hhi : w ≤ T) :
    X u + Y u = 2 * H ∧ tolerance u w m ≤ 0 ∧ m < short w ∧
    R - T < 0 ∧ R + m + T - w - Q < 0 ∧
    (w ≤ 833 / 10000 → 42225 / 1000000 ≤ Q - w - Y u) ∧
    (415 / 10000 ≤ w → tolerance u w m + (1 - u) - w - Q ≤ -(2 * R)) ∧
    (1665 / 10000 ≤ w → 1255 / 10000 ≤ w - m ∧ Q - H - R < w - m) := by
  unfold T at hhi
  unfold tolerance X Y H T R short Q
  refine ⟨?_, max_le ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · intro hw
    linarith
  · intro hw
    rw [max_add, ← max_sub_sub_right, ← max_sub_sub_right, max_le_iff]
    constructor <;> linarith
  · intro hw
    constructor <;> linarith

def block (u w m : ℝ) : ℝ :=
  if w < 415 / 10000 then cost u w m (short w) (arc3 u w)
  else if w < 833 / 10000 then cost u w m (short w) (arc4 u w m)
  else if w < 1665 / 10000 then cost u w m (short w) (arc5 u w m)
  else cost u w m (long w m) (arc5 u w m)

/-- The square root leaves room for subpower losses at the target 1/4000. -/
theorem uniform {u w m : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hm : m ≤ 41 / 1000) (hw : w ≤ T) :
    block u w m ≤ -(55 / 100000) ∧
    block u w m / 2 ≤ -(275 / 1000000) ∧ block u w m / 2 < -(1 / 4000) := by
  have h : block u w m ≤ -(55 / 100000) := by
    unfold block
    split_ifs with h₁ h₂ h₃
    · linarith [first hl hu hm h₁.le]
    · linarith [(second hl hu hm (le_of_not_gt h₁) h₂.le).2]
    · exact third hl hu hm (le_of_not_gt h₂) h₃.le
    · linarith [fourth hl hu hm (le_of_not_gt h₃) hw]
  exact ⟨h, by linarith, by linarith⟩

/-- Values on the closures of the four ranges. In the first two, the
right endpoint is a limiting value for the indicated formula. -/
theorem endpoints :
    (let u : ℝ := 1 / 2
     let m : ℝ := 41 / 1000
     let w : ℝ := 415 / 10000
     cost u w m (short w) (arc3 u w) = -(75 / 100000)) ∧
    (let u : ℝ := 1 / 2
     let m : ℝ := 41 / 1000
     let w : ℝ := 833 / 10000
     cost u w m (short w) (arc4 u w m) = -(6625 / 10000000)) ∧
    block (1 / 2) (833 / 10000) (41 / 1000) = -(55 / 100000) ∧
    block (1 / 2) (1665 / 10000) (41 / 1000) = -(125 / 100000) := by
  norm_num [block, cost, arc3, arc4, arc5, short, long, tolerance,
    copies, X, Y, K, Q, H, T, R, max_def]

end
end GrossCrossings.Directional.HighMajor
