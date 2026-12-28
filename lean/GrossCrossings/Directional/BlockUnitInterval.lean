import GrossCrossings.Directional.BlockUnit
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integer progressions in a half-open real interval

The estimates allow negative endpoints, an empty interval, or a period
larger than its length. The bound is uniform in the residue.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset
noncomputable section

/-- The class v modulo m in the interval (l,r]. -/
def progression (l r : ℝ) (m v : ℤ) : Finset ℤ :=
  (Ioc ⌊l⌋ ⌊r⌋).filter fun n => n ≡ v [ZMOD m]

variable {l r : ℝ} {m : ℤ}

theorem mem_progression {v n : ℤ} :
    n ∈ progression l r m v ↔ (l < n ∧ (n:ℝ) ≤ r) ∧ n ≡ v [ZMOD m] := by
  rw [progression, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor]

theorem progression_card (l r : ℝ) (hm : 0 < m) (v : ℤ) :
    #(progression l r m v) = (⌊(r-v)/m⌋ - ⌊(l-v)/m⌋).toNat := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have mem (t : ℤ) :
      t ∈ Ioc ⌊(l-v)/m⌋ ⌊(r-v)/m⌋ ↔ v + m*t ∈ progression l r m v := by
    rw [mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hp, le_div_iff₀ hp,
      mem_progression, and_iff_left (show v + m*t ≡ v [ZMOD m] from
        Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩)]
    push_cast
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  rw [← Int.card_Ioc]
  symm
  apply card_bij (fun t _ => v + m*t) (fun t ht => (mem t).mp ht)
  · intro t _ k _ he
    exact mul_left_cancel₀ hm.ne' (add_left_cancel he)
  · intro n hn
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (mem_progression.mp hn).2.symm
    have he : v + m*k = n := by omega
    exact ⟨k, (mem k).mpr (he.symm ▸ hn), he⟩

theorem progression_error (hl : l ≤ r) (hm : 0 < m) (v : ℤ) :
    |(#(progression l r m v) : ℝ) - (r-l)/m| ≤ 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hl (v:ℝ)) hp.le)
  rw [progression_card _ _ hm,
    ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (sub_nonneg.mpr ht), Int.cast_sub,
    show (r-l)/m = (r-v)/m - (l-v)/m by ring]
  have h₁ := Int.floor_le ((r-(v:ℝ))/m)
  have h₂ := Int.floor_le ((l-(v:ℝ))/m)
  have h₃ := Int.lt_floor_add_one ((r-(v:ℝ))/m)
  have h₄ := Int.lt_floor_add_one ((l-(v:ℝ))/m)
  rw [abs_le]
  constructor <;> linarith

end
end GrossCrossings.Directional.BlockUnit
