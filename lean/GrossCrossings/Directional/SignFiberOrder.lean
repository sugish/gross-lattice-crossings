import GrossCrossings.Directional.SignFiberRounding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The order constraint at moving sample sizes

When the ratio 2^(r-1)/(m log m) has a finite limit and m grows,
the order r is below every fixed integer shift of m eventually.
The elementary bounds also give r/m → 0.
-/

namespace GrossCrossings.Directional.SignFiberOrder

open Real Filter Topology SignFiberRounding

variable {m r k : ℕ → ℕ} {d c : ℝ}

/-- The limit d need not be assumed positive. Even r = 0 is allowed. -/
theorem eventual_log_bound (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (2:ℝ)^(r n-1)/((m n:ℝ)*log (m n:ℝ))) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, (r n : ℝ) ≤ 1 + 3 * log (m n : ℝ) / log 2 := by
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop (d+1)),
    hd.eventually (gt_mem_nhds (show d < d+1 by linarith))] with n h₁ h₂ h₃
  have hm' := zero_lt_one.trans h₁
  have hlog := log_pos h₁
  have he : (2:ℝ)^(r n-1) ≤ (m n:ℝ)^3 := by
    calc
      _ ≤ (m n : ℝ) * ((m n:ℝ) * log (m n:ℝ)) :=
        (div_le_iff₀ (mul_pos hm' hlog)).mp (h₃.le.trans h₂)
      _ ≤ (m n : ℝ) * ((m n:ℝ) * (m n:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (log_le_self hm'.le) hm'.le) hm'.le
      _ = _ := by ring
  have hl := log_le_log (by positivity) he
  rw [log_pow, log_pow] at hl
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hr : (r n:ℝ) ≤ ((r n-1 : ℕ):ℝ) + 1 := by exact_mod_cast (by omega : r n ≤ r n-1+1)
  refine hr.trans ?_
  rw [add_comm, add_le_add_iff_left, le_div_iff₀ h2]
  norm_num at hl
  exact hl

theorem order_sublinear (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (2:ℝ)^(r n-1)/((m n:ℝ)*log (m n:ℝ))) atTop (𝓝 d)) :
    Tendsto (fun n => (r n : ℝ) / (m n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hu := (ht.const_div_atTop 1).add
    ((Real.tendsto_sqrt_atTop.comp ht).const_div_atTop (6 / log 2))
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hu
  filter_upwards [eventual_log_bound hm hd, ht.eventually (eventually_gt_atTop 0)] with n hn hmn
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hr := Real.sqrt_pos.mpr hmn
  have hlog := log_le_self hr.le
  rw [log_sqrt hmn.le] at hlog
  calc
    _ ≤ (1 + 3 * log (m n : ℝ) / log 2) / (m n:ℝ) :=
      div_le_div_of_nonneg_right hn hmn.le
    _ ≤ (1 + 6 * √(m n : ℝ) / log 2) / (m n:ℝ) :=
      div_le_div_of_nonneg_right
        (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) h2.le)) hmn.le
    _ = 1 / (m n:ℝ) + (6 / log 2) / √(m n:ℝ) := by
      field_simp
      nlinarith [Real.sq_sqrt hmn.le]

/-- The observation may vary on a larger scale than a bounded shift. -/
theorem order_le_comparable (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (2:ℝ)^(r n-1)/((m n:ℝ)*log (m n:ℝ))) atTop (𝓝 d))
    (hc : 0 < c) (hk : ∀ᶠ n in atTop, c ≤ (k n : ℝ) / (m n : ℝ)) :
    ∀ᶠ n in atTop, r n ≤ k n := by
  filter_upwards [(order_sublinear hm hd).eventually (gt_mem_nhds hc),
    hm.eventually (eventually_gt_atTop 0), hk] with n hn hp hkn
  have h := (div_le_div_iff_of_pos_right (show (0:ℝ) < m n by exact_mod_cast hp)).mp
    (hn.le.trans hkn)
  exact_mod_cast h

theorem order_le_shift (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (2:ℝ)^(r n-1)/((m n:ℝ)*log (m n:ℝ))) atTop (𝓝 d)) (j : ℤ) :
    ∀ᶠ n in atTop, r n ≤ shift (m n) j := by
  refine order_le_comparable (k := fun n => shift (m n) j) hm hd
    (by norm_num : (0:ℝ) < 1/2) ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (2 * (-j).toNat))] with n hn
  have h : m n ≤ 2 * shift (m n) j := by unfold shift; omega
  have h' : (m n:ℝ) ≤ 2 * (shift (m n) j:ℝ) := by exact_mod_cast h
  rw [le_div_iff₀ (show (0:ℝ) < m n by exact_mod_cast (by omega : 0 < m n))]
  linarith

end GrossCrossings.Directional.SignFiberOrder
