import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the prime number theorem to shifted prime sequences

The external input is the classical PNT for the inclusive prime count.
The real-variable formulation in `of_equivalent` matches `pi_alt'` of
PNT+ (PrimeNumberTheoremAnd/Consequences.lean). This file imports
only Mathlib. The index shift is fixed but arbitrary, including 0 and 1.
-/

namespace GrossCrossings.Directional.SignFiberPNT

open Filter Topology Real Asymptotics

/-- Prime number theorem at natural arguments, counting primes ≤ n. -/
def PNT : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * log n / (n : ℝ)) atTop (𝓝 1)

/-- The real-variable asymptotic implies the natural-argument PNT. -/
theorem of_equivalent (h : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x => x / log x)) : PNT := by
  have hh : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (log_pos hx).ne'
  have he := (isEquivalent_iff_tendsto_one hh).mp h
  have hm : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine (he.comp hm).congr' ?_
  filter_upwards with i
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast, div_div_eq_mul_div]

/-- Dropping the first a primes. In particular q 0 starts at two and q 1 at three. -/
noncomputable def q (a i : ℕ) : ℕ := Nat.nth Nat.Prime (i + a)

theorem count_q (a i : ℕ) : Nat.primeCounting (q a i) = i + a + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (i + a)

theorem strictMono_q (a : ℕ) : StrictMono (q a) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (strictMono_id.add_const a)

theorem q_gt_one (a i : ℕ) : (1:ℝ) < q a i := by
  exact_mod_cast (Nat.prime_nth_prime (i + a)).one_lt

/-- Apply PNT at the shifted primes, removing the fixed shift from the count. -/
theorem count_limit (h : PNT) (a : ℕ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) * log (q a i) / (q a i : ℝ)) atTop (𝓝 1) := by
  unfold PNT at h
  have hp := h.comp (strictMono_q a).tendsto_atTop
  have hm : Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun i : ℕ => 1 + (a:ℝ) / ((i : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hm.const_div_atTop a).const_add 1
  have hu := hp.div ht (by norm_num)
  rw [div_one] at hu
  refine hu.congr' ?_
  filter_upwards with i
  change (Nat.primeCounting (q a i) : ℝ) * log (q a i) / q a i / (1 + (a:ℝ) / ((i : ℝ) + 1)) = _
  simp only [count_q, Nat.cast_add, Nat.cast_one]
  have hi : 0 < 1 + (a:ℝ) / ((i : ℝ) + 1) := by positivity
  have hq := q_gt_one a i
  have hq' : (0:ℝ) < q a i := zero_lt_one.trans hq
  field_simp
  ring

/-- Taking logs in the previous ratio changes the main term by o(log q). -/
theorem log_limit (h : PNT) (a : ℕ) :
    Tendsto (fun i : ℕ => log ((i:ℝ) + 1) / log (q a i)) atTop (𝓝 1) := by
  have hm : Tendsto (fun i => (q a i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (strictMono_q a).tendsto_atTop
  have ht : Tendsto (fun i => log (q a i)) atTop atTop := tendsto_log_atTop.comp hm
  have hl : Tendsto (fun i => log (log (q a i)) / log (q a i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have hc := ((count_limit h a).log (by norm_num)).div_atTop ht
  have hu := (hc.sub hl).add_const 1
  rw [sub_zero, zero_add] at hu
  refine hu.congr' ?_
  filter_upwards with i
  have hq : (0:ℝ) < q a i := zero_lt_one.trans (q_gt_one a i)
  have hℓ := log_pos (q_gt_one a i)
  rw [log_div (by positivity) hq.ne', log_mul (by positivity) hℓ.ne']
  field_simp
  ring

/-- The shifted nth prime at the common scale (i+1) log (i+1). -/
theorem nth_limit (h : PNT) (a : ℕ) :
    Tendsto (fun i : ℕ => (q a i : ℝ) / (((i : ℝ) + 1) * log ((i : ℝ) + 1)))
      atTop (𝓝 1) := by
  have hu := ((count_limit h a).mul (log_limit h a)).inv₀ (by norm_num)
  rw [mul_one, inv_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hq : (0:ℝ) < q a i := zero_lt_one.trans (q_gt_one a i)
  have hℓ := log_pos (q_gt_one a i)
  have hℓ' := log_pos (show 1 < (i:ℝ) + 1 by
    have : (0:ℝ) < i := Nat.cast_pos.mpr hi
    linarith)
  field_simp

end GrossCrossings.Directional.SignFiberPNT
