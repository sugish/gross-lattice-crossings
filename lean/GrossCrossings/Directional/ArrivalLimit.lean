import GrossCrossings.Directional.ArrivalPadded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Vanishing dyadic prime proportion below the first-arrival scale

A separate application must supply integer witnesses and a lower bound
for the population of primes in the interval. Neither Haar uniformity nor
a lower bound on the window width is needed for this implication.
-/

namespace GrossCrossings.Directional.Arrival
open Real Filter
open scoped Topology
noncomputable section

theorem volume_identity {P h : ℝ} (hp : 0 ≤ P) (hh : 0 ≤ h) :
    P * (√h)^7 = (P^(2/7:ℝ) * h)^(7/2:ℝ) := by
  rw [Real.mul_rpow (by positivity) hh, ← Real.rpow_mul hp, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hh]
  norm_num

theorem root_scale {P : ℝ} (hp : 0 ≤ P) :
    (P^(1/60:ℝ))^60 = P := by
  rw [← Real.rpow_mul_natCast hp]
  norm_num

theorem root_loss {P : ℝ} (hp : 0 ≤ P) :
    (P^(1/60:ℝ))^3 = P^(1/20:ℝ) := by
  rw [← Real.rpow_mul_natCast hp]
  norm_num

/-- Conditional only on arithmetic input in the form of a ternary
witness for each counted prime and the lower estimate on the number
of all primes. The threshold is h = o(P^(-2/7)). -/
theorem vanishing_proportion {ι : Type*} {l : Filter ι}
    {P H : ι → ℝ} {S A : ι → Finset ℕ} {C c : ℝ}
    (hc : 1 ≤ C) (hc' : 0 < c) (hP : Tendsto P l atTop)
    (hn : ∀ᶠ i in l, 0 ≤ H i)
    (hsmall : Tendsto (fun i => P i ^ (2/7:ℝ) * H i) l (𝓝 0))
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, p.Prime ∧ P i < p ∧ (p:ℝ) ≤ 2*P i)
    (hw : ∀ᶠ i in l, ∀ p ∈ S i, Witness C (√(H i)) p)
    (ha : ∀ᶠ i in l, c * P i ≤ ((A i).card : ℝ) * Real.log (P i)) :
    Tendsto (fun i => ((S i).card : ℝ) / (A i).card) l (𝓝 0) := by
  have hv : Tendsto (fun i => P i * (√(H i))^7) l (𝓝 0) := by
    have h := hsmall.rpow_const (.inr (by norm_num : 0 ≤ (7/2:ℝ)))
    rw [Real.zero_rpow (by norm_num : (7/2:ℝ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [hP.eventually_ge_atTop 0, hn] with i hi hj
    exact (volume_identity hi hj).symm
  have he : Tendsto (fun i => (P i ^ (1/20:ℝ))⁻¹) l (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/20:ℝ))).comp hP).inv_tendsto_atTop
  have hb := (hv.add he).const_mul (900*(12*C)^6/c)
  rw [zero_add,mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hb
  have hu : Tendsto (fun i => P i ^ (1/60:ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/60:ℝ))).comp hP
  filter_upwards [hP.eventually_ge_atTop 1,hu.eventually_ge_atTop (126^3),
    hn,hsmall.eventually (gt_mem_nhds zero_lt_one),hp,hw,ha] with i hi hui hn' hs hpi hwi hai
  have h0 : 0 ≤ P i := zero_le_one.trans hi
  have h1 : 1 ≤ P i ^ (2/7:ℝ) := Real.one_le_rpow hi (by norm_num)
  have hh : H i ≤ 1 := (le_mul_of_one_le_left hn' h1).trans (le_of_lt hs)
  have hd : √(H i) ≤ 1 := by simpa using Real.sqrt_le_sqrt hh
  have h := padded_fraction hc hui (root_scale h0) (Real.sqrt_nonneg _) hd hpi hwi hc' hai
  rw [root_loss h0] at h
  exact h

end
end GrossCrossings.Directional.Arrival
