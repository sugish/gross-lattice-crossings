import PartialBound
import PrimePowers
import AbelPrime
import TailObservable

/-!
# From progression sums of von Mangoldt weights to the Gross tail

The transfer on the fluctuation scale uses only a power bound for the
extra prime powers in these four classes. The ordinary prime-count upper
bound is separate and takes a weighted upper bound as its only input.
All upper cutoffs are strict, including at integers.
-/

noncomputable section
namespace PrimeTransfer

open MeasureTheory Filter Asymptotics GrossCrossings.Directional.Tail
open scoped Topology

def psiDev (a : ℕ) (y : ℝ) : ℝ := PrimePowers.psi a ⌈y⌉₊ - y / 8

def psiModel (a : ℕ) (y : ℝ) : ℝ :=
  psiDev a y / Real.log y + (∫ t in (2:ℝ)..y, psiDev a t / (t * Real.log t ^ 2)) +
    1 / (4 * Real.log 2)

def model (u : ℝ) : ℝ :=
  u * Real.exp (-u/2) * (psiModel 13 (3*Real.exp u) + psiModel 17 (Real.exp u) +
    psiModel 19 (5*Real.exp u) + psiModel 23 (25*Real.exp u))

lemma theta_eq (a : ℕ) (y : ℝ) :
    AbelPrime.theta a y = PrimePowers.theta a ⌈y⌉₊ := by
  simp only [AbelPrime.theta, AbelPrime.primes, Finset.sum_filter, PrimePowers.theta,
    and_comm]

lemma psi_integrable (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable (fun t => psiDev a t / (t * Real.log t ^ 2)) volume 2 y :=
  AbelPrime.centered_sum_int
    (fun n => if n % 24 = a then ArithmeticFunction.vonMangoldt n else 0) hy

/-- Signed difference, so the formula has the same orientation as the target. -/
def rem (a : ℕ) (y : ℝ) := AbelPrime.theta a y - PrimePowers.psi a ⌈y⌉₊

theorem difference (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (piLT a y : ℝ) - AbelPrime.Li y / 8 - psiModel a y =
      rem a y / Real.log y + (∫ t in (2:ℝ)..y, rem a t / (t * Real.log t ^ 2)) := by
  have he : (fun t => rem a t / (t * Real.log t ^ 2)) =
      fun t => (AbelPrime.theta a t - t / 8) / (t * Real.log t ^ 2) -
        psiDev a t / (t * Real.log t ^ 2) := by
    funext t
    unfold rem psiDev
    ring
  rw [AbelPrime.centered a hy, psiModel, he,
    intervalIntegral.integral_sub (AbelPrime.centered_int a hy) (psi_integrable a hy)]
  unfold rem psiDev
  ring

theorem transfer (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun y : ℝ => (piLT a y : ℝ) - AbelPrime.Li y / 8 - psiModel a y)
      =o[atTop] (fun y => Real.sqrt y / Real.log y) := by
  have h : ∀ t : ℝ, 2 ≤ t → |rem a t| ≤ 4 * (Real.log 4 + 4) * t ^ (1/3 : ℝ) := by
    intro t ht
    rw [rem, theta_eq, abs_sub_comm, one_div]
    exact PrimePowers.real_bound a ha ht
  refine (PartialBound.power_transfer_isLittleO (by positivity) h).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy using (difference a hy).symm

/-- A row in the logarithmic variable, including its scale factor. -/
theorem scaled (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (d : ℝ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) *
      ((piLT a (d * Real.exp u) : ℝ) - AbelPrime.Li (d * Real.exp u) / 8 -
        psiModel a (d * Real.exp u))) atTop (𝓝 0) := by
  have hd' : 0 < d := by linarith
  have hs := Real.sqrt_pos.2 hd'
  have H : Tendsto (fun u => d * Real.exp u) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hd'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha' := H.eventually ((transfer a ha).def
    (show 0 < ε / (2 * Real.sqrt d) by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ), ha'] with u hu h
  have hlog : u ≤ Real.log (d * Real.exp u) := by
    rw [Real.log_mul hd'.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact le_add_of_nonneg_left (Real.log_nonneg hd)
  have hl := hu.trans_le hlog
  have he : Real.sqrt (d * Real.exp u) = Real.sqrt d * Real.exp (u/2) := by
    rw [Real.sqrt_mul hd'.le, Real.sqrt_eq_rpow (Real.exp u), ← Real.exp_mul]
    ring_nf
  simp only [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ Real.sqrt (d * Real.exp u) / Real.log (d * Real.exp u) by positivity)] at h
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < u * Real.exp (-u/2))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [he, neg_div, Real.exp_neg]
  have hex := Real.exp_pos (u/2)
  calc
    _ = ε / 2 * (u / Real.log (d * Real.exp u)) := by field_simp
    _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) ((div_le_one hl).mpr hlog)
    _ < ε := by linarith

lemma adjustment_limit (m : ℝ → ℕ) :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) * GrossTail24.adjustment (m u))
      atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u * Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr' ?_
    filter_upwards with u
    rw [Real.rpow_one, show -(1/2:ℝ) * u = -u/2 by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact mul_nonneg (by positivity) (GrossTail24.adjustmentBounds _).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact mul_le_of_le_one_right (by positivity) (GrossTail24.adjustmentBounds _).2

/-- No input about zeros, their independence, or a prime-count estimate. -/
theorem observable :
    Tendsto (fun u => TailObservable.Y u - model u) atTop (𝓝 0) := by
  have h := ((((scaled 13 (by decide) 3 (by norm_num)).add
    (scaled 17 (by decide) 1 le_rfl)).add (scaled 19 (by decide) 5 (by norm_num))).add
    (scaled 23 (by decide) 25 (by norm_num))).sub
      (adjustment_limit (fun u => piLT 17 (25 * Real.exp u / 7) - piLT 17 (Real.exp u)))
  simp only [one_mul, zero_add, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun u => ?_)
  change _ = TailObservable.Y u - model u
  rw [TailObservable.Y, TailObservable.E, GrossTail24.lawIdentity, model]
  unfold TailObservable.li AbelPrime.Li
  ring

lemma psi_mono (a : ℕ) : Monotone (PrimePowers.psi a) := by
  intro n m hnm
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
  intro j _ _
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- A bound at infinity extends to the whole range y ≥ 2. Ceiling cutoffs
are bounded on finite intervals by monotonicity, without continuity. -/
theorem global_bound (a : ℕ)
    (h : psiDev a =O[atTop] (fun y => Real.sqrt y * Real.log y ^ 2)) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → |psiDev a t| ≤ C * Real.sqrt t * Real.log t ^ 2 := by
  obtain ⟨C, _, hc⟩ := isBigO_iff'.mp h
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  let B := PrimePowers.psi a ⌈X⌉₊ + |X| / 8
  refine ⟨max C (B / Real.log 2 ^ 2), ?_⟩
  intro t ht
  have hl := AbelPrime.log_pos ht
  have ht₀ : 0 ≤ t := by linarith
  by_cases hx : X ≤ t
  · have he := hX t hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt t * Real.log t ^ 2), ← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · have htX := (lt_of_not_ge hx).le
    have hpt : 0 ≤ PrimePowers.psi a ⌈t⌉₊ := by
      simpa [PrimePowers.psi] using (psi_mono a (Nat.zero_le ⌈t⌉₊))
    have hptX : PrimePowers.psi a ⌈t⌉₊ ≤ PrimePowers.psi a ⌈X⌉₊ :=
      psi_mono a (Nat.ceil_mono htX)
    have hb : |psiDev a t| ≤ B := by
      unfold psiDev B
      refine (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hpt]) ?_)
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ t / 8)]
      exact div_le_div_of_nonneg_right (htX.trans (le_abs_self X)) (by norm_num)
    have hb' := (abs_nonneg _).trans hb
    have hs : 1 ≤ Real.sqrt t := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ t by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt := Real.log_le_log (by norm_num) ht
    calc
      _ ≤ B := hb
      _ = B / Real.log 2 ^ 2 * 1 * Real.log 2 ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul (le_max_right _ _) hs zero_le_one
          (le_trans (by positivity) (le_max_right _ _)))
        (pow_le_pow_left₀ hl2.le hlt _) (by positivity)
        (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (Real.sqrt_nonneg _))

/-- The only input to this bound on ordinary prime counts is the weighted
estimate in the indicated residue class. -/
theorem prime_isBigO (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (h : psiDev a =O[atTop] (fun y => Real.sqrt y * Real.log y ^ 2)) :
    (fun y => (piLT a y : ℝ) - AbelPrime.Li y / 8) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) := by
  have hsmall : (fun y => Real.sqrt y / Real.log y) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with y hy
    have hl : 0 < Real.log y := zero_lt_one.trans_le hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt y / Real.log y), abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt y * Real.log y), one_mul]
    exact (div_le_self (by positivity) hy).trans
      (le_mul_of_one_le_right (by positivity) hy)
  have hm : psiModel a =O[atTop] (fun y => Real.sqrt y * Real.log y) :=
    PartialBound.transfer_isBigO (global_bound a h)
  have hd := (transfer a ha).isBigO.trans hsmall
  exact (hd.add hm).congr_left (fun y => sub_add_cancel _ _)

end PrimeTransfer
end

#print axioms PrimeTransfer.theta_eq
#print axioms PrimeTransfer.psi_integrable
#print axioms PrimeTransfer.difference
#print axioms PrimeTransfer.transfer
#print axioms PrimeTransfer.scaled
#print axioms PrimeTransfer.adjustment_limit
#print axioms PrimeTransfer.observable
#print axioms PrimeTransfer.psi_mono
#print axioms PrimeTransfer.global_bound
#print axioms PrimeTransfer.prime_isBigO
