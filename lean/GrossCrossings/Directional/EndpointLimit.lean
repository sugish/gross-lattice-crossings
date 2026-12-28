import GrossCrossings.Directional.PrimeBump
import GrossCrossings.Directional.PrimeContrast
import GrossCrossings.Directional.ArrivalRealPrimes
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The endpoint obstruction for two simultaneous tests

The empirical centre can be arbitrary and need not be bounded. The
extended-real lower limit also covers unbounded second moments.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Filter Finset
open scoped Topology
noncomputable section

def radius (a b : ℝ) : ℝ := (Real.sqrt (4*a + 4*b + 1) - (2*a + 1))/2

theorem radius_spec {a b : ℝ} (ha : 0 ≤ a) (hb : a^2 < b) :
    0 < radius a b ∧ (a + radius a b)^2 = b - radius a b := by
  have hsq := Real.sq_sqrt (show 0 ≤ 4*a + 4*b + 1 by nlinarith)
  have hlt : 2*a+1 < Real.sqrt (4*a+4*b+1) := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2]
  unfold radius
  constructor
  · linarith
  · nlinarith

def ms (I : Finset ℕ) (g : ℕ → ℂ) : ℝ :=
  (∑ i ∈ I, ‖g i‖^2) / I.card

def mean (I : Finset ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ i ∈ I, g i) / I.card

def variance (I : Finset ℕ) (g : ℕ → ℂ) : ℝ :=
  ms I (fun i => g i - mean I g)


/-- The finite energy about a real two-coordinate centre. -/
def energy (I : Finset ℕ) (x y : ℕ → ℝ) (a b : ℝ) : ℝ :=
  (∑ i ∈ I, ((x i - a)^2 + (y i - b)^2)) / I.card

def error (I : Finset ℕ) (x y : ℕ → ℝ) (f g : ℕ → ℂ) : ℝ :=
  ms I (fun i => f i - ↑(x i)) + ms I (fun i => g i - ↑(y i))

theorem ms_nonneg (I : Finset ℕ) (g : ℕ → ℂ) : 0 ≤ ms I g :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem real_sq (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

private theorem scalar {q : ℝ} (hq : 0 < q) (h : q < 1) (x : ℝ) (g m : ℂ) :
    q * (x - m.re)^2 ≤ ‖g-m‖^2 + q / (1-q) * ‖g - ↑x‖^2 := by
  refine le_trans ?_ (add_le_add (real_sq (g-m))
    (mul_le_mul_of_nonneg_left (real_sq (g - ↑x))
      (div_nonneg hq.le (sub_pos.mpr h).le)))
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hd : 0 < 1-q := sub_pos.mpr h
  field_simp
  nlinarith only [sq_nonneg (g.re - m.re - q*(x - m.re))]

/-- Removing the mean is an L² contraction, including for complex data. -/
theorem variance_le_ms (I : Finset ℕ) (f : ℕ → ℂ) : variance I f ≤ ms I f := by
  by_cases hI : I = ∅
  · simp [variance, ms, hI]
  let m := mean I f
  have hsum : ∑ i ∈ I, f i = (I.card : ℂ)*m := by
    unfold m mean
    rw [mul_div_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hI))]
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
  have hs (i : ℕ) : ‖f i - m‖^2 =
      ‖f i‖^2 + ‖m‖^2 - (f i).re*(2*m.re) - (f i).im*(2*m.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  unfold variance ms
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ i ∈ I, ‖f i - m‖^2) ≤ _
  simp only [hs, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← sum_mul, hre, him]
  rw [Complex.sq_norm m, Complex.normSq_apply]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) (sq_nonneg m.re),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) (sq_nonneg m.im)]

theorem perturb (I : Finset ℕ) (x y : ℕ → ℝ) (f g : ℕ → ℂ) (m n : ℂ)
    {q : ℝ} (hq : 0 < q) (h : q < 1) :
    q * energy I x y m.re n.re ≤
      ms I (fun i => f i - m) + ms I (fun i => g i - n) + q / (1-q) * error I x y f g := by
  have hi (i : ℕ) : q * ((x i - m.re)^2 + (y i - n.re)^2) ≤
      ‖f i - m‖^2 + ‖g i - n‖^2 +
        q / (1-q) * (‖f i - ↑(x i)‖^2 + ‖g i - ↑(y i)‖^2) := by
    linarith only [scalar hq h (x i) (f i) m, scalar hq h (y i) (g i) n]
  unfold energy error ms
  simp only [← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hi i) (Nat.cast_nonneg _)

/-- Passing through a vanishing L² error. No boundedness of the energies,
the complex data or the centres is needed. -/
theorem transfer {I : ℝ → Finset ℕ} {x y : ℝ → ℕ → ℝ}
    {f g : ℝ → ℕ → ℂ} {b : ℝ} {l : ℝ → ℝ}
    (m n : ℝ → ℂ) (hb : 0 < b)
    (hl : Tendsto l atTop (𝓝 b))
    (he : Tendsto (fun P => error (I P) (x P) (y P) (f P) (g P)) atTop (𝓝 0))
    (h : ∀ᶠ P in atTop, l P ≤ energy (I P) (x P) (y P) (m P).re (n P).re) :
    (b : EReal) ≤ liminf (fun P =>
      ((ms (I P) (fun i => f P i - m P) + ms (I P) (fun i => g P i - n P) : ℝ) : EReal))
      atTop := by
  by_contra! hn
  obtain ⟨z, hz, hz'⟩ := EReal.lt_iff_exists_real_btwn.mp hn
  obtain ⟨q, hq, hq'⟩ := exists_between
    ((div_lt_one hb).mpr (max_lt (EReal.coe_lt_coe_iff.mp hz') hb))
  have hq0 : 0 < q := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hb.le) hq
  have hzq : z < q*b := lt_of_le_of_lt (le_max_left _ _) ((div_lt_iff₀ hb).mp hq)
  have ht : Tendsto (fun P => q * l P - q / (1-q) *
      error (I P) (x P) (y P) (f P) (g P)) atTop (𝓝 (q*b)) := by
    simpa only [mul_zero, sub_zero] using
      (hl.const_mul q).sub (he.const_mul (q / (1-q)))
  apply (not_le_of_gt (hz.trans (EReal.coe_lt_coe_iff.mpr hzq)))
  rw [← (EReal.tendsto_coe.mpr ht).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h] with P hP
  exact EReal.coe_le_coe (sub_le_iff_le_add.mpr <|
    (mul_le_mul_of_nonneg_left hP hq0.le).trans
      (perturb (I P) (x P) (y P) (f P) (g P) (m P) (n P) hq0 hq'))

open Arrival

theorem large_sample {P : ℝ} (hP : 8192 ≤ P) : 0 < ((dyadic P).card : ℝ) := by
  have hl := dyadic_lower hP
  by_contra! hh
  have hp : 0 < P := by linarith
  exact (not_le_of_gt (mul_pos (div_pos (Real.log_pos (by norm_num : (1:ℝ) < 4))
    (by norm_num : (0:ℝ) < 24)) hp)) (hl.trans
      (mul_nonpos_of_nonpos_of_nonneg hh (Real.log_nonneg (by linarith))))

/-- Restrict a power saving on all integers to the actual prime sample.
Only an elementary lower bound on its cardinality is used. -/
theorem on_primes {g : ℝ → ℕ → ℂ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ᶠ P in atTop, (∑ i ∈ Ioc ⌊P⌋₊ ⌊2*P⌋₊, ‖g P i‖^2) ≤ C * P^(1-δ)) :
    Tendsto (fun P => ms (dyadic P) (g P)) atTop (𝓝 0) := by
  let t := Real.log 4 / 24
  have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlim : Tendsto (fun P : ℝ => C/t * (Real.log P / P^δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.const_mul (C/t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun P => ms_nonneg _ _) ?_
  filter_upwards [h, eventually_ge_atTop (8192:ℝ)] with P hP hbig
  have hp : 0 < P := by linarith
  have hsub : dyadic P ⊆ Ioc ⌊P⌋₊ ⌊2*P⌋₊ := filter_subset _ _
  refine (div_le_div_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg ‖g P i‖).trans hP)
      (large_sample hbig).le).trans ?_
  rw [Real.rpow_sub hp, Real.rpow_one]
  have hc := large_sample hbig
  have hpδ := Real.rpow_pos_of_pos hp δ
  have he : t * P ≤ ((dyadic P).card : ℝ)*Real.log P := dyadic_lower hbig
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he hC]

end
end GrossCrossings.Directional.EndpointLimit
