import Mathlib

/-!
# A moving exponential cutoff on a translated interval

Each frequency turns on only once. Each ordered pair therefore contributes
one interval, possibly empty. The estimates below are uniform in the left
endpoint and keep coincident and arbitrarily close ordinates.
-/

noncomputable section

namespace BinTail

open ComplexConjugate MeasureTheory Set

def wave (γ u : ℝ) : ℂ := Complex.exp (Complex.I * γ * u)

@[simp] lemma norm_wave (γ u : ℝ) : ‖wave γ u‖ = 1 := by
  rw [wave, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

lemma wave_pair (γ ν u : ℝ) : wave γ u * conj (wave ν u) = wave (γ - ν) u := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

/-- One interval, no lower bound required on its length. -/
lemma wave_length (γ A B : ℝ) :
    ‖∫ u in Icc A B, wave γ u‖ ≤ max (B - A) 0 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_wave, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one, le_refl]

lemma wave_separation {γ : ℝ} (hγ : γ ≠ 0) (A B : ℝ) :
    ‖∫ u in Icc A B, wave γ u‖ ≤ 2 / |γ| := by
  by_cases h : A ≤ B
  · have hc : Complex.I * (γ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hγ)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    unfold wave
    rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le (wave γ B) (wave γ A)).trans (by norm_num)
  · rw [Icc_eq_empty h, setIntegral_empty, norm_zero]
    positivity

def component (b : ℝ → ℂ) (γ u : ℝ) : ℂ :=
  if Real.log |γ| ≤ u then b γ * wave γ u else 0

def moving (s : Finset ℝ) (b : ℝ → ℂ) (u : ℝ) : ℂ := ∑ γ ∈ s, component b γ u

/-- At nonnegative times this includes exactly the frequencies up to exp u. -/
theorem moving_eq (s : Finset ℝ) (b : ℝ → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    moving s b u = ∑ γ ∈ s with |γ| ≤ Real.exp u, b γ * wave γ u := by
  rw [moving, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases h : γ = 0
  · simp [component, h, hu, (Real.exp_pos u).le]
  · simp only [component, Real.log_le_iff_le_exp (abs_pos.mpr h)]

def start (γ ν : ℝ) : ℝ := max (Real.log |γ|) (Real.log |ν|)

def pair (b : ℝ → ℂ) (γ ν : ℝ) : ℝ → ℂ :=
  (Ici (start γ ν)).indicator fun u => (b γ * conj (b ν)) * wave (γ - ν) u

lemma pair_eq (b : ℝ → ℂ) (γ ν u : ℝ) :
    pair b γ ν u = component b γ u * conj (component b ν u) := by
  simp only [pair, start, indicator, mem_Ici, max_le_iff, component]
  by_cases hγ : Real.log |γ| ≤ u <;> by_cases hν : Real.log |ν| ≤ u <;>
    simp [hγ, hν, ← wave_pair, -Real.log_abs]
  ring

lemma pair_integrable (b : ℝ → ℂ) (γ ν U B : ℝ) :
    IntegrableOn (pair b γ ν) (Icc U B) := by
  exact (Continuous.integrableOn_Icc (by unfold wave; fun_prop :
    Continuous (fun u : ℝ => b γ * conj (b ν) * wave (γ - ν) u))).indicator measurableSet_Ici

theorem pair_integral (b : ℝ → ℂ) (γ ν U B : ℝ) :
    (∫ u in Icc U B, pair b γ ν u) =
      b γ * conj (b ν) * ∫ u in Icc (max U (start γ ν)) B, wave (γ - ν) u := by
  have hi : Icc U B ∩ Ici (start γ ν) = Icc (max U (start γ ν)) B := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
    tauto
  unfold pair
  rw [setIntegral_indicator measurableSet_Ici, hi, integral_const_mul]

lemma product_eq (s : Finset ℝ) (b : ℝ → ℂ) (u : ℝ) :
    ((‖moving s b u‖ ^ 2 : ℝ) : ℂ) = ∑ γ ∈ s, ∑ ν ∈ s, pair b γ ν u := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', moving, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, pair_eq]

theorem square_integral (s : Finset ℝ) (b : ℝ → ℂ) (U B : ℝ) :
    ((∫ u in Icc U B, ‖moving s b u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ s, ∑ ν ∈ s, ∫ u in Icc U B, pair b γ ν u := by
  rw [← integral_complex_ofReal]
  simp_rw [product_eq]
  rw [integral_finsetSum s (fun γ _ =>
    integrable_finsetSum s (fun ν _ => pair_integrable b γ ν U B))]
  exact Finset.sum_congr rfl fun γ _ =>
    integral_finsetSum s (fun ν _ => pair_integrable b γ ν U B)

theorem pair_near (b : ℝ → ℂ) (γ ν U : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ u in Icc U (U + L), pair b γ ν u‖ ≤ ‖b γ‖ * ‖b ν‖ * L := by
  rw [pair_integral, norm_mul, norm_mul, RCLike.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (wave_length _ _ _).trans (max_le ?_ hL)
  linarith [le_max_left U (start γ ν)]

theorem pair_far (b : ℝ → ℂ) {γ ν : ℝ} (hne : γ ≠ ν) (U L : ℝ) :
    ‖∫ u in Icc U (U + L), pair b γ ν u‖ ≤ ‖b γ‖ * ‖b ν‖ * (2 / |γ - ν|) := by
  rw [pair_integral, norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (wave_separation (sub_ne_zero.mpr hne) _ _) (by positivity)


/-- Unit frequency bins. -/
def slot (γ : ℝ) : ℤ := ⌊γ⌋

def distance (n m : ℤ) : ℝ := |(n : ℝ) - m|

def kernel (L : ℝ) (n m : ℤ) : ℝ := if distance n m < 2 then L else 4 / distance n m

lemma kernel_nonneg {L : ℝ} (hL : 0 ≤ L) (n m : ℤ) : 0 ≤ kernel L n m := by
  unfold kernel distance
  split <;> positivity

/-- Separation follows from bin membership, with no assumption about minimum zero spacing. -/
lemma slot_gap (γ ν : ℝ) : distance (slot γ) (slot ν) ≤ |γ - ν| + 1 := by
  unfold distance slot
  have hγ := Int.floor_le γ
  have hγ' := Int.lt_floor_add_one γ
  have hν := Int.floor_le ν
  have hν' := Int.lt_floor_add_one ν
  rw [abs_le]
  constructor <;> linarith [le_abs_self (γ - ν), neg_le_abs (γ - ν)]

lemma pair_kernel (b : ℝ → ℂ) (γ ν U : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ u in Icc U (U + L), pair b γ ν u‖ ≤ ‖b γ‖ * ‖b ν‖ * kernel L (slot γ) (slot ν) := by
  unfold kernel
  split
  · exact pair_near b γ ν U hL
  · rename_i h
    have hd : 2 ≤ distance (slot γ) (slot ν) := le_of_not_gt h
    have hg : 0 < |γ - ν| := by linarith [slot_gap γ ν]
    refine (pair_far b (sub_ne_zero.mp (abs_pos.mp hg)) U L).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hg (by linarith : 0 < distance (slot γ) (slot ν))]
    linarith [slot_gap γ ν]

/-- Total absolute coefficient mass in one bin. -/
def mass (s : Finset ℝ) (b : ℝ → ℂ) (n : ℤ) : ℝ :=
  ∑ γ ∈ s with slot γ = n, ‖b γ‖

lemma group_slots (s : Finset ℝ) (b : ℝ → ℂ) (T : Finset ℤ)
    (hT : ∀ γ ∈ s, slot γ ∈ T) (f : ℤ → ℝ) :
    ∑ γ ∈ s, ‖b γ‖ * f (slot γ) = ∑ n ∈ T, mass s b n * f n := by
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]

lemma group_pairs (s : Finset ℝ) (b : ℝ → ℂ) (T : Finset ℤ)
    (hT : ∀ γ ∈ s, slot γ ∈ T) (L : ℝ) :
    ∑ γ ∈ s, ∑ ν ∈ s, ‖b γ‖ * ‖b ν‖ * kernel L (slot γ) (slot ν) =
      ∑ n ∈ T, ∑ m ∈ T, mass s b n * mass s b m * kernel L n m := by
  simp only [mul_assoc, ← Finset.mul_sum]
  refine Eq.trans ?_ (group_slots s b T hT
    (fun n => ∑ m ∈ T, mass s b m * kernel L n m))
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact congrArg (‖b γ‖ * ·) (group_slots s b T hT (kernel L (slot γ)))

theorem bin_bound (s : Finset ℝ) (b : ℝ → ℂ) (T : Finset ℤ)
    (hT : ∀ γ ∈ s, slot γ ∈ T) (U : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ u in Icc U (U+L), ‖moving s b u‖ ^ 2) ≤
      ∑ n ∈ T, ∑ m ∈ T, mass s b n * mass s b m * kernel L n m := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, square_integral, ← group_pairs s b T hT]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  exact pair_kernel b γ ν U hL


/-! ## A uniform estimate using only a summable 4/3-power envelope

For L ≥ 1 the near and far estimates can be combined by a discrete
Young inequality. The input A_n ≥ 0 satisfies B_n^4 ≤ A_n^3, where B_n
is the total absolute weight in one unit bin. This formulation avoids
fractional powers in the finite inequality.
-/

def weight (n : ℤ) : ℝ := if n = 0 then 1 else 1 / |(n : ℝ)|

lemma weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  split <;> positivity

lemma weight_symm (n m : ℤ) : weight (n - m) = weight (m - n) := by
  rw [show m - n = -(n - m) by ring]
  simp only [weight, neg_eq_zero, Int.cast_neg, abs_neg]

lemma weight_summable : Summable (fun n : ℤ => weight n ^ 2) := by
  have hi : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [hn])
  have hp : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  refine (hi.add hp).congr fun n => ?_
  by_cases h : n = 0
  · simp [h, weight]
  · simp [h, weight, sq_abs]

def W : ℝ := ∑' n : ℤ, weight n ^ 2

lemma W_nonneg : 0 ≤ W := tsum_nonneg (fun _ => sq_nonneg _)

lemma row_bound (T : Finset ℤ) (n : ℤ) :
    ∑ m ∈ T, weight (n - m) ^ 2 ≤ W := by
  have H := weight_summable.sum_le_tsum (T.image (fun m => n - m)) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_image (by intro a _ b _ hab; change n - a = n - b at hab; omega)] at H
  exact H

lemma kernel_bound {L : ℝ} (hL : 1 ≤ L) (n m : ℤ) :
    kernel L n m ≤ 4 * L * weight (n - m) := by
  by_cases h : n = m
  · subst m
    simp [kernel, distance, weight]
    linarith
  have hh : 0 < |(n : ℝ) - m| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
  simp only [kernel, weight, sub_ne_zero.mpr h, ↓reduceIte, Int.cast_sub,
    ← div_eq_mul_one_div]
  split
  · rename_i hd
    unfold distance at hd
    rw [le_div_iff₀ hh]
    nlinarith
  · exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- The elementary scalar inequality underlying the bin summation. -/
lemma young {x y A B t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hxA : x ^ 4 ≤ A ^ 3) (hyB : y ^ 4 ≤ B ^ 3) :
    x*y*(4*t) ≤ 2*A*B + A*t^2 + B*t^2 := by
  set r := Real.sqrt (A*B)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = A * B := Real.sq_sqrt (by positivity)
  have hrab : 2*r ≤ A+B := by nlinarith [sq_nonneg (A-B)]
  have hxy : (x*y) ^ 2 ≤ r ^ 3 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((x*y)^2)^2 = x^4*y^4 := by ring
      _ ≤ A^3 * B^3 := mul_le_mul hxA hyB (by positivity) (by positivity)
      _ = (r^3)^2 := by rw [← mul_pow, ← hr2]; ring
  have hb : 2*x*y*t ≤ r^2 + r*t^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_right hxy (sq_nonneg t), sq_nonneg (r^2 - r*t^2)]
  nlinarith only [hr2, hb, mul_le_mul_of_nonneg_right hrab (sq_nonneg t)]

lemma row_sum (T : Finset ℤ) (A : ℤ → ℝ) (hA : ∀ n ∈ T, 0 ≤ A n) :
    ∑ n ∈ T, ∑ m ∈ T, A n * weight (n-m)^2 ≤ (∑ n ∈ T, A n) * W := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row_bound T n) (hA n hn)

lemma col_sum (T : Finset ℤ) (A : ℤ → ℝ) (hA : ∀ n ∈ T, 0 ≤ A n) :
    ∑ n ∈ T, ∑ m ∈ T, A m * weight (n-m)^2 ≤ (∑ n ∈ T, A n) * W := by
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (row_sum T A hA)
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [weight_symm n m]

theorem average_bound (s : Finset ℝ) (b : ℝ → ℂ) (T : Finset ℤ)
    (hT : ∀ γ ∈ s, slot γ ∈ T) (A : ℤ → ℝ) (hA : ∀ n ∈ T, 0 ≤ A n)
    (hB : ∀ n ∈ T, mass s b n ^ 4 ≤ A n ^ 3) (U : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    (∫ u in Icc U (U+L), ‖moving s b u‖ ^ 2) / L ≤
      2 * (∑ n ∈ T, A n)^2 + 2 * (∑ n ∈ T, A n) * W := by
  have hp : 0 < L := by linarith
  have hm (n : ℤ) : 0 ≤ mass s b n := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [div_le_iff₀ hp, mul_comm _ L]
  refine (bin_bound s b T hT U hp.le).trans ?_
  calc
    _ ≤ L * ∑ n ∈ T, ∑ m ∈ T, (2*A n*A m + A n*(weight (n-m))^2 +
          A m*(weight (n-m))^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm' => ?_
      calc
        _ ≤ mass s b n * mass s b m * (4 * L * weight (n - m)) :=
            mul_le_mul_of_nonneg_left (kernel_bound hL n m) (mul_nonneg (hm _) (hm _))
        _ = L * (mass s b n * mass s b m * (4 * weight (n-m))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (young (hm n) (hm m) (hA n hn) (hA m hm') (weight_nonneg _) (hB n hn) (hB m hm')) hp.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hd : (∑ n ∈ T, ∑ m ∈ T, 2*A n*A m) = 2 * (∑ n ∈ T, A n)^2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      simp only [Finset.sum_add_distrib, hd]
      linarith [row_sum T A hA, col_sum T A hA]


/-- No choice of window, or of a finite subset of high frequencies, can
prevent decay when the bin masses have a common summable envelope. -/
theorem uniform_tail (A : ℤ → ℝ) (hA : ∀ n, 0 ≤ A n) (hS : Summable A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (s : Finset ℝ) (b : ℝ → ℂ), (∀ γ ∈ s, R < |γ|) →
      (∀ n, mass s b n ^ 4 ≤ A n ^ 3) →
      ∀ U L : ℝ, 1 ≤ L →
      (∫ u in Icc U (U+L), ‖moving s b u‖ ^ 2) / L < ε := by
  have hw : 0 < 2 + 2 * W := by linarith [W_nonneg]
  obtain ⟨S,hsmall⟩ := summable_iff_vanishing_norm.mp hS (min 1 (ε / (2+2*W)))
    (lt_min zero_lt_one (div_pos hε hw))
  refine ⟨1 + ∑ n ∈ S, |(n : ℝ)|, by positivity, ?_⟩
  intro s b hs hb U L hL
  set T := s.image slot
  have hdis : Disjoint T S := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hn
    have hu := hs γ hγ
    have hv : |(⌊γ⌋ : ℝ)| ≤ ∑ n ∈ S, |(n : ℝ)| :=
      Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn'
    apply (not_le.mpr hu)
    rw [abs_le]
    constructor <;> linarith [Int.floor_le γ, Int.lt_floor_add_one γ, le_abs_self (⌊γ⌋ : ℝ),
      neg_le_abs (⌊γ⌋ : ℝ)]
  have hx : 0 ≤ ∑ n ∈ T, A n := Finset.sum_nonneg fun n _ => hA n
  have hm := hsmall T hdis
  rw [Real.norm_eq_abs, abs_of_nonneg hx, lt_min_iff, lt_div_iff₀ hw] at hm
  refine (average_bound s b T (fun γ hγ => Finset.mem_image_of_mem slot hγ) A
    (fun n _ => hA n) (fun n _ => hb n) U hL).trans_lt ?_
  nlinarith [hm.1, hm.2]


def envelope (C : ℝ) (n : ℤ) : ℝ := (1 + (16*C)^4) / (2+|(n : ℝ)|) ^ (7/6 : ℝ)

lemma envelope_nonneg (C : ℝ) (n : ℤ) : 0 ≤ envelope C n := by
  unfold envelope
  positivity

lemma envelope_sum (C : ℝ) : Summable (envelope C) := by
  have hp := (Real.summable_one_div_nat_add_rpow 2 (7/6)).mpr (by norm_num)
  have h : Summable (fun n : ℕ => (1+(16*C)^4) / (2 + (n : ℝ))^(7/6 : ℝ)) := by
    refine (hp.mul_left (1+(16*C)^4)).congr fun n => ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) + 2), add_comm (n:ℝ), ← div_eq_mul_one_div]
  apply Summable.of_nat_of_neg
  · simpa [envelope] using h
  · simpa [envelope] using h

lemma envelope_power {C z B : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (hB : 0 ≤ B)
    (hb : B ≤ C * Real.log (2+z) / (1+z)) :
    B^4 ≤ ((1 + (16*C)^4) / (2+z) ^ (7/6 : ℝ)) ^ 3 := by
  have hx : 0 < 2+z := by linarith
  have hlog := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/8)
  have hb' : B ≤ 16*C*(2+z)^((-7)/8 : ℝ) := by
    rw [show (-7)/8 = (1/8:ℝ) - 1 by norm_num, Real.rpow_sub_one hx.ne', ← mul_div_assoc]
    calc
      _ ≤ C*((2+z)^(1/8:ℝ)/(1/8)) / (1+z) :=
        hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC) (by linarith))
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) hx]
        have hp : 0 ≤ C * (2+z)^(1/8:ℝ) := by positivity
        nlinarith only [mul_nonneg hp hz]
  have h4 : (16*C)^4 ≤ (1+(16*C)^4)^3 := by
    have h : 0 ≤ (16*C)^4 := by positivity
    exact le_trans (by linarith : (16*C)^4 ≤ 1+(16*C)^4)
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1+(16*C)^4) (by decide : 1 ≤ 3))
  refine (pow_le_pow_left₀ hB hb' 4).trans ?_
  rw [mul_pow, div_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
    show ((-7)/8 : ℝ) * ((4 : ℕ) : ℝ) = -(7/6 * ((3:ℕ):ℝ)) by norm_num,
    Real.rpow_neg hx.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h4 (by positivity)

/-- The precise logarithmic unit-bin bound used in the four-scale application.
No spacing or linear independence assumption is needed. -/
theorem log_tail {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (s : Finset ℝ) (b : ℝ → ℂ), (∀ γ ∈ s, R < |γ|) →
      (∀ n : ℤ, mass s b n ≤ C * Real.log (2+|(n:ℝ)|) / (1+|(n:ℝ)|)) →
      ∀ U L : ℝ, 1 ≤ L →
      (∫ u in Icc U (U+L), ‖moving s b u‖ ^ 2) / L < ε := by
  obtain ⟨R,hR,h⟩ := uniform_tail _ (envelope_nonneg C) (envelope_sum C) hε
  refine ⟨R,hR,fun s b hs hb => h s b hs (fun n => ?_)⟩
  exact envelope_power hC (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hb n)

end BinTail

#print axioms BinTail.pair_far
#print axioms BinTail.square_integral
#print axioms BinTail.bin_bound
#print axioms BinTail.average_bound
#print axioms BinTail.uniform_tail
#print axioms BinTail.log_tail
