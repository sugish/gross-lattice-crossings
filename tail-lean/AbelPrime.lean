import GrossTail24

/-!
# Abel summation for the strict prime counts in the Gross tail

Lower endpoint 2, strict upper cutoff throughout. No prime-count asymptotic
is needed for these identities.
-/

noncomputable section
namespace AbelPrime

open GrossCrossings.Directional.Tail MeasureTheory Set
open scoped Interval

def primes (a : ℕ) (y : ℝ) : Finset ℕ :=
  (Finset.range ⌈y⌉₊).filter (fun n => n.Prime ∧ n % 24 = a)

def theta (a : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ primes a y, Real.log (n : ℝ)

def Li (y : ℝ) : ℝ := ∫ t in (2:ℝ)..y, (Real.log t)⁻¹

lemma mem_primes {a n : ℕ} {y : ℝ} :
    n ∈ primes a y ↔ n.Prime ∧ n % 24 = a ∧ (n : ℝ) < y := by
  simp only [primes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

lemma count_eq (a : ℕ) (y : ℝ) :
    piLT a y = (primes a y).card := by
  have he : {n : ℕ | n.Prime ∧ n % 24 = a ∧ (n : ℝ) < y} = (primes a y : Set ℕ) := by
    ext n
    exact mem_primes.symm
  rw [piLT, he, Set.ncard_coe_finset]

lemma theta_fixed (a : ℕ) {t y : ℝ} (ht : t ≤ y) :
    theta a t = ∑ n ∈ primes a y, if (n : ℝ) < t then Real.log n else 0 := by
  have he : primes a t = (primes a y).filter (fun n : ℕ => (n : ℝ) < t) := by
    ext n
    simp only [Finset.mem_filter, mem_primes]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.trans_le ht⟩, h.2.2⟩,
      fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
  rw [theta, he, Finset.sum_filter]

def kernel (t : ℝ) := 1 / (t * Real.log t ^ 2)

lemma log_pos {t : ℝ} (h : 2 ≤ t) : 0 < Real.log t := Real.log_pos (by linarith)

lemma kernel_int {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    IntervalIntegrable kernel volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hy]
  intro t ht
  have ht' : 2 ≤ t := hx.trans ht.1
  have ht0 : 0 < t := by linarith
  have he := log_pos ht'
  unfold kernel
  fun_prop (disch := positivity)

lemma integral_kernel {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    (∫ t in x..y, kernel t) = (Real.log x)⁻¹ - (Real.log y)⁻¹ := by
  have h : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun t => -(Real.log t)⁻¹) (kernel t) t := by
    rw [Set.uIcc_of_le hy]
    intro t ht
    have ht' : 2 ≤ t := hx.trans ht.1
    have ht0 : 0 < t := by linarith
    have he := log_pos ht'
    convert ((Real.hasDerivAt_log ht0.ne').inv he.ne').neg using 1
    unfold kernel
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (kernel_int hx hy)]
  ring

def piece (n : ℕ) (t : ℝ) : ℝ := if (n : ℝ) < t then Real.log n * kernel t else 0

lemma piece_value (n : ℕ) {y : ℝ} (hn : 2 ≤ (n : ℝ)) (hy : (n : ℝ) ≤ y) :
    IntervalIntegrable (piece n) volume 2 y ∧
      (∫ t in (2:ℝ)..y, piece n t) = 1 - Real.log n / Real.log y := by
  have left : EqOn (piece n) (fun _ => (0:ℝ)) (Ioc (2:ℝ) n) :=
    fun t ht => ite_eq_right (not_lt.mpr ht.2)
  have right : EqOn (piece n) (fun t => Real.log n * kernel t) (Ioc (n:ℝ) y) :=
    fun t ht => ite_eq_left ht.1
  have h1 : IntervalIntegrable (piece n) volume 2 n := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hn,
      integrableOn_congr_fun left measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mp intervalIntegrable_const
  have h2 : IntervalIntegrable (piece n) volume n y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy,
      integrableOn_congr_fun right measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
      ((kernel_int hn hy).const_mul (Real.log n))
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le hn, intervalIntegral.integral_of_le hy,
    setIntegral_congr_fun measurableSet_Ioc left, setIntegral_congr_fun measurableSet_Ioc right,
    ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_const_mul,
    integral_kernel hn hy]
  simp only [integral_zero, zero_add, mul_sub, mul_inv_cancel₀ (log_pos hn).ne', div_eq_mul_inv]

lemma congr_piece (a : ℕ) {t y : ℝ} (ht : t ≤ y) :
    theta a t / (t * Real.log t ^ 2) = ∑ n ∈ primes a y, piece n t := by
  rw [theta_fixed a ht, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  simp only [piece, kernel, ite_div, zero_div, mul_one_div]

lemma all_pieces (a : ℕ) {y : ℝ} :
    ∀ n ∈ primes a y, IntervalIntegrable (piece n) volume 2 y ∧
      (∫ t in (2:ℝ)..y, piece n t) = 1 - Real.log n / Real.log y := by
  intro n hn
  obtain ⟨hp, -, hy⟩ := mem_primes.mp hn
  exact piece_value n (by exact_mod_cast hp.two_le) hy.le

theorem abel (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (piLT a y : ℝ) = theta a y / Real.log y +
      ∫ t in (2:ℝ)..y, theta a t / (t * Real.log t ^ 2) := by
  have he : EqOn (fun t => theta a t / (t * Real.log t ^ 2))
      (fun t => ∑ n ∈ primes a y, piece n t) (Set.uIcc 2 y) := by
    rw [Set.uIcc_of_le hy]
    exact fun t ht => congr_piece a ht.2
  have hi : ∀ n ∈ primes a y, IntervalIntegrable (piece n) volume 2 y :=
    fun n hn => (all_pieces a n hn).1
  have hpiece : (∑ n ∈ primes a y, ∫ t in (2:ℝ)..y, piece n t) =
      ∑ n ∈ primes a y, (1 - Real.log n / Real.log y) :=
    Finset.sum_congr rfl fun n hn => (all_pieces a n hn).2
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum hi,
    hpiece, Finset.sum_sub_distrib, ← Finset.sum_div, count_eq, theta]
  simp

lemma theta_int (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable (fun t => theta a t / (t * Real.log t ^ 2)) volume 2 y := by
  have hi : ∀ n ∈ primes a y, IntervalIntegrable (piece n) volume 2 y :=
    fun n hn => (all_pieces a n hn).1
  refine IntervalIntegrable.congr ?_ (IntervalIntegrable.sum (primes a y) hi)
  rw [Set.uIoc_of_le hy]
  intro t ht
  rw [Finset.sum_apply]
  exact (congr_piece a ht.2).symm

lemma int_log (y : ℝ) (hy : 2 ≤ y) :
    IntervalIntegrable (fun t => (Real.log t)⁻¹) volume 2 y ∧
    IntervalIntegrable (fun t => t / (t * Real.log t ^ 2)) volume 2 y := by
  constructor <;> apply ContinuousOn.intervalIntegrable <;> rw [Set.uIcc_of_le hy] <;>
    intro t ht <;> have h₂ : 2 ≤ t := ht.1
  · have ht0 : 0 < t := by linarith
    have he := log_pos h₂
    fun_prop (disch := positivity)
  · have ht0 : 0 < t := by linarith
    have he := log_pos h₂
    fun_prop (disch := positivity)

lemma li_eq {y : ℝ} (hy : 2 ≤ y) :
    Li y - (∫ t in (2:ℝ)..y, t / (t * Real.log t ^ 2)) = y / Real.log y - 2 / Real.log 2 := by
  have hd : ∀ t ∈ Set.uIcc 2 y,
      HasDerivAt (fun t : ℝ => t / Real.log t)
        ((Real.log t)⁻¹ - t / (t * Real.log t ^ 2)) t := by
    rw [Set.uIcc_of_le hy]
    intro t ht
    have h₂ : 2 ≤ t := ht.1
    have ht0 : 0 < t := by linarith
    have he := log_pos h₂
    convert (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0.ne') he.ne' using 1
    field_simp
  obtain ⟨h₁,h₂⟩ := int_log y hy
  rw [Li, ← intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub h₂)]

lemma centered_int (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable (fun t => (theta a t - t / 8) / (t * Real.log t ^ 2)) volume 2 y := by
  have he : (fun t => (theta a t - t / 8) / (t * Real.log t ^ 2)) =
      fun t => theta a t / (t * Real.log t ^ 2) - t / (t * Real.log t ^ 2) / 8 := by
    ext t
    ring
  rw [he]
  exact (theta_int a hy).sub ((int_log y hy).2.div_const 8)

/-- The lower endpoint contributes +1/(4 log 2) because Li is based at 2. -/
theorem centered (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (piLT a y : ℝ) - Li y / 8 = (theta a y - y / 8) / Real.log y +
      (∫ t in (2:ℝ)..y, (theta a t - t / 8) / (t * Real.log t ^ 2)) + 1 / (4 * Real.log 2) := by
  have he : (fun t => (theta a t - t / 8) / (t * Real.log t ^ 2)) =
      fun t => theta a t / (t * Real.log t ^ 2) - t / (t * Real.log t ^ 2) / 8 := by
    ext t
    ring
  rw [abel a hy, he, intervalIntegral.integral_sub (theta_int a hy) ((int_log y hy).2.div_const 8),
    intervalIntegral.integral_div]
  linear_combination -(li_eq hy) / 8

/-- The Abel kernel times any strict partial sum is integrable on our compact interval.
This applies to the prime powers as well as the prime-only sum. -/
theorem sum_int (f : ℕ → ℝ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable
      (fun t : ℝ => (∑ n ∈ Finset.range ⌈t⌉₊, f n) / (t * Real.log t ^ 2))
      volume 2 y := by
  let g (n : ℕ) : ℝ → ℝ := (Ioi (n : ℝ)).indicator (fun t => f n * kernel t)
  have hg (n : ℕ) : IntervalIntegrable (g n) volume 2 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
      ((kernel_int le_rfl hy).const_mul (f n))).indicator measurableSet_Ioi
  refine IntervalIntegrable.congr ?_
    (IntervalIntegrable.sum (Finset.range ⌈y⌉₊) (fun n _ => hg n))
  rw [Set.uIoc_of_le hy]
  intro t ht
  have he : Finset.range ⌈t⌉₊ =
      (Finset.range ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    exact ⟨fun h => ⟨h.trans_le ht.2, h⟩, fun h => h.2⟩
  change _ = (∑ n ∈ Finset.range ⌈t⌉₊, f n) / (t * Real.log t ^ 2)
  rw [Finset.sum_apply, he, Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  simp only [g, Set.indicator, Set.mem_Ioi, kernel, mul_one_div, ite_div, zero_div]

theorem centered_sum_int (f : ℕ → ℝ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable
      (fun t : ℝ => ((∑ n ∈ Finset.range ⌈t⌉₊, f n) - t / 8) / (t * Real.log t ^ 2))
      volume 2 y := by
  have he : (fun t : ℝ => ((∑ n ∈ Finset.range ⌈t⌉₊, f n) - t / 8) / (t * Real.log t ^ 2)) =
      fun t => (∑ n ∈ Finset.range ⌈t⌉₊, f n) / (t * Real.log t ^ 2) -
        t / (t * Real.log t ^ 2) / 8 := by
    ext t
    ring
  rw [he]
  exact (sum_int f hy).sub ((int_log y hy).2.div_const 8)

#print axioms sum_int
#print axioms centered_sum_int
#print axioms abel
#print axioms centered
#print axioms centered_int

end AbelPrime
end
