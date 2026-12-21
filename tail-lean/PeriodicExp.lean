import Main

/-!
# A periodic exponential sum

The expression is defined on all real t for measurability. Only at positive
t is the power-series identity asserted. Characters are evaluated on all
integers including the nonunits.
-/

noncomputable section
namespace PeriodicExp

open MeasureTheory

/-- A weighted period of length q determines the full generating series. -/
theorem geometric {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => χ n * z ^ n)
      ((∑ n ∈ Finset.range q, χ n * z ^ n) / (1 - z ^ q)) := by
  let f : ℕ → ℂ := fun n => χ n * z ^ n
  have hf : Summable f := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
    intro n
    rw [show f n = χ n * z ^ n from rfl, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hq : ‖z ^ q‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (NeZero.ne q)
  have hd : 1 - z ^ q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at hq
    exact (lt_irrefl _ hq)
  have shift (n : ℕ) : f (n + q) = f n * z ^ q := by
    simp only [f, Nat.cast_add, ZMod.natCast_self, add_zero, pow_add, mul_assoc]
  have eq := hf.sum_add_tsum_nat_add q
  simp_rw [shift] at eq
  rw [hf.tsum_mul_right] at eq
  change HasSum f ((∑ n ∈ Finset.range q, f n) / (1 - z ^ q))
  have he : (∑ n ∈ Finset.range q, f n) / (1 - z ^ q) = ∑' n, f n := by
    rw [div_eq_iff hd]
    linear_combination eq
  rw [he]
  exact hf.hasSum

def kernel (χ : DirichletCharacter ℂ 24) (t : ℝ) : ℂ :=
  (∑ n ∈ Finset.range 24, χ n * (Real.exp (-t) : ℂ) ^ n) /
    (1 - (Real.exp (-t) : ℂ) ^ 24)

theorem hasSum (χ : DirichletCharacter ℂ 24) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => χ n * (Real.exp (-(n : ℝ) * t) : ℂ)) (kernel χ t) := by
  have hz : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact neg_neg_of_pos ht
  simp_rw [neg_mul, ← mul_neg, Real.exp_nat_mul, Complex.ofReal_pow]
  exact geometric χ hz

theorem kernel_measurable (χ : DirichletCharacter ℂ 24) : Measurable (kernel χ) := by
  unfold kernel
  fun_prop

theorem kernel_aestronglyMeasurable (χ : DirichletCharacter ℂ 24) :
    AEStronglyMeasurable (kernel χ) volume :=
  (kernel_measurable χ).aestronglyMeasurable

#print axioms geometric
#print axioms hasSum
#print axioms kernel_measurable
#print axioms kernel_aestronglyMeasurable

end PeriodicExp
end
