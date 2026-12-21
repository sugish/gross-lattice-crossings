import PIBase

/-!
# Remove Mangoldt weights in a fixed character sum

The cost of replacing log p by log n and discarding higher prime powers
is bounded by two untwisted Chebyshev errors, uniformly in the character.
-/

noncomputable section
namespace LowerLaw
open Filter Topology Asymptotics Finset Chebyshev
open ArithmeticFunction hiding log id
open scoped Classical

variable {m : ℕ}

private def weighted (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  ∑ p ∈ Icc 1 n, ((vonMangoldt p : ℝ) : ℂ) * χ (p : ZMod m)

private def plain (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  (Real.log n : ℂ) * ∑ p ∈ (range (n+1)).filter Nat.Prime, χ (p : ZMod m)

private theorem unweight_bound (χ : DirichletCharacter ℂ m) (n : ℕ) :
    ‖plain χ n - weighted χ n‖ ≤
      (Nat.primeCounting n * Real.log n - theta n) + (psi n - theta n) := by
  have hI : Icc 1 n = Ioc 0 n := by ext; simp; omega
  have hp : (range (n+1)).filter Nat.Prime = (Ioc 0 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  have hc : (Nat.primeCounting n : ℝ) * Real.log n =
      ∑ _p ∈ (Ioc 0 n).filter Nat.Prime, Real.log n := by
    rw [sum_const, nsmul_eq_mul, ← hp]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [plain,weighted,hc,psi_sub_theta_eq_sum_not_prime,theta,Nat.floor_natCast,hI,hp]
  simp only [sum_filter, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro p hpn
  have hχ := DirichletCharacter.norm_le_one χ (p : ZMod m)
  by_cases h : p.Prime
  · have hle : Real.log p ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast (mem_Ioc.mp hpn).2)
    simp only [h, ite_true, not_true, ite_false, add_zero, vonMangoldt_apply_prime h]
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hle) hχ
  · simp only [h, ite_false, not_false_eq_true, ite_true, sub_zero, zero_add,
      mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hv : 0 ≤ vonMangoldt p := by simp
    rw [abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv hχ

private theorem unweight_log_decay :
    Tendsto (fun n : ℕ => (Nat.primeCounting n * Real.log n - theta n) / (n : ℝ))
      atTop (𝓝 0) := by
  have hi := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  refine (hi.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h := primeCounting_eq_theta_div_log_add_integral (x := (n:ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at h
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [Function.comp_apply]
  rw [h]
  field_simp
  ring

private theorem unweight_decay (χ : DirichletCharacter ℂ m) :
    Tendsto (fun n : ℕ => (plain χ n - weighted χ n) / (n:ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have hsq : Tendsto (fun n : ℕ => C * Real.sqrt n / (n:ℝ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop).const_mul C
    rw [mul_zero] at h
    simpa only [Function.comp_def, mul_div_assoc, Real.sqrt_div_self, Pi.inv_apply] using h
  have h := unweight_log_decay.add hsq
  rw [zero_add] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards with n
  rw [norm_div, Complex.norm_natCast, ← add_div]
  exact div_le_div_of_nonneg_right
    ((unweight_bound χ n).trans (add_le_add le_rfl (hC n))) (by positivity)

/-- Inclusive prime sums from the fixed-level weighted limit. -/
theorem unweight {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (h : Tendsto (fun x : ℝ => PI.psi0 χ x / (x:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ) *
        (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, χ (p : ZMod m)) / (n:ℂ))
      atTop (𝓝 (if χ = 1 then (1:ℂ) else 0)) := by
  have hi := (unweight_decay χ).add (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at hi
  have ht := hi.add_const (if χ = 1 then (1:ℂ) else 0)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply, PI.psi0, Nat.floor_natCast, Complex.ofReal_natCast,
    plain, weighted]
  split_ifs <;> field_simp <;> ring

end LowerLaw
end

#print axioms LowerLaw.unweight
