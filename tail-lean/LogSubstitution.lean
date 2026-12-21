import PrimeTransfer

/-!
# Logarithmic substitution for the progression error

The integrand is not assumed continuous. The substitution theorem for a
nonnegative derivative applies to the actual step function at every cutoff.
-/

noncomputable section
namespace LogSubstitution

open MeasureTheory PrimeTransfer

def u0 : ℝ := Real.log 21

/-- The error normalized in the logarithmic coordinate v. -/
def f (a d : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-v/2) * psiDev a ((d:ℝ) * Real.exp v)

private def stair (a d : ℕ) (v : ℝ) : ℝ :=
  PrimePowers.psi a ⌈(d : ℝ) * Real.exp v⌉₊

private theorem stair_mono (a d : ℕ) : Monotone (stair a d) := by
  intro x y h
  exact psi_mono a (Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (Nat.cast_nonneg d)))

private theorem stair_nonneg (a d : ℕ) (v : ℝ) : 0 ≤ stair a d v := by
  simpa only [stair, show PrimePowers.psi a 0 = 0 by simp [PrimePowers.psi]] using
    (psi_mono a (Nat.zero_le ⌈(d : ℝ) * Real.exp v⌉₊))

theorem f_measurable (a d : ℕ) : Measurable (f a d) := by
  have ha : Measurable (fun v : ℝ => Real.exp (-v/2)) := by fun_prop
  have hb : Measurable (fun v : ℝ => (d:ℝ) * Real.exp v / 8) := by fun_prop
  exact ha.mul ((stair_mono a d).measurable.sub hb)

theorem f_intervalIntegrable (a d : ℕ) (U V : ℝ) :
    IntervalIntegrable (f a d) volume U V := by
  have ha : Continuous (fun v : ℝ => Real.exp (-v/2)) := by fun_prop
  have hb : Continuous (fun v : ℝ => (d:ℝ) * Real.exp v / 8) := by fun_prop
  exact ((stair_mono a d).intervalIntegrable.sub
    (hb.intervalIntegrable U V)).continuousOn_mul ha.continuousOn

theorem f_sq_intervalIntegrable (a d : ℕ) (U V : ℝ) :
    IntervalIntegrable (fun v => (f a d v)^2) volume U V := by
  let g : ℝ → ℝ := fun v => (d:ℝ) * Real.exp v / 8
  have hmono : Monotone (fun v => (stair a d v)^2) :=
    fun _ _ h => pow_le_pow_left₀ (stair_nonneg a d _) (stair_mono a d h) _
  have hi : IntervalIntegrable (fun v => stair a d v * (2 * g v)) volume U V :=
    (stair_mono a d).intervalIntegrable.mul_continuousOn (by unfold g; fun_prop)
  have hj : Continuous (fun v => (g v)^2) := by unfold g; fun_prop
  have hk : Continuous (fun v : ℝ => (Real.exp (-v/2))^2) := by fun_prop
  have he : (fun v => (f a d v)^2) = fun v => (Real.exp (-v/2))^2 *
      ((stair a d v)^2 - stair a d v * (2*g v) + (g v)^2) := by
    funext v
    unfold f psiDev stair g
    ring
  rw [he]
  exact ((hmono.intervalIntegrable.sub hi).add
    (hj.intervalIntegrable U V)).continuousOn_mul hk.continuousOn

/-- The cancellation of the Jacobian is algebraic even at a zero of the
logarithmic denominator, as division in Lean is total. -/
private theorem cancel_jacobian (a d : ℕ) (hd : 1 ≤ d) (v : ℝ) :
    psiDev a ((d:ℝ) * Real.exp v) /
      ((d:ℝ) * Real.exp v * Real.log ((d:ℝ) * Real.exp v)^2) * ((d:ℝ)*Real.exp v) =
    f a d v * (Real.exp (v/2) / (v + Real.log d)^2) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hn : (d:ℝ) * Real.exp v ≠ 0 := by positivity
  have he : Real.exp (-v/2) * Real.exp (v/2) = 1 := by
    rw [← Real.exp_add, show -v/2 + v/2 = 0 by ring, Real.exp_zero]
  unfold f
  rw [Real.log_mul hd'.ne' (Real.exp_pos v).ne', Real.log_exp, add_comm (Real.log d) v,
    mul_comm ((d:ℝ) * Real.exp v) ((v + Real.log d)^2), ← div_div,
    div_mul_cancel₀ _ hn, ← mul_div_assoc]
  congr 1
  rw [mul_right_comm, he, one_mul]

/-- Exact substitution in the integral entering partial summation. -/
theorem substitution (a d : ℕ) (hd : 1 ≤ d) {u : ℝ} (hu : u0 ≤ u) :
    (∫ t in (2:ℝ)..(d:ℝ)*Real.exp u, psiDev a t / (t * Real.log t ^ 2)) =
    (∫ t in (2:ℝ)..(d:ℝ)*Real.exp u0, psiDev a t / (t * Real.log t ^ 2)) +
    (∫ v in u0..u, f a d v * (Real.exp (v/2) / (v + Real.log d)^2)) := by
  let s : ℝ → ℝ := fun v => (d:ℝ) * Real.exp v
  let g : ℝ → ℝ := fun t => psiDev a t / (t * Real.log t ^ 2)
  have h0 : 2 ≤ s u0 := by
    unfold s u0
    rw [Real.exp_log (by norm_num : 0 < (21:ℝ))]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : 2 ≤ s u := h0.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hu) (Nat.cast_nonneg d))
  have hi : IntervalIntegrable g volume 2 (s u0) := psi_integrable a h0
  have hj : IntervalIntegrable g volume (s u0) (s u) :=
    hi.symm.trans (psi_integrable a h1)
  have he : (∫ v in u0..u, (g ∘ s) v * s v) = ∫ t in s u0..s u, g t := by
    apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := s) (f' := s)
    · unfold s; fun_prop
    · intro v _
      exact (Real.hasDerivAt_exp v).const_mul (d:ℝ)
    · intro v _
      unfold s
      positivity
  have hc : (fun v => (g ∘ s) v * s v) =
      fun v => f a d v * (Real.exp (v/2) / (v + Real.log d)^2) :=
    funext (cancel_jacobian a d hd)
  rw [hc] at he
  rw [he]
  exact (intervalIntegral.integral_add_adjacent_intervals hi hj).symm

end LogSubstitution
end

#print axioms LogSubstitution.f_measurable
#print axioms LogSubstitution.f_intervalIntegrable
#print axioms LogSubstitution.f_sq_intervalIntegrable
#print axioms LogSubstitution.substitution
