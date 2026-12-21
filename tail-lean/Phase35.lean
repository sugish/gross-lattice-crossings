import Mathlib

/-!
# Two phases determine a frequency

The two exponential phases occurring at scale factors 5 and 3 jointly
determine the real ordinate. No independence assumption on zeros enters.
-/

namespace Phase35

/-- A collision at a single scale forces a positive integral number of turns.
Using the absolute difference allows either order of the ordinates. -/
theorem turns {x y t : ℝ} (hne : x ≠ y) (ht : 0 < t)
    (he : Complex.exp ((x : ℂ) * t * Complex.I) =
      Complex.exp ((y : ℂ) * t * Complex.I)) :
    ∃ n : ℕ, 0 < n ∧ |x - y| * t = (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h := congrArg Complex.im hk
  simp at h
  have hp : (x - y) * t = (k : ℝ) * (2 * Real.pi) := by linarith
  have hreal : |x - y| * t = (k.natAbs : ℝ) * (2 * Real.pi) := by
    simpa only [abs_mul, abs_of_pos ht, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      Nat.cast_natAbs, Int.cast_abs] using congrArg abs hp
  refine ⟨k.natAbs, ?_, hreal⟩
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at hreal
  exact (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) ht).ne hreal.symm

/-- The phases of 5 and 3 cannot both return after a nonzero real shift. -/
theorem phase_injective : Function.Injective (fun γ : ℝ =>
    (Complex.exp ((γ : ℂ) * (Real.log 5 : ℂ) * Complex.I),
     Complex.exp ((γ : ℂ) * (Real.log 3 : ℂ) * Complex.I))) := by
  intro x y he
  by_contra hne
  obtain ⟨m, hm, h5⟩ := turns hne (Real.log_pos (by norm_num : (1 : ℝ) < 5))
    (congrArg Prod.fst he)
  obtain ⟨n, _, h3⟩ := turns hne (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    (congrArg Prod.snd he)
  have hlog : (m : ℝ) * Real.log 3 = (n : ℝ) * Real.log 5 := by
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0)
    linear_combination Real.log 5 * h3 - Real.log 3 * h5
  have hp : (3 : ℝ) ^ m = (5 : ℝ) ^ n := by
    apply Real.log_injOn_pos (by change (0 : ℝ) < 3 ^ m; positivity)
      (by change (0 : ℝ) < 5 ^ n; positivity)
    simpa only [Real.log_pow] using hlog
  have hp' : (3 : ℕ) ^ m = 5 ^ n := by exact_mod_cast hp
  have hd : (3 : ℕ) ∣ 5 ^ n := by rw [← hp']; exact dvd_pow_self 3 hm.ne'
  exact (by decide : ¬ (3 : ℕ) ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)

#print axioms phase_injective

end Phase35
