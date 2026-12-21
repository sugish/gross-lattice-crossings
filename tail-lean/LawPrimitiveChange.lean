import Mathlib
import PIBase

/-!
# Passing to the primitive character at a fixed level

The correction terms in the two centred sums agree. On the support
of the von Mangoldt function, changing the inducing character can
matter only at powers of primes dividing the level N. Every such
power up to x divides the same integer N ^ floor(log₂(floor x)).
This gives a bound valid for all nonzero levels, including level one.
-/

noncomputable section
namespace LowerLaw
open DirichletCharacter ArithmeticFunction Finset Filter Topology
open scoped Classical

variable {N : ℕ} [NeZero N]

private theorem same_pole (χ : DirichletCharacter ℂ N) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    calc
      χ = (changeLevel χ.conductor_dvd_level) χ.primitiveCharacter :=
        χ.changeLevel_primitiveCharacter.symm
      _ = 1 := by rw [h, changeLevel_one]
  · rintro rfl
    exact primitiveCharacter_one

private def loss (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  (χ (n : ZMod N) - χ.primitiveCharacter (n : ZMod χ.conductor)) * (vonMangoldt n : ℂ)

omit [NeZero N] in
private theorem loss_support (χ : DirichletCharacter ℂ N) (n : ℕ) (hn : loss χ n ≠ 0) :
    ¬ n.Coprime N ∧ IsPrimePow n := by
  constructor
  · intro hc
    have eq := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    simp only [Int.cast_natCast] at eq
    exact hn (by rw [loss, eq, sub_self, zero_mul])
  · apply vonMangoldt_ne_zero_iff.mp
    intro hz
    exact hn (by simp [loss, hz])

omit [NeZero N] in
private theorem loss_le (χ : DirichletCharacter ℂ N) (n : ℕ) (hn : loss χ n ≠ 0) :
    ‖loss χ n‖ ≤ vonMangoldt n := by
  have hnu : ¬ IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).not.mpr
    (loss_support χ n hn).1
  rw [loss, MulCharClass.map_nonunit χ hnu, zero_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)

omit [NeZero N] in
private theorem loss_dvd (χ : DirichletCharacter ℂ N) {m n : ℕ}
    (hm : n ≤ m) (hn : loss χ n ≠ 0) : n ∣ N ^ Nat.log 2 m := by
  obtain ⟨hc,hp⟩ := loss_support χ n hn
  obtain ⟨p,k,hprime,_,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hdiv : p ∣ N := by
    by_contra h
    exact hc ((hprime.coprime_iff_not_dvd.mpr h).pow_left k)
  have hk : k ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hprime.two_le k).trans hm)
  exact (pow_dvd_pow_of_dvd hdiv k).trans (pow_dvd_pow _ hk)

private theorem loss_sum (χ : DirichletCharacter ℂ N) (m : ℕ) :
    ‖∑ n ∈ Icc 1 m, loss χ n‖ ≤ Real.log ((N ^ Nat.log 2 m : ℕ) : ℝ) := by
  let s := (Icc 1 m).filter (fun n => loss χ n ≠ 0)
  have hs : s ⊆ (N ^ Nat.log 2 m : ℕ).divisors := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨loss_dvd χ (mem_Icc.mp hn).2 hn', pow_ne_zero _ (NeZero.ne N)⟩
  calc
    _ = ‖∑ n ∈ s, loss χ n‖ := by unfold s; rw [sum_filter_ne_zero]
    _ ≤ ∑ n ∈ s, ‖loss χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, vonMangoldt n := sum_le_sum (fun n hn => loss_le χ n (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ (N ^ Nat.log 2 m : ℕ).divisors, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
    _ = _ := vonMangoldt_sum

/-- The coarse coefficient N suffices for each fixed level. -/
theorem primitive_change_bound (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x) :
    ‖PI.psi0 χ x - PI.psi0 χ.primitiveCharacter x‖ ≤ (N : ℝ) * Real.log x := by
  have hd : PI.psi0 χ x - PI.psi0 χ.primitiveCharacter x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, loss χ n := by
    unfold PI.psi0
    simp only [same_pole]
    split_ifs <;> rw [sub_sub_sub_cancel_right, ← sum_sub_distrib] <;>
      exact sum_congr rfl fun n _ => by unfold loss; ring
  rw [hd]
  apply (loss_sum χ ⌊x⌋₊).trans
  let k := Nat.log 2 ⌊x⌋₊
  have hn : (N:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hx' : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hpow : (2:ℝ)^k ≤ x := by
    have h : (2:ℕ)^k ≤ ⌊x⌋₊ := Nat.pow_log_le_self _ hx'.ne'
    exact (show (2:ℝ)^k ≤ (⌊x⌋₊:ℝ) by exact_mod_cast h).trans (Nat.floor_le (by linarith))
  have h : (N:ℝ)^k ≤ x^N := by
    calc
      _ ≤ ((2:ℝ)^N)^k := by gcongr
      _ = ((2:ℝ)^k)^N := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := by gcongr
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  push_cast
  exact (Real.log_le_log (by positivity) h).trans_eq (Real.log_pow x N)

theorem primitive_change (χ : DirichletCharacter ℂ N) :
    Tendsto (fun x : ℝ => PI.psi0 χ x / (x:ℂ) - PI.psi0 χ.primitiveCharacter x / (x:ℂ))
      atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hb := hl.const_mul (N:ℝ)
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (primitive_change_bound χ hx) hx'.le

end LowerLaw
end
#print axioms LowerLaw.primitive_change_bound
#print axioms LowerLaw.primitive_change
