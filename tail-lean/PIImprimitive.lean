import PITerms

/-!
# The cost of passing to conductor in the mod-24 explicit formula

For a prime power n ≤ x at which a character differs from its primitive
inducer, n divides 24 raised to the integer logarithm of floor x in base 2.
The sum of von Mangoldt over this single divisor set is at most 5 log x.
We include a further log x to cover the change from ≤ x to < x.
-/
noncomputable section
namespace FromPI

open GrossTail24 DirichletCharacter ExplicitInput ArithmeticFunction Finset Filter Topology
open scoped Classical

theorem primitive_one (χ : Char24) : χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    calc
      χ = (changeLevel χ.conductor_dvd_level) χ.primitiveCharacter :=
        χ.changeLevel_primitiveCharacter.symm
      _ = 1 := by rw [h, changeLevel_one]
  · rintro rfl
    exact primitiveCharacter_one

def bad (χ : Char24) (n : ℕ) : ℂ :=
  (χ (n : ZMod 24) - χ.primitiveCharacter (n : ZMod χ.conductor)) * (vonMangoldt n : ℂ)

theorem bad_support (χ : Char24) (n : ℕ) (hn : bad χ n ≠ 0) :
    ¬ n.Coprime 24 ∧ IsPrimePow n := by
  constructor
  · intro hc
    have eq := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    simp only [Int.cast_natCast] at eq
    exact hn (by rw [bad,eq,sub_self,zero_mul])
  · apply vonMangoldt_ne_zero_iff.mp
    intro h
    exact hn (by simp [bad, h])

theorem bad_le (χ : Char24) (n : ℕ) (hn : bad χ n ≠ 0) :
    ‖bad χ n‖ ≤ vonMangoldt n := by
  have hnu : ¬ IsUnit (n : ZMod 24) := (ZMod.isUnit_iff_coprime n 24).not.mpr
    (bad_support χ n hn).1
  rw [bad, MulCharClass.map_nonunit χ hnu, zero_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)

theorem bad_dvd (χ : Char24) {m n : ℕ} (hm : n ≤ m) (hn : bad χ n ≠ 0) :
    n ∣ 24 ^ (Nat.log 2 m) := by
  obtain ⟨hc,hp⟩ := bad_support χ n hn
  obtain ⟨p,k,hprime,_,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hdiv : p ∣ 24 := by
    by_contra h
    exact hc ((hprime.coprime_iff_not_dvd.mpr h).pow_left k)
  have hk : k ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hprime.two_le k).trans hm)
  exact (pow_dvd_pow_of_dvd hdiv k).trans (pow_dvd_pow _ hk)

theorem bad_sum (χ : Char24) (m : ℕ) :
    ‖∑ n ∈ range (m+1), bad χ n‖ ≤ Real.log ((24 ^ Nat.log 2 m : ℕ) : ℝ) := by
  let s := (range (m+1)).filter (fun n => bad χ n ≠ 0)
  have hs : s ⊆ (24 ^ Nat.log 2 m : ℕ).divisors := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨bad_dvd χ (Nat.le_of_lt_succ (mem_range.mp hn)) hn',
      by positivity⟩
  calc
    _ = ‖∑ n ∈ s, bad χ n‖ := by unfold s; rw [sum_filter_ne_zero]
    _ ≤ ∑ n ∈ s, ‖bad χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, vonMangoldt n := sum_le_sum (fun n hn => bad_le χ n (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ (24 ^ Nat.log 2 m : ℕ).divisors, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
    _ = _ := vonMangoldt_sum

theorem log_cost {x : ℝ} (hx : 2 ≤ x) :
    Real.log ((24 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ 5 * Real.log x := by
  let k := Nat.log 2 ⌊x⌋₊
  have hx' : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hpow : ((2:ℝ)^k) ≤ x := by
    have h : (2:ℕ)^k ≤ ⌊x⌋₊ := Nat.pow_log_le_self _ hx'.ne'
    exact (show (2:ℝ)^k ≤ (⌊x⌋₊:ℝ) by exact_mod_cast h).trans (Nat.floor_le (by linarith))
  have h : (24:ℝ)^k ≤ x^5 := by
    calc
      _ ≤ ((2:ℝ)^5)^k := by gcongr; norm_num
      _ = ((2:ℝ)^k)^5 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := by gcongr
  have he : Real.log (x ^ (5:ℕ)) = 5 * Real.log x := by rw [Real.log_pow]; norm_num
  push_cast
  exact (Real.log_le_log (by positivity) h).trans_eq he

theorem inclusive_diff (χ : Char24) (x : ℝ) :
    inclusive χ x - pole χ x - base χ x = ∑ n ∈ range (⌊x⌋₊+1), bad χ n := by
  let f := fun n : ℕ => (vonMangoldt n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
  have he : ∑ n ∈ Icc 1 ⌊x⌋₊, f n = ∑ n ∈ range (⌊x⌋₊+1), f n := by
    refine sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)) ?_
    intro n hn h
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
    have h0 : n = 0 := by
      by_contra h1
      exact h (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h1,hn'⟩)
    simp [f,h0]
  unfold inclusive pole base PI.psi0
  simp only [primitive_one]
  rw [he, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold f bad; ring

theorem difference_bound (χ : Char24) {x : ℝ} (hx : 2 ≤ x) :
    ‖twist χ x - pole χ x - base χ x‖ ≤ 6 * Real.log x := by
  have e : twist χ x - pole χ x - base χ x =
      (inclusive χ x - pole χ x - base χ x) - (inclusive χ x - twist χ x) := by ring
  rw [e, inclusive_diff]
  apply (norm_sub_le _ _).trans
  have h := (bad_sum χ ⌊x⌋₊).trans (log_cost hx)
  linarith [endpoint χ x hx]

theorem imprimitive (χ : Char24) (d : ℕ) (hd : 1 ≤ d) :
    negligible (fun x _ => twist χ x - pole χ x - base χ x) d := by
  have hpow (n : ℕ) :
      Tendsto (fun u : ℝ => u ^ n * Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/2) (by norm_num)).congr' ?_
    filter_upwards with u
    rw [Real.rpow_natCast, show -(1/2 : ℝ) * u = -u/2 by ring]
  have hlim := (((hpow 0).const_mul (6 * Real.log d)).add ((hpow 1).const_mul 6))
  simp only [mul_zero, add_zero, pow_zero, one_mul, pow_one] at hlim
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu
  have hx : 2 ≤ d * Real.exp u :=
    hu.trans (le_mul_of_one_le_left (Real.exp_pos u).le (by exact_mod_cast hd))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (difference_bound χ hx) (Real.exp_pos _).le).trans ?_
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  exact le_of_eq (by ring)

end FromPI
end

#print axioms FromPI.imprimitive
#print axioms FromPI.difference_bound
