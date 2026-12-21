import Main
import PIClosed

/-!
# A prime number theorem for a primitive character of any fixed modulus

Take the explicit formula at x = T^4. Counting zeros in unit intervals
gives O(T log T) with multiplicities. Even the crude bound 2 T² for
each zero term makes the whole sum negligible compared with x.
-/

noncomputable section
namespace LowerLaw
open PI PI.EF Filter Topology DirichletCharacter
open scoped Classical
variable {N : ℕ} [NeZero N]

private theorem count_le {C : ℝ} (hC : 0 ≤ C) (hW : ZerosWindowWith C)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    (B : Finset ℂ) (hB : ∀ z ∈ B, z ∈ ZerosBelow χ T) :
    ∑ z ∈ B, (mult χ z : ℝ) ≤ 2 * T * (2 * C * Real.log (N * (4 * T))) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht : 0 < T := by linarith
  have hs : ∀ z ∈ B, ⌊|z.im|⌋₊ ∈ Finset.range (⌊T⌋₊+1) := by
    intro z hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hB z hz).2.2.1.le))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ℂ => ⌊|z.im|⌋₊) hs]
  have hlog := Real.log_le_log (show 0 < (N:ℝ) * (T + 3) by positivity)
    (show (N:ℝ) * (T + 3) ≤ N * (4*T) from mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hpos := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hn (show 1 ≤ 4*T by linarith))
  calc
    _ ≤ ∑ _i ∈ Finset.range (⌊T⌋₊+1), 2 * C * Real.log (N * (4*T)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiT : (i : ℝ) ≤ T :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (Nat.floor_le ht.le)
      refine (sum_mult_le_of_subset χ (hW N χ hχ i).1 (hW N χ hχ (-i)).1 _ ?_).trans ?_
      · intro z hz
        obtain ⟨hzb, rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        obtain ⟨h₀,h₁,_,hL⟩ := hB z hzb
        exact mem_window_of_abs χ h₀ h₁ hL (abs_le.mpr
          ⟨by linarith [Nat.floor_le (abs_nonneg z.im)], by linarith [Nat.lt_floor_add_one |z.im|]⟩)
      · have ha : |(i:ℝ)| ≤ T+1 := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
        have hb : |-(i:ℝ)| ≤ T+1 := by rwa [abs_neg]
        linarith [wsum_le hC hW χ hχ ht.le ha, wsum_le hC hW χ hχ ht.le hb,
          mul_le_mul_of_nonneg_left hlog hC]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le ht.le]) (by positivity)

private theorem zero_sum_le {C : ℝ} (hC : 0 ≤ C) (hW : ZerosWindowWith C)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ‖∑ᶠ z ∈ ZerosBelow χ T, (mult χ z : ℂ) * (((T^4 : ℝ) : ℂ) ^ z / z)‖ ≤
      2*T*(2*C*Real.log (N*(4*T))) * (2*T^2) := by
  have ht : 0 < T := by linarith
  let hfin := zerosBelow_finite hW χ hχ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (count_le hC hW χ hχ hT hfin.toFinset (fun z hz => hfin.mem_toFinset.mp hz))
    (show 0 ≤ 2*T^2 by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h₀,h₁,_,hL⟩ := hfin.mem_toFinset.mp hz
  have hre := LFunction_eq_zero_re N χ z h₀ h₁ hL
  have hnorm : 1/2 ≤ ‖z‖ := hre ▸ (Complex.re_le_norm z)
  rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos
    (by positivity : 0 < T^4), hre, ← Real.sqrt_eq_rpow, show T^4=(T^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg T)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg T)]

private def rhs (N : ℕ) (A C K T : ℝ) : ℝ :=
  A * (T^4 * Real.log (N*T^4*T)^2 / T + Real.log (N*T^4) + K) +
    2*T*(2*C*Real.log (N*(4*T))) * (2*T^2)

private theorem monomial (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun u : ℝ => u^n * Real.exp (-c*u)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc

private theorem rhs_decay (N : ℕ) [NeZero N] (A C K : ℝ) :
    Tendsto (fun u : ℝ => rhs N A C K (Real.exp u) / (Real.exp u)^4) atTop (𝓝 0) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let a := A*(Real.log N)^2 + 8*C*(Real.log N + Real.log 4)
  let b := 10*A*Real.log N + 8*C
  let d := A*(Real.log N + K)
  have h := (((((monomial 0 1 (by norm_num)).const_mul a).add
    ((monomial 1 1 (by norm_num)).const_mul b)).add
    ((monomial 2 1 (by norm_num)).const_mul (25*A))).add
    ((monomial 0 4 (by norm_num)).const_mul d)).add
    ((monomial 1 4 (by norm_num)).const_mul (4*A))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with u
  have he := (Real.exp_pos u).ne'
  have he4 : Real.exp (-(4:ℝ)*u) = ((Real.exp u)^4)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_nat_mul]
    norm_num
  simp only [rhs, Real.log_mul hn.ne' (by positivity : (Real.exp u)^4 ≠ 0),
    Real.log_mul (by positivity : (N:ℝ) * (Real.exp u)^4 ≠ 0) he,
    Real.log_mul hn.ne' (by positivity : 4 * Real.exp u ≠ 0),
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) he, Real.log_pow, Real.log_exp,
    he4, neg_one_mul, Real.exp_neg]
  unfold a b d
  push_cast
  field_simp
  ring

theorem primitive_limit (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    Tendsto (fun x : ℝ => PI.psi0 χ x / (x : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hW⟩ := zerosWindow_closed
  obtain ⟨A,_,hA⟩ := explicitFormula_closed
  let K : ℝ := ∑ᶠ z ∈ ZerosBelow χ 1, (mult χ z : ℝ) / ‖z‖
  have ht : Tendsto (fun u : ℝ => psi0 χ ((Real.exp u)^4) / (((Real.exp u)^4 : ℝ) : ℂ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (rhs_decay N A C K)
    filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu
    have hx : Real.exp u ≤ (Real.exp u)^4 :=
      le_self_pow₀ (by linarith) (by decide)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let S := ∑ᶠ z ∈ ZerosBelow χ (Real.exp u),
      (mult χ z : ℂ) * ((((Real.exp u)^4 : ℝ) : ℂ) ^ z / z)
    calc
      _ = ‖psi0 χ ((Real.exp u)^4) + S - S‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hA N χ hχ _ _ hu hx).2
        (zero_sum_le hC.le hW χ hχ hu))
  have hl : Tendsto (fun x : ℝ => Real.log x / 4) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  refine (ht.comp hl).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he : (Real.exp (Real.log x / 4))^4 = x := by
    rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ) * (Real.log x / 4) = Real.log x by push_cast; ring,
      Real.exp_log hx]
  simp only [Function.comp_apply, he]

end LowerLaw
end
#print axioms LowerLaw.primitive_limit
