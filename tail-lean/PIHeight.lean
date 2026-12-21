import PITerms

/-!
# Removing a pair of endpoint ordinates

The primitive formula uses |Im ρ| < T while the moving spectrum uses ≤ T.
On the critical line at most the two points with ordinates ±T are affected.
For x = d T it suffices to bound |x^ρ| by x, with no isolation of zeros.
-/

noncomputable section
namespace FromPI
open GrossTail24 Multiplicity24 ExplicitInput Filter Topology
open scoped Classical

private theorem edge_order {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C)
    (χ : Char24) {T t : ℝ} (hT : 3 ≤ T) (ht : |t| = T) :
    (analyticOrderNatAt (entireL χ) (point t) : ℝ) ≤ 2*C*Real.log T := by
  have h := hm (fun _ => {t}) 0 le_rfl ⌊t⌋ χ
  have hs : ({t} : Finset ℝ).filter (fun v => ⌊v⌋ = ⌊t⌋) = {t} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun hv => ⟨hv, congrArg Int.floor hv⟩⟩
  rw [hs, Finset.sum_singleton] at h
  have hf : |(⌊t⌋ : ℝ)| ≤ T+1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t, le_abs_self t, neg_le_abs t]
  have hl := Real.log_le_log (by positivity : 0 < 2 + |(⌊t⌋ : ℝ)|)
    (show 2 + |(⌊t⌋ : ℝ)| ≤ T^2 by nlinarith)
  rw [Real.log_pow] at hl
  norm_num at hl
  exact h.trans ((mul_le_mul_of_nonneg_left hl hc).trans_eq (by ring))

private theorem edge_term {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C)
    (χ : Char24) (d : ℕ) (hd : 1 ≤ d)
    {T t : ℝ} (hT : 3 ≤ T) (ht : |t| = T) :
    ‖term χ (d*T) (point t)‖ ≤ 2*C*Real.log T*d := by
  have hpos : 0 < T := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ T by linarith)
  have hx : 1 ≤ (d:ℝ)*T :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by linarith)
  have hex : ‖Complex.exp (point t * (Real.log ((d:ℝ)*T) : ℂ))‖ ≤ (d:ℝ)*T := by
    rw [Complex.norm_exp, Complex.mul_re, re_point, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact (Real.exp_le_exp.mpr (show 1/2*Real.log ((d:ℝ)*T) ≤ Real.log ((d:ℝ)*T) by
      linarith [Real.log_nonneg hx])).trans_eq (Real.exp_log (by linarith))
  have hden := Complex.abs_im_le_norm (point t)
  rw [im_point, ht] at hden
  rw [term, norm_div, norm_mul, Complex.norm_natCast,
    div_le_iff₀ (hpos.trans_le hden)]
  calc
    _ ≤ 2*C*Real.log T * ((d:ℝ)*T) :=
      mul_le_mul (edge_order hc hm χ hT ht) hex (norm_nonneg _) (by positivity)
    _ = 2*C*Real.log T*d * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private def edge (χ : Char24) (T : ℝ) : Finset ℂ :=
  (zeros χ T).filter (fun z => ¬ |z.im| < T)

private theorem edge_point (χ : Char24) {T : ℝ} {z : ℂ} (hz : z ∈ edge χ T) :
    ∃ t : ℝ, |t| = T ∧ point t = z := by
  obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (zeros_subset χ T hz)
  have he := le_antisymm (mem_zeros.mp hz).2.2.1 (le_of_not_gt hn)
  exact ⟨t,by simpa using he,rfl⟩

theorem edge_le {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C)
    (χ : Char24) (d : ℕ) (hd : 1 ≤ d) {T : ℝ} (hT : 3 ≤ T) :
    ‖zsum χ (d*T) T - strict χ (d*T) T‖ ≤ 4*C*d*Real.log T := by
  have hsub : edge χ T ⊆ {point T,point (-T)} := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := edge_point χ hz
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at ht
      simp [ht]
    · rw [abs_of_nonpos h] at ht
      simp [show t = -T by linarith]
  have hcard : ((edge χ T).card : ℝ) ≤ 2 := by
    have h : (edge χ T).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by
        apply (Finset.card_insert_le _ _).trans
        simp)
    exact_mod_cast h
  have he : zsum χ (d*T) T - strict χ (d*T) T =
      ∑ z ∈ edge χ T, term χ (d*T) z := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (zeros χ T) (fun z => |z.im| < T)
      (term χ (d*T))).symm
  have hlog := Real.log_nonneg (show 1 ≤ T by linarith)
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ edge χ T, 2*C*Real.log T*d := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨t,ht,rfl⟩ := edge_point χ hz
      exact edge_term hc hm χ d hd hT ht
    _ ≤ 2 * (2*C*Real.log T*d) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem ends {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C)
    (χ : Char24) (d : ℕ) (hd : 1 ≤ d) :
    negligible (fun x T => ExplicitInput.zsum χ x T - strict χ x T) d := by
  have hl : Tendsto (fun u : ℝ => u * Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr' ?_
    filter_upwards with u
    rw [Real.rpow_one, show -(1/2:ℝ) * u = -u/2 by ring]
  have h := hl.const_mul (4*C*d)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3:ℝ))] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he := edge_le hc hm χ d hd hu
  rw [Real.log_exp] at he
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (by ring)

end FromPI
end

#print axioms FromPI.edge_le
#print axioms FromPI.ends
