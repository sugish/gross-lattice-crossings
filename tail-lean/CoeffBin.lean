import Multiplicity24
import BinTail

/-!
# Local zero counts control the Gross frequency bins

The input counts zeros with multiplicity, one character at a time.
All occurrences of the same ordinate are combined before taking norms.
No bound on multiplicity at an individual ordinate is needed.
-/

noncomputable section
namespace CoeffBin

open GrossTail24 GrossSeries24 Multiplicity24 Finset

def part (a : ZMod 24) (d : ℕ) (t : ℝ) : ℂ :=
  scale d (point t) * coeff a (point t)

/-- Each signed bin of length one, for each of the eight characters. -/
def orderBound (F : ℝ → Finset ℝ) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ (n : ℤ) (χ : Char24),
    (∑ t ∈ F r with ⌊t⌋ = n, (analyticOrderNatAt (entireL χ) (point t) : ℝ)) ≤
      C * Real.log (2 + |(n : ℝ)|)

/-- The lower bound from the real part also handles bins touching zero. -/
theorem bin_le {t : ℝ} {n : ℤ} (ht : ⌊t⌋ = n) :
    1 + |(n : ℝ)| ≤ 5 * ‖point t‖ := by
  subst n
  have hre := Complex.abs_re_le_norm (point t)
  have him := Complex.abs_im_le_norm (point t)
  rw [re_point, abs_of_pos (by norm_num)] at hre
  rw [im_point] at him
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t, le_abs_self t, neg_le_abs t]

theorem scale_le (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 25) {t : ℝ} {n : ℤ}
    (ht : ⌊t⌋ = n) : ‖scale d (point t)‖ ≤ 25 / (1 + |(n : ℝ)|) := by
  have hn : ‖phase d t‖ = 1 := by
    rw [phase, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hs : Real.sqrt d ≤ 5 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by norm_num; exact_mod_cast hd'⟩
  rw [scale, scale_phase d hd, norm_div, norm_mul, hn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr (point_ne t)) (by positivity)).mpr
  calc
    _ ≤ 5 * (1 + |(n : ℝ)|) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by linarith [bin_le ht]

/-- Taking absolute values after combining coincident zeros costs at most
the average of their multiplicities. -/
theorem coeff_le (a : ZMod 24) (t : ℝ) :
    ‖coeff a (point t)‖ ≤
      (8 : ℝ)⁻¹ * ∑ χ : Char24, (analyticOrderNatAt (entireL χ) (point t) : ℝ) := by
  rw [coeff, norm_mul, norm_inv, Complex.norm_natCast, show Nat.totient 24 = 8 by decide,
    Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  apply sum_le_sum
  intro χ _
  rw [norm_mul, norm_neg, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)

theorem averaged_orders {F : ℝ → Finset ℝ} {C : ℝ} (H : orderBound F C)
    (a : ZMod 24) (r : ℝ) (hr : 0 ≤ r) (n : ℤ) :
    (∑ t ∈ F r with ⌊t⌋ = n, ‖coeff a (point t)‖) ≤ C * Real.log (2 + |(n : ℝ)|) := by
  have hn : Fintype.card Char24 = 8 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  apply le_trans (sum_le_sum (fun t _ => coeff_le a t))
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ (8 : ℝ)⁻¹ * ∑ _χ : Char24, C * Real.log (2 + |(n : ℝ)|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => H r hr n χ)) (by positivity)
    _ = _ := by rw [sum_const, card_univ, hn, nsmul_eq_mul]; norm_num; ring

theorem mass_le {F : ℝ → Finset ℝ} {C : ℝ} (H : orderBound F C)
    (a : ZMod 24) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 25)
    (r : ℝ) (hr : 0 ≤ r) (n : ℤ) :
    BinTail.mass (F r) (part a d) n ≤
      (25 * C) * Real.log (2 + |(n : ℝ)|) / (1 + |(n : ℝ)|) := by
  unfold BinTail.mass BinTail.slot
  calc
    _ ≤ ∑ t ∈ F r with ⌊t⌋ = n, 25 / (1 + |(n : ℝ)|) * ‖coeff a (point t)‖ := by
      apply Finset.sum_le_sum
      intro t ht
      rw [part, norm_mul]
      exact mul_le_mul_of_nonneg_right (scale_le d hd hd' (mem_filter.mp ht).2) (norm_nonneg _)
    _ ≤ (25 / (1 + |(n : ℝ)|)) * (C * Real.log (2 + |(n : ℝ)|)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (averaged_orders H a r hr n) (by positivity)
    _ = _ := by ring

/-- The four-scale coefficient uses a common finite height cutoff. -/
theorem mass_four_le {F : ℝ → Finset ℝ} {C : ℝ} (H : orderBound F C)
    (r : ℝ) (hr : 0 ≤ r) (n : ℤ) :
    BinTail.mass (F r) (fun t => four coeff (point t)) n ≤
      (100 * C) * Real.log (2 + |(n : ℝ)|) / (1 + |(n : ℝ)|) := by
  have h : BinTail.mass (F r) (fun t => four coeff (point t)) n ≤
      BinTail.mass (F r) (part 13 3) n + BinTail.mass (F r) (part 17 1) n +
      BinTail.mass (F r) (part 19 5) n + BinTail.mass (F r) (part 23 25) n := by
    simp only [BinTail.mass, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    change ‖part 13 3 t + part 17 1 t + part 19 5 t + part 23 25 t‖ ≤ _
    calc
      _ ≤ ‖part 13 3 t + part 17 1 t + part 19 5 t‖ + ‖part 23 25 t‖ := norm_add_le _ _
      _ ≤ _ := by
        linarith only [norm_add_le (part 13 3 t + part 17 1 t) (part 19 5 t),
          norm_add_le (part 13 3 t) (part 17 1 t)]
  have h13 := mass_le H 13 3 (by decide) (by decide) r hr n
  have h17 := mass_le H 17 1 (by decide) (by decide) r hr n
  have h19 := mass_le H 19 5 (by decide) (by decide) r hr n
  have h23 := mass_le H 23 25 (by decide) (by decide) r hr n
  refine h.trans ((add_le_add (add_le_add (add_le_add h13 h17) h19) h23).trans ?_)
  exact le_of_eq (by ring)

end CoeffBin
end

#print axioms CoeffBin.bin_le
#print axioms CoeffBin.scale_le
#print axioms CoeffBin.coeff_le
#print axioms CoeffBin.averaged_orders
#print axioms CoeffBin.mass_le
#print axioms CoeffBin.mass_four_le
