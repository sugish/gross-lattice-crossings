import GrossCrossings.Directional.FrobeniusMoments
import GrossCrossings.Directional.FrobeniusUniformTail

/-!
# Subcritical moments at a fixed last generator

For each natural order s below the critical exponent n, the dyadic
weights save at least one factor 2⁻ʲ. A logarithmic loss in the weak
tail can therefore be summed uniformly, including at s = n - 1.
-/

namespace GrossCrossings.Directional.FrobeniusSubcritical

open Finset FrobeniusMoments FrobeniusWitness

variable {ι : Type*} [Fintype ι] {q s : ℕ}

noncomputable def average (ι : Type*) [Fintype ι] (q s : ℕ) : ℝ :=
  (∑ a ∈ sample ι q, Z a q ^ s) / (sample ι q).card

noncomputable def layer (ι : Type*) [Fintype ι] (q s : ℕ) (R : ℝ) : ℝ :=
  R ^ s * (tail ι q R).card / (sample ι q).card

/-- An exact finite sum with its remainder. -/
theorem geometric (N : ℕ) :
    (∑ j ∈ range N, (1 + (j : ℝ)) / 2 ^ j) + (2 * (N : ℝ) + 4) / 2 ^ N = 4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, pow_succ]
    refine Eq.trans ?_ ih
    ring

private theorem layer_le (hs : s < Fintype.card ι) {R : ℝ} (hR : 1 ≤ R) :
    layer ι q s R ≤ weak ι q R / R := by
  have hp := zero_lt_one.trans_le hR
  rw [le_div_iff₀ hp, layer, weak, div_mul_eq_mul_div, mul_right_comm, ← pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hs) (by positivity)

theorem dyadic_layer_le (hs : s < Fintype.card ι) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ R : ℝ, 1 ≤ R → weak ι q R ≤ K * (1 + Real.log R)) (j : ℕ) :
    layer ι q s (2 ^ j) ≤ (1 + (j : ℝ)) / 2 ^ j * K := by
  have hR : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hl : Real.log ((2 : ℝ) ^ j) ≤ j := by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  refine (layer_le hs hR).trans ?_
  rw [div_mul_eq_mul_div, mul_comm _ K]
  exact div_le_div_of_nonneg_right
    ((hw _ hR).trans (mul_le_mul_of_nonneg_left (add_le_add_right hl _) hK)) (by positivity)

private theorem layers_le [Nonempty ι] (hq : 0 < q) :
    average ι q s ≤ 1 + ((2 : ℝ) ^ s - 1) *
      ∑ j ∈ range (terminal (Fintype.card ι) q), layer ι q s (2 ^ j) := by
  let N := terminal (Fintype.card ι) q
  have hpos : (0 : ℝ) < (sample ι q).card := by exact_mod_cast sample_card_pos ι hq
  calc
    average ι q s ≤ (∑ a ∈ sample ι q, layers s N 2 (Z a q)) / (sample ι q).card := by
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) hpos.le
      intro a ha
      obtain ⟨hx, hp⟩ := mem_sample.mp ha
      exact (pointwise s N (by norm_num : (1 : ℝ) ≤ 2)
        (one_le_Z hp hq (fun i => (hx i).1) Fintype.card_ne_zero)
        (terminal_covers hq ha).le).1
    _ = _ := by
      rw [sum_layers (sample ι q) (fun a => Z a q), add_div, div_self hpos.ne']
      simp only [N, layer, tail, div_eq_mul_inv, sum_mul, mul_assoc]

/-- The only probabilistic input is the weak-tail inequality at R ≥ 1. -/
theorem of_weak (hq : 0 < q) (hs : s < Fintype.card ι) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ R : ℝ, 1 ≤ R → weak ι q R ≤ K * (1 + Real.log R)) :
    average ι q s ≤ 1 + ((2 : ℝ) ^ s - 1) * (4 * K) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_le s |>.trans_lt hs)
  refine (layers_le hq).trans (add_le_add_right ?_ _)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  let N := terminal (Fintype.card ι) q
  calc
    ∑ j ∈ range N, layer ι q s (2 ^ j) ≤
        (∑ j ∈ range N, (1 + (j : ℝ)) / 2 ^ j) * K := by
      rw [sum_mul]
      exact sum_le_sum fun j _ => dyadic_layer_le hs hK hw j
    _ ≤ 4 * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (2 * (N : ℝ) + 4) / 2 ^ N)).trans_eq
        (geometric N)

/-- The bound is independent of the fixed last generator. -/
theorem upper (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hs : s < Fintype.card ι) :
    average ι q s ≤ 1 + ((2 : ℝ) ^ s - 1) * (4 * FrobeniusUniformTail.K (Fintype.card ι)) :=
  of_weak (by omega) hs (FrobeniusUniformTail.K_pos hn).le
    (fun _ hR => FrobeniusUniformTail.upper hn hq hR)

theorem uniform {n : ℕ} (hn : 2 ≤ n) (hs : s < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 1 < q → average (Fin n) q s ≤ B := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hs' : s < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  refine ⟨_, ?_, fun _ hq => upper hn' hq hs'⟩
  have hp : 0 ≤ (2 : ℝ) ^ s - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hk := FrobeniusUniformTail.K_pos hn'
  positivity

end GrossCrossings.Directional.FrobeniusSubcritical
