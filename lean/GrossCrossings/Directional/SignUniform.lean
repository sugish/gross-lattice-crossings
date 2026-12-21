import GrossCrossings.Directional.SignTorsion
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform ordered sample of four distinct labels

There are `n` free columns and one fixed positive column. The exact
signed relation has probability asymptotic to `3 * (3/8)^n`.
For a relation in the group the constant is `4` if there is a local
order four, and `3` otherwise. These results concern uniform sampling
without replacement. They do not describe the first four arrivals.
-/

namespace GrossCrossings.Directional.SignUniform

open Finset Filter Topology SignQuadruples SignTorsion
noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- All ordered quadruples with distinct rows. -/
def sample : Finset (ι → Column) := by
  classical
  exact univ.filter Distinct

@[simp] theorem mem_sample {X : ι → Column} : X ∈ sample ι ↔ Distinct X := by
  classical
  simp [sample]

/-- Reading the four rows is a bijection with injections into the label set. -/
def rowsEquiv : ↥(sample ι) ≃ (Fin 4 ↪ (ι → Bool)) where
  toFun X := ⟨fun i j => X.val j i, (mem_sample ι).mp X.property⟩
  invFun f := ⟨fun j i => f i j, (mem_sample ι).mpr f.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The falling factorial `M(M-1)(M-2)(M-3)`, with `M = 2^n`. -/
theorem sample_count :
    (sample ι).card = (2 ^ Fintype.card ι).descFactorial 4 := by
  rw [← Fintype.card_coe, Fintype.card_congr (rowsEquiv ι), Fintype.card_embedding_eq,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Uniform mass on ordered distinct quadruples. When the sample is
empty the division in the reals returns zero. -/
def probability (S : Finset (ι → Column)) : ℝ :=
  ((S ∩ sample ι).card : ℝ) / (sample ι).card

theorem probability_event (f : Bool) :
    probability ι (event ι f) = ((event ι f).card : ℝ) / (sample ι).card := by
  classical
  have h : event ι f ⊆ sample ι := by
    intro X hx
    exact (mem_sample ι).mpr (mem_filter.mp hx).2.2
  rw [probability, inter_eq_left.mpr h]

theorem sample_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (sample (Fin n)).card := by
  rw [sample_count, Fintype.card_fin]
  exact Nat.descFactorial_pos.mpr (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hn)

private theorem sample_scaled {n : ℕ} (hn : 2 ≤ n) :
    ((sample (Fin n)).card : ℝ) / 16^n =
      (1 - (1/2 : ℝ)^n) * (1 - 2 * (1/2 : ℝ)^n) * (1 - 3 * (1/2 : ℝ)^n) := by
  have h₄ : 4 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hn
  rw [sample_count, Fintype.card_fin]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ (2 : ℕ)^n),
    Nat.cast_sub (by omega : 2 ≤ (2 : ℕ)^n), Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^n)]
  have hs : (16 : ℝ)^n = ((2 : ℝ)^n)^4 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  push_cast
  rw [hs, div_pow, one_pow]
  field_simp

theorem sample_limit :
    Tendsto (fun n : ℕ => ((sample (Fin n)).card : ℝ) / 16^n) atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hone := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have h := ((hone.sub hz).mul (hone.sub (hz.const_mul 2))).mul (hone.sub (hz.const_mul 3))
  simp only [mul_zero, sub_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (sample_scaled hn).symm

private theorem numerator_limit (S : ℕ → ℕ) (a b c : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → S n + b * 4^n = a * 6^n + c * 2^n) :
    Tendsto (fun n : ℕ => (S n : ℝ) / 6^n) atTop (𝓝 (a : ℝ)) := by
  have hx : Tendsto (fun n : ℕ => (2/6 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hy : Tendsto (fun n : ℕ => (4/6 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := (tendsto_const_nhds (x := (a : ℝ)) |>.add
    (hx.const_mul (c : ℝ))).sub (hy.const_mul (b : ℝ))
  simp only [mul_zero, add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : (S n : ℝ) + b * (4 : ℝ)^n = a * (6 : ℝ)^n + c * (2 : ℝ)^n := by
    exact_mod_cast h n hn
  change (a : ℝ) + c * (2/6 : ℝ)^n - b * (4/6 : ℝ)^n = _
  rw [div_pow, div_pow]
  field_simp
  linarith only [he]

private theorem scaled_limit (f : Bool) (a b c : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → (event (Fin n) f).card + b * 4^n = a * 6^n + c * 2^n) :
    Tendsto (fun n : ℕ => probability (Fin n) (event (Fin n) f) / (3/8 : ℝ)^n)
      atTop (𝓝 (a : ℝ)) := by
  have h₁ := numerator_limit _ a b c h
  have ht := h₁.div sample_limit (by norm_num)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with n
  rw [probability_event, show (3/8 : ℝ) = 6/16 by norm_num, div_pow, div_div_div_comm]
  rfl

/-- Probability of the exact signed equation divided by `(3/8)^n`. -/
theorem exact_limit :
    Tendsto (fun n : ℕ => probability (Fin n) (event (Fin n) false) / (3/8 : ℝ)^n)
      atTop (𝓝 3) := by
  have he : ∀ n : ℕ, 1 ≤ n →
      (event (Fin n) false).card + 6 * 4 ^ n = 3 * 6 ^ n + 3 * 2 ^ n :=
    fun n _ => by simpa using exact_count (Fin n)
  simpa using scaled_limit false 3 6 3 he

/-- Probability with the order-four test at the fixed column. -/
theorem order_four_limit :
    Tendsto (fun n : ℕ => probability (Fin n) (event (Fin n) true) / (3/8 : ℝ)^n)
      atTop (𝓝 4) := by
  have he : ∀ n : ℕ, 1 ≤ n →
      (event (Fin n) true).card + 9 * 4 ^ n = 4 * 6 ^ n + 6 * 2 ^ n := by
    intro n hn
    let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    simpa using mod_four_count (Fin n)
  simpa using scaled_limit true 4 9 6 he

/-- The finite probability on the actual group, for any choice of
generators of the stated orders. Only the existence of order four
affects its value. -/
theorem group_probability [Nonempty ι] {G : Type*} [AddCommGroup G]
    (t : G) (ht : (2 : ℕ) • t = 0) (U : Option ι → G) (hN : ∀ i, 3 ≤ addOrderOf (U i))
    (hp : Pairwise (fun i j => (addOrderOf (U i)).Coprime (addOrderOf (U j)))) :
    probability ι (groupEvent t U) =
      if ∃ i, addOrderOf (U i) = 4 then probability ι (event ι true)
      else probability ι (event ι false) := by
  classical
  split_ifs with h
  · have hs : groupEvent t U ⊆ sample ι := by
      intro X hx
      exact (mem_sample ι).mpr (mem_filter.mp hx).2.2
    have hc : (groupEvent t U).card = (event ι true).card := by
      have := mod_four_count ι
      have := count_group_with_four t ht U hN hp h
      omega
    rw [probability_event, probability, inter_eq_left.mpr hs, hc]
  · push Not at h
    rw [groupEvent_eq_exact t ht U hN hp h]

/-- The ambient groups, the shift and the location or
presence of order four may all vary with `n`. Even if the constant
alternates, the ratio to `C_n * (3/8)^n` tends to one. -/
theorem group_limit {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (t : ∀ n, G n) (U : ∀ n, Option (Fin n) → G n)
    (ht : ∀ᶠ n in atTop, (2 : ℕ) • t n = 0)
    (hN : ∀ᶠ n in atTop, ∀ i, 3 ≤ addOrderOf (U n i))
    (hp : ∀ᶠ n in atTop, Pairwise
      (fun i j => (addOrderOf (U n i)).Coprime (addOrderOf (U n j)))) :
    Tendsto (fun n : ℕ => probability (Fin n) (groupEvent (t n) (U n)) /
      ((if ∃ i, addOrderOf (U n i) = 4 then 4 else 3) * (3/8 : ℝ)^n)) atTop (𝓝 1) := by
  have h₃ := exact_limit.div_const (3 : ℝ)
  have h₄ := order_four_limit.div_const (4 : ℝ)
  rw [div_self (by norm_num : (3 : ℝ) ≠ 0)] at h₃
  rw [div_self (by norm_num : (4 : ℝ) ≠ 0)] at h₄
  rw [tendsto_def] at h₃ h₄ ⊢
  intro S hS
  filter_upwards [h₃ S hS, h₄ S hS, ht, hN, hp, eventually_ge_atTop 1]
    with n ha hb h₁ h₂ h₃ hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp only [Set.mem_preimage] at ha hb ⊢
  rw [group_probability _ _ h₁ _ h₂ h₃, mul_comm, div_mul_eq_div_div]
  split_ifs <;> assumption

end
end GrossCrossings.Directional.SignUniform
