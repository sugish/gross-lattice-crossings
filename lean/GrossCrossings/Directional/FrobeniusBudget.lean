import GrossCrossings.Directional.FrobeniusDyadic

/-!
# Normalization of a dyadic Frobenius threshold

Use the lower open edge `Aᵢ/2` in each coordinate. In particular, the
normalization uses exactly `2^n` and yields a strict upper bound for
the proposed budget when the original strict tail condition holds.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusDyadic

namespace GrossCrossings.Directional.FrobeniusBudget

variable {ι : Type*} [Fintype ι] {q n : ℕ} {Y R : ℝ} {a j : ι → ℕ}

def c (n : ℕ) : ℝ := 200 * n * ((n : ℝ) + 2)

noncomputable def J (Y : ℝ) (j : ι → ℕ) : ℝ :=
  Y * (2 : ℝ) ^ (((∑ i, j i : ℕ) : ℝ) / (Fintype.card ι : ℝ))

noncomputable def delta (q : ℕ) (Y : ℝ) (j : ι → ℕ) : ℝ := J Y j / (q : ℝ) ^ 2

theorem c_pos (hn : 0 < n) : 0 < c n := by
  unfold c
  positivity

theorem J_pos (hY : 0 < Y) (j : ι → ℕ) : 0 < J Y j :=
  mul_pos hY (Real.rpow_pos_of_pos (by norm_num) _)

theorem delta_pos (hq : 0 < q) (hY : 0 < Y) (j : ι → ℕ) : 0 < delta q Y j :=
  div_pos (J_pos hY j) (by positivity)

theorem J_pow (hn : Fintype.card ι ≠ 0) (Y : ℝ) (j : ι → ℕ) :
    J Y j ^ Fintype.card ι = Y ^ Fintype.card ι * (2 : ℝ) ^ (∑ i, j i) := by
  rw [J, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    div_mul_cancel₀ _ (by exact_mod_cast hn : (Fintype.card ι : ℝ) ≠ 0), Real.rpow_natCast]

/-- For each tail threshold the same positive parameter works in all boxes. -/
theorem exists_Y (hn : 0 < n) (hq : 0 < q) (hR : 0 < R) :
    ∃ Y : ℝ, 0 < Y ∧ R ^ n * Y ^ n * (q : ℝ) = (2 * c n) ^ n * (q : ℝ) ^ n := by
  let A := (2 * c n) ^ n * (q : ℝ) ^ n / (R ^ n * (q : ℝ))
  have hc := c_pos hn
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A ^ (n : ℝ)⁻¹, Real.rpow_pos_of_pos ha _, ?_⟩
  rw [Real.rpow_inv_natCast_pow ha.le hn.ne']
  unfold A
  field_simp

/-- The coordinate product cancels the box-dependent part of `J`. -/
theorem delta_q_prod (hn : Fintype.card ι ≠ 0) (hq : 0 < q) (Y : ℝ) (j : ι → ℕ) :
    (delta q Y j * q) ^ Fintype.card ι * (∏ i, side q j i) = Y ^ Fintype.card ι := by
  have hd : delta q Y j * q = J Y j / q := by unfold delta; field_simp
  rw [hd, div_pow, J_pow hn, prod_side]
  field_simp

theorem normalized_delta_prod (hn : Fintype.card ι ≠ 0) (hq : 0 < q) (j : ι → ℕ)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι) :
    R ^ Fintype.card ι * q * (∏ i, side q j i) * delta q Y j ^ Fintype.card ι =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι := by
  apply mul_right_cancel₀ (show (q : ℝ) ^ Fintype.card ι ≠ 0 by positivity)
  rw [← hY, ← delta_q_prod hn hq Y j, mul_pow]
  ring

theorem budget_pow (hn : Fintype.card ι ≠ 0) (hq : 0 < q) (hY₀ : 0 < Y) (j : ι → ℕ)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι) :
    (c (Fintype.card ι) / delta q Y j) ^ Fintype.card ι =
      R ^ Fintype.card ι * q * ((∏ i, side q j i) / 2 ^ Fintype.card ι) := by
  have he := normalized_delta_prod hn hq j hY
  rw [mul_pow] at he
  have hd := delta_pos hq hY₀ j
  rw [div_pow]
  field_simp
  linarith

/-- A tail event supplies a strict budget for each containing box. -/
theorem budget_lt_f (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hR : 0 < R) (hY₀ : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (hx : InBox q j a) (hZ : R < Z a q) :
    c (Fintype.card ι) / delta q Y j < (f a q : ℝ) := by
  have hn₀ : Fintype.card ι ≠ 0 := by omega
  have hq₀ : 0 < q := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha (i : ι) : (0 : ℝ) < a i := (half_pos (side_pos hq₀ j i)).trans (hx i).1
  have hp : 0 < ∏ i, (a i : ℝ) := prod_pos fun i _ => ha i
  have hpow := pow_lt_pow_left₀ hZ hR.le hn₀
  rw [Z_pow _ _ hn₀, lt_div_iff₀ (by positivity), ← mul_assoc] at hpow
  apply lt_of_pow_lt_pow_left₀ (Fintype.card ι) (by positivity)
  rw [budget_pow hn₀ hq₀ hY₀ j hY]
  exact (mul_lt_mul_of_pos_left (prod_bounds hq₀ hx).1 (by positivity)).trans hpow

theorem budget_le_f (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hR : 0 < R) (hY₀ : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (ha : ∀ i, 0 < a i ∧ a i ≤ q) (hj : ∀ i, j i = level q (a i)) (hZ : R < Z a q) :
    c (Fintype.card ι) / delta q Y j ≤ (f a q : ℝ) := by
  have hx : InBox q j a := (inBox_iff (by omega) ha).mpr (funext fun i => (hj i).symm)
  exact (budget_lt_f hn hq hR hY₀ hY hx hZ).le

end GrossCrossings.Directional.FrobeniusBudget
