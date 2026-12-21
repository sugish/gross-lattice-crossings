import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted centred phases for the Frobenius problem

The modulus need not be prime. Taking a difference of the two real lifts
can only increase the distance measured using the centred residue.
-/

namespace GrossCrossings.Directional.FrobeniusPhase

noncomputable section

variable {ι : Type*} {P : ℕ}

/-- A centred representative of the i-th character phase, scaled by its box size. -/
def phase (a N : ι → ℕ) (t : ZMod P) (i : ι) : ℝ :=
  ((N i : ℝ) * (((a i : ZMod P) * t).valMinAbs : ℝ)) / (P : ℝ)

/-- Compare representatives by minimality, including ties at half an even modulus. -/
theorem centered_sub_le (hP : 0 < P) (x y : ZMod P) :
    |((x - y).valMinAbs : ℝ)| ≤ |(x.valMinAbs : ℝ) - (y.valMinAbs : ℝ)| := by
  let : NeZero P := ⟨hP.ne'⟩
  have h := ZMod.natAbs_min_of_le_div_two P (x - y).valMinAbs
    (x.valMinAbs - y.valMinAbs) (by simp only [Int.cast_sub, ZMod.coe_valMinAbs])
    (ZMod.natAbs_valMinAbs_le _)
  have hz := Int.ofNat_le.mpr h
  rw [Int.natCast_natAbs, Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem phase_sub_le (hP : 0 < P) (a N : ι → ℕ) (t s : ZMod P) (i : ι) :
    |phase a N (t - s) i| ≤ |phase a N t i - phase a N s i| := by
  unfold phase
  rw [mul_sub, ← sub_div, ← mul_sub (N i : ℝ), abs_div, abs_div, abs_mul, abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (centered_sub_le hP _ _) (abs_nonneg _)) (abs_nonneg _)

/-- A lower bound at every nonzero character gives pairwise separation. -/
theorem separated (hP : 0 < P) (a N : ι → ℕ)
    (h : ∀ t : ZMod P, t ≠ 0 → ∃ i, 50 < |phase a N t i|) :
    ∀ t s : ZMod P, t ≠ s → ∃ i, 50 < |phase a N t i - phase a N s i| := by
  intro t s hts
  obtain ⟨i, hi⟩ := h (t - s) (sub_ne_zero.mpr hts)
  exact ⟨i, hi.trans_le (phase_sub_le hP a N t s i)⟩

/-- The small-character hypothesis in integer coordinates. -/
theorem small_phase_iff (hP : 0 < P) (a N : ι → ℕ) (t : ZMod P) :
    (∀ i, |phase a N t i| ≤ 50) ↔
    ∃ b : ι → ℤ, ∀ i, (N i : ℤ) * |(t.val : ℤ) * a i - (P : ℤ) * b i| ≤ 50 * P := by
  let : NeZero P := ⟨hP.ne'⟩
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hz (i : ι) : |phase a N t i| ≤ 50 ↔
      (N i : ℤ) * |((a i : ZMod P) * t).valMinAbs| ≤ 50 * P := by
    unfold phase
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg (Nat.cast_nonneg (N i)),
      div_le_iff₀ hp]
    constructor <;> intro h <;> exact_mod_cast h
  constructor
  · intro h
    have hd (i : ι) : (P : ℤ) ∣ (t.val : ℤ) * a i - ((a i : ZMod P) * t).valMinAbs := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.coe_valMinAbs, mul_comm, sub_self]
    refine ⟨fun i => Classical.choose (hd i), fun i => ?_⟩
    rw [← Classical.choose_spec (hd i), sub_sub_cancel]
    exact (hz i).mp (h i)
  · rintro ⟨b, hb⟩ i
    apply (hz i).mpr
    have hr := ZMod.natAbs_min_of_le_div_two P ((a i : ZMod P) * t).valMinAbs
      ((t.val : ℤ) * a i - (P : ℤ) * b i)
      (by simp only [ZMod.coe_valMinAbs, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, sub_zero, mul_comm])
      (ZMod.natAbs_valMinAbs_le _)
    have hi := Int.ofNat_le.mpr hr
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at hi
    exact (mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg _)).trans (hb i)

/-- Lift a small nonzero character to a simultaneous integer relation. -/
theorem short_relation (hP : 0 < P) (a N : ι → ℕ) (t : ZMod P) (ht : t ≠ 0)
    (h : ∀ i, |phase a N t i| ≤ 50) :
    ∃ u : ℕ, 1 ≤ u ∧ u < P ∧ ∃ b : ι → ℤ, ∀ i,
      (N i : ℤ) * |(u : ℤ) * a i - (P : ℤ) * b i| ≤ 50 * P := by
  let : NeZero P := ⟨hP.ne'⟩
  exact ⟨t.val, ZMod.val_pos.mpr ht, ZMod.val_lt t, (small_phase_iff hP a N t).mp h⟩

/-- The box-size lower bound gives the error 100 K / L in each coordinate. -/
theorem short_real_relation (hP : 0 < P) (a N : ι → ℕ) (t : ZMod P) (ht : t ≠ 0)
    (h : ∀ i, |phase a N t i| ≤ 50)
    {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hN : ∀ i, L ≤ 2 * K * (N i : ℝ) * a i) :
    ∃ u : ℕ, 1 ≤ u ∧ u < P ∧ ∃ b : ι → ℤ, ∀ i,
      |(u : ℝ) / P * a i - (b i : ℝ)| ≤ 100 * K / L * a i := by
  obtain ⟨u, hu, huP, b, hb⟩ := short_relation hP a N t ht h
  refine ⟨u, hu, huP, b, fun i => ?_⟩
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hi : (N i : ℝ) * |(u : ℝ) * a i - (P : ℝ) * b i| ≤ 50 * P := by
    exact_mod_cast hb i
  rw [div_mul_eq_mul_div, div_sub' hp.ne', abs_div, abs_of_pos hp,
    div_mul_eq_mul_div, div_le_div_iff₀ hp hL]
  calc
    _ ≤ |(u : ℝ) * a i - (P : ℝ) * b i| * (2 * K * (N i : ℝ) * a i) :=
      mul_le_mul_of_nonneg_left (hN i) (abs_nonneg _)
    _ = 2 * K * a i * ((N i : ℝ) * |(u : ℝ) * a i - (P : ℝ) * b i|) := by ring
    _ ≤ 2 * K * a i * (50 * P) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end

end GrossCrossings.Directional.FrobeniusPhase
