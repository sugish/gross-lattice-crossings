import GrossCrossings.Directional.PartnerScaleBox
import Mathlib.Tactic.FieldSimp

/-!
# Integer cutoffs at the one-seventh grid scale

A box constant C gives a common integer diameter and an upper limit for
the divisor arguments. The identity B T = R² keeps this limit quadratic
even after rounding the two nested ceilings in the variance estimate.
-/

namespace GrossCrossings.Directional.PartnerGridScale

open Filter Finset PartnerScale
noncomputable section

def factor (C : ℝ) := 2 * |C| + 1

def width (C R : ℝ) : ℕ := ⌈2 * |C| * B R⌉₊

def cutoff (C R : ℝ) : ℕ := ⌈(2 + 3 * factor C) * R^2⌉₊

theorem factor_one (C : ℝ) : 1 ≤ factor C :=
  le_add_of_nonneg_left (by positivity)

theorem factor_pos (C : ℝ) : 0 < factor C := zero_lt_one.trans_le (factor_one C)

variable {η R C : ℝ} {D : ℕ}

theorem scales (hη : 1/7 ≤ η) (hu : η ≤ 1) (hR : 2 ≤ R) :
    0 < delta η R ∧ delta η R ≤ 1 ∧ 1 ≤ delta η R * T R ∧
    1 ≤ T R ∧ T R ≤ R ∧ 1 ≤ B R ∧ B R * T R = R^2 := by
  have h₁ : 1 ≤ R := by linarith only [hR]
  have hr : 0 < R := zero_lt_one.trans_le h₁
  refine ⟨by unfold delta X; positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [delta, div_le_one (sq_pos_of_pos hr), X, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith only [hu])
  · rw [deltaT_eq _ hr]
    exact Real.one_le_rpow h₁ (sub_nonneg.mpr hη)
  · rw [T_eq hr]
    exact Real.one_le_rpow h₁ (by norm_num)
  · rw [T_eq hr]
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ (show (6/7:ℝ) ≤ 1 by norm_num)
  · rw [B_eq hr]
    exact Real.one_le_rpow h₁ (by norm_num)
  · rw [B_eq hr, T_eq hr, ← Real.rpow_add hr, ← Real.rpow_natCast]
    congr 1
    norm_num

theorem diameter {E : ℕ}
    (hd : |(D:ℝ) - R^2| ≤ C * B R) (he : |(E:ℝ) - R^2| ≤ C * B R)
    (hb : 0 ≤ B R) : ((E:ℤ)-D).natAbs ≤ width C R := by
  have h : |(E:ℝ)-D| ≤ 2 * |C| * B R := by
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C) hb
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
    obtain ⟨he₁,he₂⟩ := abs_le.mp he
    rw [abs_le]
    constructor <;> linarith only [hc,hd₁,hd₂,he₁,he₂]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact h.trans (Nat.le_ceil _)

theorem width_le (C : ℝ) (hb : 1 ≤ B R) : (width C R:ℝ) ≤ factor C * B R := by
  have hb' := zero_le_one.trans hb
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * |C| * B R by positivity)
  unfold width factor
  linarith only [hb,h]

theorem cutoff_le (C : ℝ) (hR : 2 ≤ R) :
    (cutoff C R:ℝ) ≤ (3 + 3 * factor C) * R^2 := by
  have hc := factor_pos C
  have h := Nat.ceil_lt_add_one (show 0 ≤ (2 + 3 * factor C) * R^2 by positivity)
  unfold cutoff
  nlinarith only [h,hR]

theorem ceil_bounds {δ T : ℝ} (ht : 1 ≤ T)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 1 ≤ δ * T) :
    let P := ⌈δ * T⌉₊
    1 ≤ (P:ℝ) ∧ (P:ℝ) ≤ 2 * T ∧ (⌈(P:ℝ)/δ⌉₊:ℝ) ≤ 3 * T := by
  intro P
  have hP : (P:ℝ) ≤ 2 * (δ*T) := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hs)
    unfold P
    linarith only [h,hs]
  have hp : (P:ℝ)/δ ≤ 2*T := by
    rw [div_le_iff₀ hδ]
    linarith only [hP]
  have hi := Nat.ceil_lt_add_one (show 0 ≤ (P:ℝ)/δ by positivity)
  refine ⟨hs.trans (Nat.le_ceil _), hP.trans ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hu (zero_le_one.trans ht)
    linarith only [h]
  · linarith only [hi,hp,ht]

/-- All three geometric comparisons required by the finite grid theorem. -/
theorem parameters (C : ℝ) (hη : 1/7 ≤ η) (hu : η ≤ 1) (hR : 2 ≤ R)
    (hd : |(D:ℝ) - R^2| ≤ (1/2) * R^2) :
    let δ := delta η R
    let P := ⌈δ * T R⌉₊
    1 < D ∧
    (width C R:ℝ) / ((D:ℝ)*δ) ≤ 2 * factor C / (δ * T R) ∧
    ⌈(P:ℝ)/δ⌉₊ * width C R ≤ cutoff C R ∧
    D + width C R ≤ cutoff C R := by
  intro δ P
  obtain ⟨hδ,hδ',hs,ht,htr,hb,he⟩ := scales hη hu hR
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  have hd' : 1 < (D:ℝ) := by nlinarith only [hl,hR]
  have hd₀ : 0 < (D:ℝ) := zero_lt_one.trans hd'
  have hf := factor_pos C
  have hw := width_le C hb
  have hw' : (width C R:ℝ) * T R ≤ factor C * R^2 := by
    rw [← he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (zero_le_one.trans ht)
  have hz : (2 + 3 * factor C) * R^2 ≤ (cutoff C R:ℝ) := Nat.le_ceil _
  refine ⟨by exact_mod_cast hd', ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos hd₀ hδ) (zero_lt_one.trans_le hs)]
    have h : (width C R:ℝ) * T R ≤ 2 * factor C * D := by
      exact hw'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hl hf.le])
    have hm := mul_le_mul_of_nonneg_right h hδ.le
    linarith only [hm]
  · have hp : (⌈(P:ℝ)/δ⌉₊:ℝ) ≤ 3 * T R := (ceil_bounds ht hδ hδ' hs).2.2
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (width C R))
    linarith only [hm,hw',hz,sq_nonneg R]
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (width C R))
    linarith only [hr,hm,hw',hz,sq_nonneg R,Nat.cast_nonneg (α := ℝ) (width C R)]

end
end GrossCrossings.Directional.PartnerGridScale
