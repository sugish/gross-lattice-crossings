import GrossCrossings.Directional.FrobeniusWitness

/-!
# The forbidden residue for a finite product of interval sums

All generators have positive multiplicities. If the sum using the
indexed entries is strictly below the last gap, congruence to that gap
would supply a positive multiplicity of the final generator as well.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusGap

variable {ι : Type*} {h q K : ℕ} {a N : ι → ℕ} {L : ℝ}
variable {U : ι → Fin h → ℕ}

/-- Each generator must occur once before the independent draws are added. -/
def coeff (U : ι → Fin h → ℕ) (i : ι) : ℕ :=
  1 + ∑ j, U i j

theorem coeff_pos (U : ι → Fin h → ℕ) (i : ι) : 0 < coeff U i :=
  Nat.add_pos_left (by decide) _

theorem coeff_le (hh : 0 < h) (hU : ∀ i j, U i j < N i) (i : ι) :
    coeff U i ≤ h * N i := by
  have hs : ∑ j, (U i j + 1) ≤ ∑ _ : Fin h, N i :=
    sum_le_sum fun j _ => hU i j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hs
  unfold coeff
  omega

variable [Fintype ι]

/-- Sum of the first generators only, as an integer before reduction modulo q. -/
def total (a : ι → ℕ) (U : ι → Fin h → ℕ) : ℕ :=
  ∑ i, a i * coeff U i

theorem total_le (a : ι → ℕ) (hh : 0 < h) (hU : ∀ i j, U i j < N i) :
    total a U ≤ h * ∑ i, a i * N i := by
  rw [total, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (coeff_le hh hU i)

/-- A positive indexed sum below the last gap cannot have its residue. -/
theorem avoid_residue (hp : Primitive a q) (hq : 0 < q)
    {x : ι → ℕ} (hx : ∀ i, 0 < x i) (hlt : (∑ i, a i * x i) < f a q) :
    ¬ (∑ i, a i * x i) ≡ f a q [MOD q] := by
  intro he
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp he
  refine last_gap hp hq ⟨x, t, hx, ?_, ?_⟩
  · by_contra! hzero
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  · omega

/-- The finite map to which character orthogonality is applied. -/
def X (a : ι → ℕ) (q h : ℕ) (N : ι → ℕ)
    (u : ∀ i, Fin h → Fin (N i)) : ZMod q :=
  ↑(total a (fun i j => (u i j).val))

theorem X_eq (a : ι → ℕ) (q h : ℕ) (N : ι → ℕ)
    (u : ∀ i, Fin h → Fin (N i)) :
    X a q h N u = ∑ i, (a i : ZMod q) * (1 + ∑ j, ((u i j).val : ZMod q)) := by
  simp only [X, total, coeff, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

variable [Nonempty ι]

theorem total_le_half (hh : 0 < h) (hU : ∀ i j, U i j < N i)
    (hK : K = 2 * h * Fintype.card ι)
    (hN : ∀ i, (K : ℝ) * a i * N i ≤ L) :
    (total a U : ℝ) ≤ L / 2 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∑ i, (K : ℝ) * a i * N i ≤ ∑ _ : ι, L :=
    sum_le_sum fun i _ => hN i
  simp only [mul_assoc, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  have hle : (total a U : ℝ) ≤ (h : ℝ) * ∑ i, (a i : ℝ) * N i := by
    exact_mod_cast total_le a hh hU
  rw [hK, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hs
  apply hle.trans
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hs]

theorem X_ne_f (hp : Primitive a q) (hq : 0 < q) (hh : 0 < h)
    (hK : K = 2 * h * Fintype.card ι) (hN : ∀ i, (K : ℝ) * a i * N i ≤ L)
    (hL : 0 < L) (hLf : L ≤ f a q) :
    ∀ u, X a q h N u ≠ (f a q : ZMod q) := by
  intro u he
  let V := fun i j => (u i j).val
  have hU : ∀ i j, V i j < N i := fun i j => (u i j).isLt
  have hb : (total a V : ℝ) ≤ L / 2 := total_le_half hh hU hK hN
  have hlt : total a V < f a q := Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  exact avoid_residue hp hq (coeff_pos V) hlt
    ((ZMod.natCast_eq_natCast_iff (total a V) (f a q) q).mp he)

/-- Integer widths obtained by rounding down the real budget. -/
noncomputable def widths (a : ι → ℕ) (K : ℕ) (L : ℝ) (i : ι) : ℕ :=
  ⌊L / ((K : ℝ) * a i)⌋₊

omit [Fintype ι] [Nonempty ι] in
theorem widths_cap (hK : 0 < K) (ha : ∀ i, 0 < a i) (hL : 0 < L) (i : ι) :
    (K : ℝ) * a i * widths a K L i ≤ L := by
  have hi := ha i
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity : 0 < (K : ℝ) * a i)).mp
  exact Nat.floor_le (by positivity)

omit [Fintype ι] [Nonempty ι] in
theorem widths_lower (hK : 0 < K) (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q)
    (hL : 2 * (K : ℝ) * q ≤ L) (i : ι) :
    0 < widths a K L i ∧ L / (2 * (K : ℝ) * a i) ≤ widths a K L i := by
  have hi := ha i
  have hx : (2 : ℝ) ≤ L / ((K : ℝ) * a i) := by
    apply (le_div_iff₀ (by positivity : 0 < (K : ℝ) * a i)).mpr
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast haq i) (by positivity)) hL
  have hpos : 0 < widths a K L i := Nat.floor_pos.mpr (by linarith)
  refine ⟨hpos, ?_⟩
  have hb : L / ((K : ℝ) * a i) < (widths a K L i : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [mul_assoc, mul_comm (2 : ℝ), ← div_div]
  linarith

theorem X_ne_f_floor (hp : Primitive a q) (hq : 0 < q) (ha : ∀ i, 0 < a i)
    (hh : 0 < h) (hK : K = 2 * h * Fintype.card ι)
    (hL : 0 < L) (hLf : L ≤ f a q) :
    ∀ u, X a q h (widths a K L) u ≠ (f a q : ZMod q) := by
  have hk : 0 < K := by rw [hK]; exact Nat.mul_pos (by positivity) Fintype.card_pos
  exact X_ne_f hp hq hh hK (widths_cap hk ha hL) hL hLf

end GrossCrossings.Directional.FrobeniusGap
