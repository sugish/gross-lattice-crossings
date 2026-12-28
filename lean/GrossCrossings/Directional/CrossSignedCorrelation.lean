import GrossCrossings.Directional.ReturnEnergy
import Mathlib.Tactic.Ring

/-!
# The Fourier cost of a periodic cross-correlation

The normalized Fourier coefficients of the unnormalized correlation
have ℓ¹ norm at most the product of the two counting-measure ℓ² norms.
This is the common-modulus step in the proof of (C10). Neither function
is assumed to be supported on units.
-/

noncomputable section
namespace GrossCrossings.Directional.CrossSignedCorrelation
open Finset
open scoped ComplexConjugate

variable {g : ℕ} [NeZero g]

def correlation (f h : ZMod g → ℂ) (t : ZMod g) : ℂ :=
  ∑ v, f v * conj (h (v - t))

def coeff (f h : ZMod g → ℂ) (l : ZMod g) : ℂ :=
  (ZMod.dft f l * conj (ZMod.dft h l)) / (g : ℂ)

private lemma char_conj (t : ZMod g) :
    conj (ZMod.stdAddChar (-t)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
  simp

theorem transform (f h : ZMod g → ℂ) (l : ZMod g) :
    ZMod.dft (correlation f h) l = ZMod.dft f l * conj (ZMod.dft h l) := by
  simp only [ZMod.dft_apply, correlation, smul_eq_mul, map_sum, map_mul, char_conj]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  refine sum_bij' (fun t _ => v - t) (fun y _ => v - y)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => by abel) (fun _ _ => by abel) ?_
  intro t _
  rw [show -(t*l) = -(v*l) + (v-t)*l by ring, AddChar.map_add_eq_mul]
  ring

/-- Fourier expansion with the positive sign in the additive character. -/
theorem expansion (f h : ZMod g → ℂ) (t : ZMod g) :
    correlation f h t = ∑ l, coeff f h l * ZMod.stdAddChar (l * t) := by
  have he := congrFun (ZMod.dft.symm_apply_apply (correlation f h)) t
  rw [← he, ZMod.invDFT_apply]
  simp only [smul_eq_mul, transform, mul_sum, coeff, div_eq_mul_inv]
  exact sum_congr rfl fun _ _ => by ring

/-- Counting-measure bound that also applies to functions extended by
zero from two different subgroups of a common cyclic group. -/
theorem coeff_bound (f h : ZMod g → ℂ) {M N : ℝ}
    (hf : ∑ i, ‖f i‖ ^ 2 ≤ M) (hh : ∑ i, ‖h i‖ ^ 2 ≤ N) :
    ∑ l, ‖coeff f h l‖ ≤ Real.sqrt M * Real.sqrt N := by
  have hM : 0 ≤ M := (sum_nonneg fun i _ => sq_nonneg _).trans hf
  have hN : 0 ≤ N := (sum_nonneg fun i _ => sq_nonneg _).trans hh
  have hg : 0 < (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  simp only [coeff, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  rw [← sum_div, div_le_iff₀ hg]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hg.le)
  apply le_trans (sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod g))
    (fun l => ‖ZMod.dft f l‖) (fun l => ‖ZMod.dft h l‖))
  rw [ReturnEnergy.parseval, ReturnEnergy.parseval, mul_pow, mul_pow,
    Real.sq_sqrt hM, Real.sq_sqrt hN]
  calc
    _ ≤ ((g : ℝ) * M) * ((g : ℝ) * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf hg.le) (mul_le_mul_of_nonneg_left hh hg.le)
        (mul_nonneg hg.le (sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg hg.le hM)
    _ = _ := by ring

/-- The common-factor correlation in (C2) has two factors bounded by one. -/
theorem unit_bound (f h : ZMod g → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hh : ∀ i, ‖h i‖ ≤ 1) :
    ∑ l, ‖coeff f h l‖ ≤ (g : ℝ) := by
  have hb (w : ZMod g → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
      ∑ i, ‖w i‖ ^ 2 ≤ (g : ℝ) := by
    calc
      _ ≤ ∑ _i : ZMod g, (1 : ℝ) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) _
      _ = _ := by simp [ZMod.card]
  have he := coeff_bound f h (hb f hf) (hb h hh)
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg g)] at he

end GrossCrossings.Directional.CrossSignedCorrelation
