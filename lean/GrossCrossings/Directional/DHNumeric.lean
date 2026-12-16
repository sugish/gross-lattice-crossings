import GrossCrossings.Directional.FejerInfinite
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The numerical Deuring–Heilbronn step. Analytic inputs are the two bounds
in (3), including summability, and the first inequality in (5). No facts
about Dirichlet functions or the location of their zeros are postulated
as axioms.
-/

namespace GrossCrossings.Directional.DH

variable {ι : Type*} {α δ δ₁ δ₂ ε L ν : ℝ}

/-- A telescoping estimate in the closed disk. -/
theorem disk_pow {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbn : ‖b ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hb
    rw [show a ^ (n+1) - b ^ (n+1) =
        (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left ha (norm_nonneg (a ^ n - b ^ n)),
      mul_le_mul_of_nonneg_right hbn (norm_nonneg (a - b))]

/-- With d = s-1, the pole and exceptional zero differ by a real shift δ.
This proves the right-hand estimate in (5) at a single height. -/
theorem pole_difference (hα : 0 < α) (hδ : 0 ≤ δ)
    {d : ℂ} (hd : α ≤ d.re) (n : ℕ) :
    (((α : ℂ) / d) ^ n - ((α : ℂ) / (d + δ)) ^ n).re ≤ (n : ℝ) * δ / α := by
  have hx : α ≤ ‖d‖ := hd.trans (Complex.re_le_norm _)
  have hy : α ≤ ‖d + δ‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]
    exact hd.trans (le_add_of_nonneg_right hδ)
  have hp := hα.trans_le hx
  have hq := hα.trans_le hy
  have hu : ‖(α : ℂ) / d‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    exact (div_le_one hp).mpr hx
  have hv : ‖(α : ℂ) / (d + δ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    exact (div_le_one hq).mpr hy
  have hdiff : ‖(α : ℂ) / d - (α : ℂ) / (d + δ)‖ ≤ δ / α := by
    rw [div_sub_div _ _ (norm_pos_iff.mp hp) (norm_pos_iff.mp hq),
      show (α : ℂ) * (d + δ) - d * α = (α : ℂ) * δ by ring,
      norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_nonneg hδ]
    apply (div_le_div_iff₀ (mul_pos hp hq) hα).mpr
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hx hy hα.le hp.le) hδ]
  rw [mul_div_assoc]
  exact (Complex.re_le_norm _).trans ((disk_pow hu hv n).trans
    (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n)))

/-- Two disjoint copies remain even if the heights coincide.
The index e singles out one occurrence of the exceptional zero. -/
noncomputable def family (z₀ z₁ : ι → ℂ) (e : ι) :
    {j // j ≠ e} ⊕ {j // j ≠ e} → ℂ :=
  Sum.elim (fun j => z₀ j.val) (fun j => z₁ j.val)

theorem family_mass {z₀ z₁ : ι → ℂ} (e : ι)
    (hs₀ : Summable fun j => ‖z₀ j‖) (hs₁ : Summable fun j => ‖z₁ j‖)
    (h₀ : (∑' j, ‖z₀ j‖) ≤ ε * α * L) (h₁ : (∑' j, ‖z₁ j‖) ≤ ε * α * L) :
    Summable (fun j => ‖family z₀ z₁ e j‖) ∧
      (∑' j, ‖family z₀ z₁ e j‖) ≤ 2 * ε * α * L := by
  have hu : (∑' j : {j // j ≠ e}, ‖z₀ j.val‖) ≤ ε * α * L :=
    (hs₀.tsum_subtype_le _ {j | j ≠ e} (fun _ => norm_nonneg _)).trans h₀
  have hv : (∑' j : {j // j ≠ e}, ‖z₁ j.val‖) ≤ ε * α * L :=
    (hs₁.tsum_subtype_le _ {j | j ≠ e} (fun _ => norm_nonneg _)).trans h₁
  have ht : HasSum (fun j => ‖family z₀ z₁ e j‖)
      ((∑' j : {j // j ≠ e}, ‖z₀ j.val‖) + (∑' j : {j // j ≠ e}, ‖z₁ j.val‖)) :=
    HasSum.sum (hs₀.subtype (fun j => j ≠ e)).hasSum (hs₁.subtype (fun j => j ≠ e)).hasSum
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  linarith only [hu, hv]

/-- The target at its own height has a real positive denominator. -/
theorem target_norm (hα : 0 < α) (hδ : 0 ≤ δ) :
    ‖((α : ℂ) / (α + (δ : ℂ))) ^ 2‖ = 1 / (1 + δ / α) ^ 2 := by
  rw [norm_pow, norm_div, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos (by positivity : 0 < α + δ)]
  have he : α / (α + δ) = 1 / (1 + δ / α) := by
    apply (div_eq_div_iff (by positivity : α + δ ≠ 0)
      (by positivity : 1 + δ / α ≠ 0)).mpr
    rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one, one_mul]
  rw [he, div_pow, one_pow]

/-- The scale-free numerical deduction. The input at one index comes
from the target zero and is not assumed to be the largest term. -/
theorem repulsion_scale {z : ι → ℂ} {i : ι} {K : ℝ} (hK : 17 ≤ K)
    (hα : 0 < α) (hε : 0 < ε) (hL : 0 < L)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hsmall : δ₂ ≤ α)
    (hν : 16 * K * ε ≤ ν)
    (hs : Summable fun j => ‖z j‖)
    (hmass : (∑' j, ‖z j‖) ≤ 2 * ε * α * L)
    (hi : 1 / (1 + δ₂ / α) ^ 2 ≤ ‖z i‖)
    (hpos : ∀ m : ℕ, 1 ≤ m → (∑' j, z j ^ m).re ≤ 4 * (m : ℝ) * δ₁ / α) :
    Real.exp (-ν * δ₂ * L) / (256 * K * ε) ≤ δ₁ * L := by
  have hk : 0 < K := by linarith only [hK]
  have hr : 0 ≤ δ₂ / α := div_nonneg hδ₂ hα.le
  have hr' : δ₂ / α ≤ 1 := (div_le_one hα).mpr hsmall
  have hq : (1 + δ₂ / α) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + δ₂ / α)
      (by linarith only [hr'] : 1 + δ₂ / α ≤ 2) 2
    norm_num at h
    exact h
  have hquarter : 1 / 4 ≤ ‖z i‖ :=
    (one_div_le_one_div_of_le (by positivity) hq).trans hi
  obtain ⟨j, hmax⟩ := Fejer.maximum hs (show 0 < ‖z i‖ by linarith only [hquarter])
  let D := ‖z j‖
  have hD : 1 / 4 ≤ D := hquarter.trans (hmax i)
  have hd : 0 < D := by linarith only [hD]
  have hM : (∑' k, ‖z k‖) / D ≤ 8 * ε * α * L := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hmass,
      mul_le_mul_of_nonneg_left hD (show 0 ≤ 8 * ε * α * L by positivity)]
  obtain ⟨m, hm, hu, _, hl⟩ :=
    fejer_infinite_seventeen hs hd hmax (show ‖z j‖ = D from rfl)
  have hm' : (m : ℝ) ≤ 8 * K * ε * α * L := by
    linarith only [hu, hM,
      mul_le_mul_of_nonneg_right hK (show 0 ≤ ε * α * L by positivity)]
  have hbase : Real.exp (-(2 * (δ₂ / α))) ≤ D := by
    rw [Real.exp_neg, two_mul, Real.exp_add, ← one_div]
    have hb : (1 + δ₂ / α) ^ 2 ≤ Real.exp (δ₂ / α) * Real.exp (δ₂ / α) := by
      rw [← pow_two]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (δ₂ / α)]) 2
    exact (one_div_le_one_div_of_le (by positivity) hb).trans (hi.trans (hmax i))
  have hexp : Real.exp (-ν * δ₂ * L) ≤ D ^ m := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hbase m)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have he : α * (δ₂ / α) = δ₂ := mul_div_cancel₀ _ hα.ne'
    have he' := congrArg (fun x : ℝ => K * ε * L * x) he
    linarith only [mul_le_mul_of_nonneg_right hm' hr, he',
      mul_le_mul_of_nonneg_right hν (mul_nonneg hδ₂ hL.le)]
  have hup : 4 * (m : ℝ) * δ₁ / α ≤ 32 * K * ε * δ₁ * L := by
    apply (div_le_iff₀ hα).mpr
    linarith only [mul_le_mul_of_nonneg_right hm' hδ₁]
  apply (div_le_iff₀ (by positivity : 0 < 256 * K * ε)).mpr
  linarith only [hexp, hl, hpos m hm, hup]

/-- With the constants as printed in (4), hence 8·41 = 328 for the
length factor, 656 for the exponent and 1312 for the upper bound in (5). -/
theorem repulsion {z : ι → ℂ} {i : ι}
    (hα : 0 < α) (hε : 0 < ε) (hL : 0 < L)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hsmall : δ₂ ≤ α)
    (hν : 656 * ε ≤ ν)
    (hs : Summable fun j => ‖z j‖)
    (hmass : (∑' j, ‖z j‖) ≤ 2 * ε * α * L)
    (hi : 1 / (1 + δ₂ / α) ^ 2 ≤ ‖z i‖)
    (hpos : ∀ m : ℕ, 1 ≤ m → (∑' j, z j ^ m).re ≤ 4 * (m : ℝ) * δ₁ / α) :
    Real.exp (-ν * δ₂ * L) / (10496 * ε) ≤ δ₁ * L := by
  have h := repulsion_scale (K := 41) (by norm_num) hα hε hL hδ₁ hδ₂ hsmall
    (show 16 * 41 * ε ≤ ν by norm_num; exact hν) hs hmass hi hpos
  simpa only [show (256 : ℝ) * 41 = 10496 by norm_num] using h

/-- One normalized pole contribution in the right-hand side of (5). -/
noncomputable def pole (α δ : ℝ) (d : ℂ) (m : ℕ) : ℝ :=
  (((α : ℂ) / d) ^ (2 * m) - ((α : ℂ) / (d + δ)) ^ (2 * m)).re

/-- From (3) at each height and the first inequality of (5) to (2).
Here d = α + iγ, z₀ and z₁ include the distinguished copy e, and
i ≠ e labels the target. Use K = 41 for the printed constants or K = 17
for the sharper exponent 272ε and coefficient 1/(4352ε). -/
theorem repulsion_two_heights {z₀ z₁ : ι → ℂ} {i e : ι} {d : ℂ} {K : ℝ}
    (hK : 17 ≤ K) (hα : 0 < α) (hε : 0 < ε) (hL : 0 < L)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hsmall : δ₂ ≤ α)
    (hν : 16 * K * ε ≤ ν)
    (hd : α ≤ d.re) (hi : i ≠ e)
    (ht : z₁ i = ((α : ℂ) / (α + (δ₂ : ℂ))) ^ 2)
    (hs₀ : Summable fun j => ‖z₀ j‖) (hs₁ : Summable fun j => ‖z₁ j‖)
    (h₀ : (∑' j, ‖z₀ j‖) ≤ ε * α * L) (h₁ : (∑' j, ‖z₁ j‖) ≤ ε * α * L)
    (hpos : ∀ m : ℕ, 1 ≤ m → (∑' j, family z₀ z₁ e j ^ m).re ≤
      pole α δ₁ α m + pole α δ₁ d m) :
    Real.exp (-ν * δ₂ * L) / (256 * K * ε) ≤ δ₁ * L := by
  obtain ⟨hs, hmass⟩ := family_mass e hs₀ hs₁ h₀ h₁
  refine repulsion_scale (i := Sum.inr ⟨i, hi⟩) hK hα hε hL hδ₁ hδ₂ hsmall
    hν hs hmass ?_ ?_
  · change 1 / (1 + δ₂ / α) ^ 2 ≤ ‖z₁ i‖
    rw [ht, target_norm hα hδ₂]
  · intro m hm
    have hA : pole α δ₁ α m ≤ ((2 * m : ℕ) : ℝ) * δ₁ / α :=
      pole_difference hα hδ₁ (show α ≤ (α : ℂ).re by simp) _
    have hB : pole α δ₁ d m ≤ ((2 * m : ℕ) : ℝ) * δ₁ / α :=
      pole_difference hα hδ₁ hd _
    push_cast at hA hB
    refine (hpos m hm).trans ((add_le_add hA hB).trans_eq ?_)
    ring

end GrossCrossings.Directional.DH
