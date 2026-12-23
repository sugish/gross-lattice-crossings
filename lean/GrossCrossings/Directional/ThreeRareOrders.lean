import GrossCrossings.Directional.ThreeSandwich
import GrossCrossings.Directional.ThreeSelector
import Mathlib.Tactic.GCongr

/-!
# Relative errors for the rare curves

The constant C in the discrepancy estimate includes the fixed interval
endpoint. The independent second moment V may depend on that interval
and on the curve. B bounds V/a uniformly. All estimates allow V = 0.
-/

namespace GrossCrossings.Directional.ThreeRareOrders

open Filter Real Topology

noncomputable section

variable {C D p a B V δ ε : ℝ}

/-- Fourth-power form of the endpoint error. No fractional powers are needed. -/
theorem fourth (hp : 0 < p) (ha : 0 < a) (h7 : D ^ 4 ≤ 2 * p * a)
    (hv : 0 ≤ V) (hB : V ≤ B * a) (h6 : |δ| ≤ C * D * √(V / p)) :
    (|δ| / a) ^ 4 ≤ (2 * C ^ 4 * B ^ 2) / (p * a) := by
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h6 2
  rw [mul_pow, sq_sqrt (div_nonneg hv hp.le)] at h2
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  have hB2 := pow_le_pow_left₀ hv hB 2
  calc
    _ = (|δ| ^ 2) ^ 2 / a ^ 4 := by ring
    _ ≤ ((C * D) ^ 2 * (V / p)) ^ 2 / a ^ 4 := div_le_div_of_nonneg_right h4 (by positivity)
    _ = C ^ 4 * D ^ 4 * V ^ 2 / (p ^ 2 * a ^ 4) := by ring
    _ ≤ C ^ 4 * (2 * p * a) * (B * a) ^ 2 / (p ^ 2 * a ^ 4) := by gcongr
    _ = _ := by field_simp

/-- A common numerical cutoff works for all the rare scores. -/
theorem endpoint (hp : 0 < p) (ha : 0 < a) (h7 : D ^ 4 ≤ 2 * p * a)
    (hv : 0 ≤ V) (hB : V ≤ B * a) (h6 : |δ| ≤ C * D * √(V / p))
    (he : 0 < ε) (hpa : (2 * C ^ 4 * B ^ 2) / ε ^ 4 ≤ p * a) :
    |δ| ≤ ε * a := by
  rw [← div_le_iff₀ ha]
  apply (pow_le_pow_iff_left₀ (by positivity) he.le (by decide : 4 ≠ 0)).mp
  refine (fourth hp ha h7 hv hB h6).trans ?_
  rw [div_le_iff₀ (mul_pos hp ha), mul_comm (ε ^ 4)]
  exact (div_le_iff₀ (by positivity)).mp hpa

/-- Recover the cost bound used above from the arithmetic prefix rule. -/
theorem prefix_cost {K m : ℕ} {u : ℕ → ℝ} (hp : 0 < p)
    (hstep : ∀ i < K, 12 * u (i + 1) ≤ u i) (hK : 1 ≤ p * u K) (hm : m ≤ K) :
    (((K - m : ℕ) : ℝ) + 1) ^ 4 ≤ 2 * p * u m := by
  rw [mul_assoc]
  exact (ThreeSelector.fourth _).trans
    (mul_le_mul_of_nonneg_left (ThreeSelector.geometric hp hstep hK hm) (by norm_num))

open Asymptotics ThreeSandwich

variable {α : Type*} {l : Filter α} {P A d S E : α → ℝ}

/-- An independent second moment and a selection bound at a fixed endpoint. -/
structure Budget (l : Filter α) (P A d S E : α → ℝ) (C : ℝ) : Prop where
  size : S =O[l] A
  nonneg : ∀ᶠ m in l, 0 ≤ S m
  error : ∀ᶠ m in l, |E m| ≤ C * d m * √(S m / P m)

/-- Relative little-oh holds even along varying radii and orders,
provided their endpoint budgets share the constants in (6). -/
theorem endpoint_small (hp : ∀ᶠ m in l, 0 < P m)
    (hpa : Tendsto (fun m => P m * A m) l atTop)
    (h7 : ∀ᶠ m in l, d m ^ 4 ≤ 2 * P m * A m) (h : Budget l P A d S E C) :
    E =o[l] A := by
  obtain ⟨b, hb⟩ := h.size.bound
  apply IsLittleO.of_bound
  intro e he
  have ht := hpa.eventually (eventually_ge_atTop ((2 * C ^ 4 * b ^ 2) / e ^ 4))
  filter_upwards [hp, hpa.eventually (eventually_gt_atTop 0), h7, h.nonneg,
    hb, h.error, ht] with i hi hpos hd hS hle herr hcut
  have hA : 0 < A i := pos_of_mul_pos_right hpos hi.le
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos hA] at hle ⊢
  exact endpoint hi hA hd hS ((le_abs_self _).trans hle) herr he hcut

/-- Raw factorial errors for every order from R to M, uniformly in r.
Only three selected curves need a budget. The width assumption concerns
the independent reference law alone and is separate from the selection. -/
theorem uniform_rare
    {I J : α → Type*} [∀ m, Fintype (I m)] [∀ m, Fintype (J m)]
    {W : ∀ m, I m → ℝ} {Y : ∀ m, I m → ℕ}
    {V : ∀ m, J m → ℝ} {X : ∀ m, J m → ℕ}
    {M R : α → ℕ} {S₀ S₁ S₂ : α → ℝ} {C₀ C₁ C₂ : ℝ}
    (hp : ∀ᶠ m in l, 0 < P m) (hpa : Tendsto (fun m => P m * A m) l atTop)
    (h7 : ∀ᶠ m in l, d m ^ 4 ≤ 2 * P m * A m)
    (hw : ∀ᶠ m in l, ∀ i, 0 ≤ W m i) (hy : ∀ᶠ m in l, ∀ i, Y m i ≤ M m)
    (hv : ∀ᶠ m in l, ∀ j, 0 ≤ V m j) (hx : ∀ᶠ m in l, ∀ j, X m j ≤ M m)
    (hwidth : (fun m => mean (M m) (V m) (X m) (R m + 1) -
      perfectMass (M m) (V m) (X m)) =o[l] A)
    (hpivot : Budget l P A d S₀ (fun m => mean (M m) (W m) (Y m) (R m) -
      mean (M m) (V m) (X m) (R m)) C₀)
    (hupper : Budget l P A d S₁ (fun m => mean (M m) (W m) (Y m) (R m + 1) -
      mean (M m) (V m) (X m) (R m + 1)) C₁)
    (hlower : Budget l P A d S₂ (fun m => perfectMass (M m) (W m) (Y m) -
      perfectMass (M m) (V m) (X m)) C₂)
    (hε : 0 < ε) :
    ∀ᶠ m in l, ∀ r : ℕ, R m ≤ r → r ≤ M m →
      |moment (W m) (Y m) r - moment (V m) (X m) r| ≤
        ε * ((M m).descFactorial r : ℝ) * |A m| := by
  have hhi := uniform_high hw hy hv hx hwidth
    (endpoint_small hp hpa h7 hupper) (endpoint_small hp hpa h7 hlower) hε
  have hlo := (endpoint_small hp hpa h7 hpivot).def hε
  filter_upwards [hhi, hlo] with m hu hm r hR hr
  rcases hR.eq_or_lt with he|ht
  · subst r
    simp only [norm_eq_abs] at hm
    rw [moment_eq _ _ hr, moment_eq _ _ hr, ← mul_sub, abs_mul,
      abs_of_pos (ThreeScoreSquare.denominator_pos hr), mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  · exact hu r ht hr

end

end GrossCrossings.Directional.ThreeRareOrders
