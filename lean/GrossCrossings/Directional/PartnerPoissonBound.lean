import GrossCrossings.Directional.PartnerPoissonSum

/-!
# The scale of the fixed-divisor partner estimate

The arithmetic cost of the first dyadic shell contributes exactly one
maximum divisor count at the scale B ⌈b/δ⌉. All other factors can be
bounded by an explicit constant times δ (1/b + B/(Dδ)).
-/

namespace GrossCrossings.Directional.PartnerPoisson

open PartnerFibre PartnerDecay Finset
open scoped ContDiff

/-- The ceiling is within a factor two of the natural cutoff. -/
theorem cutoff_le {δ : ℝ} {b : ℕ} (hδ : 0 < δ) (hs : δ ≤ 1) (hb : 1 ≤ b) :
    (⌈(b : ℝ)/δ⌉₊ : ℝ) ≤ 2 * ((b : ℝ)/δ) := by
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hx : 1 ≤ (b : ℝ)/δ := (one_le_div hδ).mpr (hs.trans hb')
  linarith only [hx, Nat.ceil_lt_add_one (show 0 ≤ (b : ℝ)/δ by positivity)]

/-- The count bound for one Poisson sum, simplified with T = ⌈b/δ⌉.
The arbitrary nonnegative W can in particular be the sum of m(E)². -/
theorem simplify_cost {D b : ℕ} (B : ℕ) {δ : ℝ} (C : ℝ) {W : ℝ}
    (hd : 0 < D) (hb : 1 ≤ b) (hδ : 0 < δ) (hs : δ ≤ 1) (hw : 0 ≤ W) :
    let T := ⌈(b : ℝ)/δ⌉₊
    4 * ((bound D T B * (2*T) : ℕ) : ℝ) * ((δ/b)^2 * C^2 * W) ≤
      (128*C^2) * (peak (T*B) : ℝ) * δ * (1/b + B/((D:ℝ)*δ)) * W := by
  intro T
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from hb)
  have ht : (T:ℝ) ≤ 2 * ((b : ℝ)/δ) := cutoff_le hδ hs hb
  have hq : ((T*B/D : ℕ) : ℝ) ≤ (T:ℝ)*B/D := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self (T*B) D
  have hq' : ((T*B/D : ℕ) : ℝ) + 1 ≤ 2 * (((b:ℝ)/δ)*B/D + 1) := by
    have hmul : (T:ℝ)*B/D ≤ (2 * ((b:ℝ)/δ))*B/D := by gcongr
    rw [mul_assoc 2, mul_div_assoc 2] at hmul
    linarith only [hq, hmul]
  calc
    _ = 32 * (((T*B/D : ℕ) : ℝ) + 1) * (peak (T*B) : ℝ) *
        (T:ℝ) * (δ/b)^2 * C^2 * W := by
      unfold bound peak
      push_cast
      ring
    _ ≤ 32 * (2 * (((b:ℝ)/δ)*B/D + 1)) * (peak (T*B) : ℝ) *
        (2 * ((b:ℝ)/δ)) * (δ/b)^2 * C^2 * W := by gcongr
    _ = _ := by field_simp; ring

/-- Fixed-divisor variance at the scale of (3) of short-partners-v21.
The constant depends only on ψ. No restriction on the size or arithmetic
structure of the support S is required beyond the displayed window. -/
theorem partner_estimate_peak {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (b : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (B : ℕ), 1 < D → 1 ≤ b → 0 < δ → δ ≤ 1 →
      (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      (∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m) ^ 2) / (D : ℝ) ≤
        C * (peak (⌈(b:ℝ)/δ⌉₊ * B) : ℝ) * δ * (1/b + B/((D:ℝ)*δ)) *
          ∑ E ∈ S with b ∣ E, (m E : ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := partner_estimate hc hψ
  refine ⟨128*C^2,by positivity,?_⟩
  intro D _ S b δ m B hd hb hδ hs he
  let T := ⌈(b:ℝ)/δ⌉₊
  have hT : (b:ℝ) ≤ δ * T := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact Nat.le_ceil _
  exact (H S b δ m T B hd hb hδ hT he).trans
    (simplify_cost B C (by omega) hb hδ hs (sum_nonneg fun _ _ => sq_nonneg _))

end GrossCrossings.Directional.PartnerPoisson
