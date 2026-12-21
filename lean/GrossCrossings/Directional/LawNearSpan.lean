import GrossCrossings.Directional.LawShort

/-!
# Comparing a second sequence of maxima to the matrix maximum

The long-axis hypothesis is pointwise in x. A finite mesh of thresholds
suffices at each tolerance, so the prime bound may depend on x. The mesh
is chosen before the prime and the relevant point on it after the prime.
-/

open Filter
namespace GrossCrossings.Directional.LongAxis

variable (B : ℕ → ℕ)
    (hshort : ∀ p : ℕ, p.Prime → 1468408 ≤ p → ∀ x δ : ℝ,
      0 < x → 0 < δ → ShortHit p x δ → 1/6+1/(6*x)+δ < primeRatio B p)
    (hlong : ∀ x : ℝ, 0 < x → ∀ᶠ p : ℕ in atTop, p.Prime →
      LongCondition p x → 1/6+1/(6*x) < primeRatio B p)

include hshort hlong in
private theorem transfer_level {t δ : ℝ} (ht : 1/6 < t) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      t+δ < primeRatio matrixMaximum p → t < primeRatio B p := by
  let x := 1/(6*t-1)
  have hx' : 0 < 6*t-1 := by linarith
  have hx : 0 < x := by unfold x; positivity
  have he : 1/6+1/(6*x) = t := by
    unfold x
    field_simp
    ring
  rw [←he]
  filter_upwards [matrix_upper hx hδ,hlong x hx,eventually_ge_atTop 1468408]
    with p hu hl hlarge
  intro hp h
  rcases hu hp h with a | a
  · exact lt_trans (lt_add_of_pos_right _ hδ)
      (hshort p hp hlarge x δ hx hδ (a.hit hp (by omega) hx hδ h))
  · exact hl hp a

/-- At every sufficiently large prime, one fixed finite mesh contains
a point immediately above the lower statistic. -/
private theorem next_level {b δ : ℝ} (hb : 1/6 < b) (hb' : b ≤ 1/2) (hδ : 0 < δ) :
    ∃ j ∈ Finset.Icc (1:ℕ) (⌈1/δ⌉₊+1),
      b < 1/6+(j:ℝ)*δ ∧ 1/6+(j:ℝ)*δ ≤ b+δ := by
  let a := (b-1/6)/δ
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hb.le) hδ.le
  have hle : a ≤ 1/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  have hj : ⌊a⌋₊ ≤ ⌈1/δ⌉₊ := by
    exact_mod_cast (Nat.floor_le ha).trans (hle.trans (Nat.le_ceil _))
  refine ⟨⌊a⌋₊+1,Finset.mem_Icc.mpr (by omega),?_⟩
  have hhi : b-1/6 < ((⌊a⌋₊:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one a)
  have hlo : (⌊a⌋₊:ℝ)*δ ≤ b-1/6 := (le_div_iff₀ hδ).mp (Nat.floor_le ha)
  push_cast
  constructor <;> linarith only [hhi,hlo]

/-- Pointwise realization of the two obstruction tests implies convergence
of the difference of the normalized statistics along primes. -/
theorem near_span (B : ℕ → ℕ)
    (hB : ∀ᶠ p : ℕ in atTop, p.Prime →
      1/6 < primeRatio B p ∧ primeRatio B p ≤ primeRatio matrixMaximum p)
    (hshort : ∀ p : ℕ, p.Prime → 1468408 ≤ p → ∀ x δ : ℝ,
      0 < x → 0 < δ → ShortHit p x δ → 1/6+1/(6*x)+δ < primeRatio B p)
    (hlong : ∀ x : ℝ, 0 < x → ∀ᶠ p : ℕ in atTop, p.Prime →
      LongCondition p x → 1/6+1/(6*x) < primeRatio B p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime →
      |primeRatio B p - primeRatio matrixMaximum p| ≤ ε := by
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hm : ∀ᶠ p : ℕ in atTop, ∀ j ∈ Finset.Icc (1:ℕ) (⌈1/δ⌉₊+1),
      p.Prime → 1/6+(j:ℝ)*δ+δ < primeRatio matrixMaximum p →
        1/6+(j:ℝ)*δ < primeRatio B p := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact transfer_level B hshort hlong (lt_add_of_pos_right _ (mul_pos hj' hδ)) hδ
  filter_upwards [hm,hB,eventually_ge_atTop 138240] with p hmesh h hp'
  intro hp
  obtain ⟨hb,hle⟩ := h hp
  have hhalf : primeRatio matrixMaximum p ≤ 1/2 := by
    have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
    apply (div_le_iff₀ hpos).mpr
    linarith only [show 2*(matrixMaximum p:ℝ) ≤ p by exact_mod_cast matrix_half hp hp']
  obtain ⟨j,hj,hlo,hhi⟩ := next_level hb (hle.trans hhalf) hδ
  have hbound := le_of_not_gt (fun he => hlo.asymm (hmesh j hj hp he))
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [hbound,hhi,show 2*δ = ε by unfold δ; ring]

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.near_span
