import GrossCrossings.Directional.LensCluster46Limits
import GrossCrossings.Directional.LensPowers32
import Mathlib.Order.LiminfLimsup

/-! # Linear growth of the coefficient threshold and a conditional bound on TC jumps

The first three limits concern the arithmetic threshold alone. The last
two results use a lower bound for actual reduced topological complexity
at every sufficiently large predecessor. That input is explicit.
-/

noncomputable section
namespace GrossCrossings.Directional.LensSlope52

open LensOpt46 LensCluster46 LensProfile31 Filter Topology

variable {p A : ℕ}

theorem correction_sublinear (hp : p.Prime) (hp3 : 3 ≤ p) :
    Tendsto (fun A : ℕ => correction p A / A) atTop (𝓝 0) := by
  have hl : Tendsto (fun A : ℕ => Real.log A / A) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun A : ℕ => (3:ℝ) / A) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun A : ℕ => (Real.logb p A + 3) / A) atTop (𝓝 0) := by
    simp_rw [add_div, Real.logb, div_right_comm _ (Real.log p)]
    simpa using (hl.div_const (Real.log p)).add hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with A hA using
      div_nonneg (correction_upper hp hp3 hA).1 (Nat.cast_nonneg A)
  · filter_upwards [eventually_ge_atTop 1] with A hA using
      div_le_div_of_nonneg_right (correction_upper hp hp3 hA).2 (Nat.cast_nonneg A)

/-- The optimized arithmetic threshold has slope exactly p²−1. -/
theorem cut_slope (hp : p.Prime) (hp3 : 3 ≤ p) :
    Tendsto (fun A : ℕ => (cut p A : ℝ) / A) atTop (𝓝 ((p:ℝ)^2-1)) := by
  have hpow : 1 < p^2 := by nlinarith
  have hw : 0 < ((p^2-1 : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hpow
  have he : ((p^2-1 : ℕ):ℝ) = (p:ℝ)^2-1 := by
    rw [Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one]
  have ht : Tendsto (fun A : ℕ => ((p^2-1 : ℕ):ℝ) * (1 - correction p A / A))
      atTop (𝓝 ((p^2-1 : ℕ):ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (correction_sublinear hp hp3)).const_mul ((p^2-1 : ℕ):ℝ)
  rw [← he]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  have ha : (0:ℝ) < A := by exact_mod_cast hA
  rw [correction, sub_div, div_self ha.ne', sub_sub_cancel, ← mul_div_assoc]
  field_simp

theorem upper_slope (hp : p.Prime) (hp3 : 3 ≤ p) :
    Tendsto (fun A : ℕ => (2*(cut p A : ℝ)+4) / A)
      atTop (𝓝 (2*((p:ℝ)^2-1))) := by
  have hc : Tendsto (fun A : ℕ => (4:ℝ)/A) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simp_rw [add_div, mul_div_assoc]
  simpa using ((cut_slope hp hp3).const_mul 2).add hc

variable [NeZero p]

/-- Signed difference in reduced TC. Both terms are finite by
`LensCeiling32.finite` for odd primes. -/
def jump (p A : ℕ) [NeZero p] : ℤ :=
  ((T p (p^A)).toNat : ℤ) - ((T p (p^A-1)).toNat : ℤ)

/-- The topological input at one predecessor, before passing to a limit. -/
def predecessor (p A : ℕ) [NeZero p] : Prop :=
  ((2*(2*p^A-2-cut p A)+1 : ℕ) : ℕ∞) ≤ T p (p^A-1)

theorem jump_nonneg (hp : p.Prime) (ho : Odd p) (A : ℕ) : 0 ≤ jump p A := by
  have h₀ := ENat.toNat_le_of_le_natCast (LensCeiling32.ceiling hp ho (p^A-1))
  have h₁ : (T p (p^A)).toNat = 4*p^A+1 := by
    rw [LensPowers32.at_powers hp ho]
    simp
  unfold jump
  omega

theorem jump_upper (hp : p.Prime) (ho : Odd p) (hT : predecessor p A) :
    jump p A ≤ 2*(cut p A : ℤ)+4 := by
  have h₀ : 2*(2*p^A-2-cut p A)+1 ≤ (T p (p^A-1)).toNat := by
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat (LensCeiling32.finite hp ho _)]
    exact hT
  have h₁ : (T p (p^A)).toNat = 4*p^A+1 := by
    rw [LensPowers32.at_powers hp ho]
    simp
  unfold jump
  omega

theorem eventually_jump_of_predecessor (hp : p.Prime) (ho : Odd p)
    (hT : ∀ᶠ A in atTop, predecessor p A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, (jump p A : ℝ) / A < 2*((p:ℝ)^2-1)+ε := by
  have hp3 : 3 ≤ p := by
    obtain ⟨i,hi⟩ := ho
    have := hp.two_le
    omega
  have hu := (upper_slope hp hp3).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hT,hu] with A ht hu'
  have hj : (jump p A : ℝ) ≤ 2*(cut p A : ℝ)+4 := by
    exact_mod_cast jump_upper hp ho ht
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hj (Nat.cast_nonneg _)) hu'

/-- Conditional upper limit for the actual signed jumps, over all exponents. -/
theorem limsup_jump_of_predecessor (hp : p.Prime) (ho : Odd p)
    (hT : ∀ᶠ A in atTop, predecessor p A) :
    limsup (fun A : ℕ => (jump p A : ℝ) / A) atTop ≤ 2*((p:ℝ)^2-1) := by
  have hl : ∃ᶠ A : ℕ in atTop, 0 ≤ (jump p A : ℝ) / A := by
    apply Eventually.frequently
    filter_upwards with A
    exact div_nonneg (by exact_mod_cast jump_nonneg hp ho A) (Nat.cast_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hl)
    ((eventually_jump_of_predecessor hp ho hT hε).mono fun _ h => h.le)

#print axioms cut_slope
#print axioms upper_slope
#print axioms jump_nonneg
#print axioms jump_upper
#print axioms eventually_jump_of_predecessor
#print axioms limsup_jump_of_predecessor

end GrossCrossings.Directional.LensSlope52
