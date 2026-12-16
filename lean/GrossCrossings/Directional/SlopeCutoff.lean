import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Numerical spectrum of reduced binary blocks. A geometric argument must
first identify a limiting ratio above 1/6 with one of these candidates.
No assertion about the realization of a candidate by Gross lattices is made.
-/
namespace GrossCrossings.Directional

/-- The numerator is 4j. The completing lift is only used for k ≥ 6. -/
structure SlopeData (d k b W j : ℤ) : Prop where
  pos : 0 < k
  red : k ≤ b
  cross : W^2 ≤ k^2
  det : d = 4*k*b-W^2
  branch : j = k ∨ (6 ≤ k ∧ j = b)

def AxisSlope (x : ℝ) : Prop :=
  ∃ d k b W j : ℤ, SlopeData d k b W j ∧ x = 4*(j:ℝ)/d

variable {d k b W j : ℤ} {ε : ℝ}

theorem SlopeData.range (a : SlopeData d k b W j) : 1 ≤ j ∧ 3*j ≤ d := by
  have hk := a.pos
  have hb := a.red
  have h₁ : 1 ≤ k := by omega
  have h₂ : 0 ≤ b := by omega
  have hd : 3*b ≤ d := by
    linarith only [a.det, a.cross, mul_le_mul_of_nonneg_left hb hk.le,
      mul_le_mul_of_nonneg_right h₁ h₂]
  rcases a.branch with rfl | ⟨_,rfl⟩ <;> omega

/-- A single envelope for both branches of 4j/d. -/
theorem SlopeData.envelope (a : SlopeData d k b W j) :
    24*j-d ≤ 48-3*(k-4)^2 := by
  rcases a.branch with he | ⟨hk,he⟩
  · linarith only [he, a.det, a.cross, mul_le_mul_of_nonneg_left a.red a.pos.le]
  · linarith only [he, a.det, a.cross, mul_le_mul_of_nonneg_left a.red (sub_nonneg.mpr hk)]

theorem SlopeData.small_index (a : SlopeData d k b W j) (h : d < 24*j) : k ≤ 7 := by
  by_contra! hk
  have h₁ : 0 ≤ k-8 := by omega
  linarith only [a.envelope, h, mul_nonneg a.pos.le h₁]

/-- The index-seven bound is sharp for numerical data alone:
(k,b,W)=(7,12,7) gives d=287. -/
theorem SlopeData.only_six (a : SlopeData d k b W j) (h : d < 24*j)
    (hd : 287 < d) : k = 6 ∧ j = b ∧ W ≠ 0 ∧ W^2 ≤ 36 ∧ 24*j-d = W^2 := by
  have hk := a.small_index h
  rcases a.branch with h₁ | ⟨h₆,rfl⟩
  · omega
  have he : k = 6 := by
    by_contra hn
    have h₇ : k = 7 := by omega
    subst k
    have h₄ : 4*j < 49 := by linarith only [a.det, a.cross, h]
    omega
  subst k
  have heq : 24*j-d = W^2 := by linarith only [a.det]
  refine ⟨rfl, rfl, ?_, by linarith only [a.cross], heq⟩
  rintro rfl
  linarith only [heq, h]

theorem SlopeData.den_pos (a : SlopeData d k b W j) : (0:ℝ) < d := by
  have hd : 0 < d := by linarith only [a.range.1, a.range.2]
  exact_mod_cast hd

theorem SlopeData.above (a : SlopeData d k b W j)
    (hx : 1/6 < 4*(j:ℝ)/d) : d < 24*j := by
  have h : (d:ℝ) < 24*j := by linarith only [(lt_div_iff₀ a.den_pos).mp hx]
  exact_mod_cast h

theorem SlopeData.tail (a : SlopeData d k b W j) (hx : 1/6 < 4*(j:ℝ)/d)
    (hd : 287 < d) :
    k = 6 ∧ j = b ∧ W ≠ 0 ∧ W^2 ≤ 36 ∧ 24 ∣ d+W^2 ∧
      4*(j:ℝ)/d = 1/6 + (W:ℝ)^2/(6*d) := by
  obtain ⟨hk,hj,hw,h36,he⟩ := a.only_six (a.above hx) hd
  refine ⟨hk,hj,hw,h36,⟨j, by omega⟩,?_⟩
  have hr : 24*(j:ℝ)-d = (W:ℝ)^2 := by exact_mod_cast he
  have hpos := a.den_pos
  field_simp
  linarith only [hr]

/-- An explicit integral cutoff. -/
noncomputable def slopeCutoff (ε : ℝ) : ℤ :=
  min ⌊8/ε⌋ (max 287 ⌊6/ε⌋)

theorem SlopeData.cutoff (a : SlopeData d k b W j)
    (hε : 0 < ε) (hx : 1/6 + ε ≤ 4*(j:ℝ)/d) :
    d ≤ slopeCutoff ε := by
  have hr : 6*ε*d ≤ 24*(j:ℝ)-d := by
    linarith only [(le_div_iff₀ a.den_pos).mp hx]
  apply le_min
  · have he : 24*(j:ℝ)-d ≤ 48 := by
      exact_mod_cast (show 24*j-d ≤ 48 by linarith only [a.envelope, sq_nonneg (k-4)])
    apply Int.le_floor.mpr
    apply (le_div_iff₀ hε).mpr
    linarith only [hr, he]
  · by_cases hd : d ≤ 287
    · exact le_max_of_le_left hd
    have ha := a.above (lt_of_lt_of_le (lt_add_of_pos_right _ hε) hx)
    obtain ⟨_,_,_,hw,he⟩ := a.only_six ha (by omega)
    have h36 : 24*(j:ℝ)-d ≤ 36 := by exact_mod_cast he.le.trans hw
    apply le_max_of_le_right
    apply Int.le_floor.mpr
    apply (le_div_iff₀ hε).mpr
    linarith only [hr, h36]

/-- The ratios with bounded denominator form a finite set. -/
theorem slope_box (N : ℤ) :
    Set.Finite {x : ℝ | ∃ d k b W j : ℤ,
      SlopeData d k b W j ∧ d ≤ N ∧ x = 4*(j:ℝ)/d} := by
  have hf : (Set.Icc (1:ℤ) N).Finite := Set.finite_Icc _ _
  refine ((hf.prod hf).image (fun z : ℤ × ℤ => 4*(z.2:ℝ)/z.1)).subset ?_
  rintro _ ⟨d,k,b,W,j,a,hd,rfl⟩
  obtain ⟨hj,hjd⟩ := a.range
  exact ⟨(d,j), ⟨⟨by omega, hd⟩, ⟨hj, by omega⟩⟩, rfl⟩

/-- Local finiteness strictly above the critical slope. -/
theorem slope_finite (hε : 0 < ε) :
    Set.Finite {x : ℝ | 1/6 + ε ≤ x ∧ AxisSlope x} := by
  refine (slope_box (slopeCutoff ε)).subset ?_
  rintro _ ⟨hx,d,k,b,W,j,a,rfl⟩
  exact ⟨d,k,b,W,j,a,a.cutoff hε hx,rfl⟩

/-- Even without an ε cutoff, all other branches contribute only finitely
many slopes above 1/6. -/
theorem slope_other_finite :
    Set.Finite {x : ℝ | 1/6 < x ∧ ∃ d k b W j : ℤ,
      SlopeData d k b W j ∧ (k ≠ 6 ∨ W = 0 ∨ j ≠ b) ∧ x = 4*(j:ℝ)/d} := by
  refine (slope_box 287).subset ?_
  rintro _ ⟨hx,d,k,b,W,j,a,he,rfl⟩
  refine ⟨d,k,b,W,j,a,?_,rfl⟩
  by_contra! hd
  obtain ⟨hk,hj,hw,_⟩ := a.only_six (a.above hx) hd
  exact he.elim (· hk) (fun h => h.elim hw (· hj))

end GrossCrossings.Directional
