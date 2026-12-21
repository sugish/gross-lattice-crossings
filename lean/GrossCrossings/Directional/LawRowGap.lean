import GrossCrossings.Directional.LawRowEstimate
import GrossCrossings.Directional.LawGrossGap

/-!
# The short-axis test is eventually a residue test

First fix the cutoff x. For every sufficiently small positive margin δ,
the first primitive row tests the actual shell excess at every sufficiently
large prime. The prime bound is allowed to depend on δ.
-/

open Filter Topology
namespace GrossCrossings.Directional
namespace LongAxis
open WitnessBridge

variable {d m : ℤ} {p H : ℕ} {x δ : ℝ}

theorem row_cutoff (hd : 3 ≤ d) (hx : 20 < x) :
    (d:ℝ) < (24*(m:ℝ)-d)*x ↔ 1/6+1/(6*x) < 4*(m:ℝ)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx' : 0 < x := by linarith
  constructor
  · intro h
    field_simp
    linarith only [h]
  · intro h
    field_simp at h
    linarith only [h]

private def Separated (x δ : ℝ) : Prop :=
  ∀ d : ℤ, 3 ≤ d → d < 300 → ∀ m : ℤ, 0 < m → 8*m < d →
    (d:ℝ) < (24*(m:ℝ)-d)*x → 1/6+1/(6*x)+δ < 4*(m:ℝ)/d

private theorem row_separation (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), Separated x δ := by
  have ha : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ d ∈ Finset.Icc (3:ℤ) 299, ∀ m ∈ Finset.Icc (1:ℤ) 37,
      (d:ℝ) < (24*(m:ℝ)-d)*x → 1/6+1/(6*x)+δ < 4*(m:ℝ)/d := by
    apply (eventually_all_finset _).mpr
    intro d hd
    apply (eventually_all_finset _).mpr
    intro m _
    by_cases h : (d:ℝ) < (24*(m:ℝ)-d)*x
    · have hg := (row_cutoff (Finset.mem_Icc.mp hd).1 hx).mp h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hg))]
        with δ hδ
      intro _
      exact (lt_sub_iff_add_lt'.mp hδ)
    · exact Eventually.of_forall fun _ hn => (h hn).elim
  filter_upwards [ha] with δ h
  intro d hd hd' m hm hm'
  exact h d (Finset.mem_Icc.mpr (by omega)) m (Finset.mem_Icc.mpr (by omega))

private theorem first_cutoff (hd : 3 ≤ d) (hx : 20 < x) (hp : p.Prime)
    (hbound : 3240000 ≤ (p:ℝ)*δ) (hH : 1/6+1/(6*x)+δ < (H:ℝ)/p)
    (he : d*(H:ℤ) ≤ 4*(p:ℤ)*m+3240000) :
    (d:ℝ) < (24*(m:ℝ)-d)*x := by
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he' : (d:ℝ)*H ≤ 4*(p:ℝ)*m+3240000 := by exact_mod_cast he
  apply (row_cutoff hd hx).mpr
  by_contra! h
  linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ hp').mp hH) hd',
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mp h) hp'.le,
    he',mul_le_mul_of_nonneg_left hbound hd'.le,hdR]

theorem ShortHit.row (h : ShortHit p x δ) (hx : 20 < x) (hδ : 0 < δ)
    (hp : p.Prime) (hlarge : 10000000 ≤ p) (hbound : 3240000 ≤ (p:ℝ)*δ) :
    RowHit p x := by
  obtain ⟨d,M,N,H,hd,hd',hM,hN,hs,hH,hb,he⟩ := h
  obtain ⟨A,ha,rfl⟩ := (models_iff_labels hd hd').mp hM
  obtain ⟨B,hb',rfl⟩ := (models_iff_labels hd hd').mp hN
  have hpos : 0 < H := by
    have hx' : 0 < x := by linarith
    by_contra! hz
    rw [show H = 0 by omega,Nat.cast_zero,zero_div] at hH
    exact hH.not_ge (by positivity)
  obtain ⟨i,hi,_⟩ := row_of_excess hp (by omega) hd hd' ha hb'
    (n := H) (by omega) (by omega) he
  obtain ⟨j,hj⟩ := hi.first
  have hest := hj.estimate hp hlarge hd hd' ha hb' hpos hs hb he
  exact ⟨d,A,B,j,hd,hd',ha,hb',hj,first_cutoff hd hx hp hbound hH hest.2⟩

private theorem RowHit.short (h : RowHit p x) (hsep : Separated x δ)
    (hp : p.Prime) (hlarge : 10000000 ≤ p) : ShortHit p x δ := by
  obtain ⟨d,A,B,m,hd,hd',ha,hb,hm,hcut⟩ := h
  obtain ⟨H,hH,hs,hbe,he⟩ := hm.exists_first hp hlarge hd hd' ha hb
  have hest := hm.estimate hp hlarge hd hd' ha hb hH hs hbe he
  refine ⟨d,complete p d A,complete p d B,H,hd,hd',
    (models_iff_labels hd hd').mpr ⟨A,ha,rfl⟩,
    (models_iff_labels hd hd').mpr ⟨B,hb,rfl⟩,hs,?_,hbe,he⟩
  refine lt_of_lt_of_le (hsep d hd hd' m hm.1.1 hm.1.2.1 hcut) ?_
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h' : 4*(p:ℝ)*m ≤ (d:ℝ)*H := by exact_mod_cast hest.1
  apply (div_le_div_iff₀ hdR hpR).mpr
  linarith only [h']

theorem short_row_gap (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (ShortHit p x δ ↔ RowHit p x) := by
  filter_upwards [self_mem_nhdsWithin,row_separation hx] with δ hδ hs
  change 0 < δ at hδ
  obtain ⟨P,hP⟩ := exists_nat_gt (3240000/δ)
  filter_upwards [eventually_ge_atTop 10000000,eventually_ge_atTop P] with p hl h
  intro hp
  have hb := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hP (show (P:ℝ) ≤ p by exact_mod_cast h))
  exact ⟨fun a => a.row hx hδ hp hl hb.le,fun a => a.short hs hp hl⟩

end LongAxis

namespace GrossBridge
open LongAxis

/-- Intrinsic Gross order-basis counts against the two arithmetic tests. -/
theorem gross_row_gap {x : ℝ} (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio grossMaximum p ≤ 1/6+1/(6*x)+δ ↔
        ¬ RowHit p x ∧ ¬ LongCondition p x) := by
  filter_upwards [gross_gap hx,short_row_gap hx] with δ hg hr
  filter_upwards [hg,hr] with p h h'
  intro hp
  rw [h hp,h' hp]

end GrossBridge
end GrossCrossings.Directional

#print axioms GrossCrossings.Directional.LongAxis.short_row_gap
#print axioms GrossCrossings.Directional.GrossBridge.gross_row_gap
