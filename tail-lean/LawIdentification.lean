import LawGridJ
import LawConclusion
import LawStep
import LawFiniteRows

/-!
# The empirical law of the intrinsic ordered-pair cutoff

The existence theorem and the residue fraction for every positive x
do not require the compressed 247-row table. Only the final compression
uses the explicitly bounded arithmetic proposition FiniteRows score.
-/
noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set ProbabilityTheory
open GrossCrossings.Directional GrossCrossings.Directional.GrossBridge
open GrossCrossings.Directional.LongAxis GrossCrossings.Directional.Tail
open scoped Classical
attribute [local instance high] ZMod.decidableEq

abbrev statistic : ℕ → ℝ := primeRatio grossMaximum

theorem gross_bounds : ∀ᶠ p : ℕ in atTop, p.Prime → statistic p ∈ Icc (1/6) (1/2) := by
  filter_upwards [eventually_ge_atTop 1468408] with p hl
  intro hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ : (p:ℝ) < 6*(grossMaximum p:ℝ) := by exact_mod_cast gross_sixth hp hl
  have h₂ : 2*(grossMaximum p:ℝ) ≤ (p:ℝ) := by
    rw [gross_eq_matrix hp.pos]
    exact_mod_cast matrix_half hp (by omega)
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem gross_approx : UnitApprox statistic :=
  unitApprox_of_steps gross_bounds gross_all_cuts uniform

theorem gross_weak : ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw statistic) atTop (𝓝 μ) :=
  gross_approx.weak

/-- Fraction of reduced residue classes satisfying a test on representatives. -/
def unitFraction {m : ℕ} [NeZero m] (Q : (ZMod m)ˣ → Prop) : ℝ :=
  ((Finset.univ.filter Q).card : ℝ) / Fintype.card (ZMod m)ˣ

def fraction (m : ℕ) [NeZero m] (P : ℕ → Prop) : ℝ :=
  unitFraction (fun u : (ZMod m)ˣ => P u.val.val)

theorem fraction_limit (m : ℕ) [NeZero m] (P : ℕ → Prop) :
    Tendsto (primeDensity (fun p => P (p%m))) atTop (𝓝 (fraction m P)) := by
  let Q := fun u : (ZMod m)ˣ => P u.val.val
  refine primeDensity_congr (A := onUnits Q) ?_ (apDensity_of_uniform (uniform m) Q)
  filter_upwards [eventually_gt_atTop m] with p hp
  intro hprime
  have hcop := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hp)
  have he (u : (ZMod m)ˣ) (hu : (p : ZMod m) = u.val) : Q u ↔ P (p%m) := by
    unfold Q
    rw [←hu,ZMod.val_natCast]
  let u := ZMod.unitOfCoprime p hcop
  exact ⟨fun ⟨v,h,hv⟩ => (he v h).mp hv, fun h => ⟨u,rfl,(he u rfl).mpr h⟩⟩

/-- A finite, usually very large, formula on the full range above 1/6. -/
def rowFraction (x : ℝ) : ℝ :=
  let _ : NeZero (rowPeriod x) := ⟨(rowPeriod_pos x).ne'⟩
  fraction (rowPeriod x) (fun r => RowAvoid r x)

theorem gross_frequency {x : ℝ} (hx : 0 < x) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      Tendsto (primeDensity (fun p => statistic p ≤ slope x + ε)) atTop (𝓝 (rowFraction x)) := by
  let _ : NeZero (rowPeriod x) := ⟨(rowPeriod_pos x).ne'⟩
  filter_upwards [AllCuts.matrix_periodic hx] with ε hε
  refine primeDensity_congr ?_ (fraction_limit (rowPeriod x) (fun r => RowAvoid r x))
  filter_upwards [hε] with p h
  intro hp
  rw [statistic,primeRatio,gross_eq_matrix hp.pos]
  exact (h hp).symm

theorem gross_cdf {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ))
    {x : ℝ} (hx : 0 < x) : (μ : Measure ℝ).real (Iic (slope x)) = rowFraction x := by
  rw [← cdf_eq_real]
  apply cdf_of_right_limits hw
  filter_upwards [gross_frequency hx] with ε he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (primeLaw_cdf statistic hX (slope x + ε)).symm

theorem gross_law :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw statistic) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 0 < x → (μ : Measure ℝ).real (Iic (slope x)) = rowFraction x := by
  obtain ⟨μ,hμ⟩ := gross_weak
  exact ⟨μ,hμ,fun _ hx => gross_cdf hμ hx⟩

theorem long_iff (p : ℕ) (x : ℝ) : LongCondition p x ↔ longAxis x p := by
  constructor
  · rintro ⟨d,w,b,u,v,hd,he,hw,hx,hp⟩
    exact ⟨d,w,b,u,v,hd,he,hw,by nlinarith [sq_nonneg w],hx,hp⟩
  · rintro ⟨d,w,b,u,v,hd,he,hw,_,hx,hp⟩
    exact ⟨d,w,b,u,v,hd,he,hw,hx,hp⟩

theorem gross_reduces (hf : FiniteRows score) {x : ℝ} (hx : 20 < x) :
    Reduces statistic x := by
  filter_upwards [gross_row_gap hx] with ε hε
  filter_upwards [hε,eventually_gt_atTop 300] with p h hp
  intro hprime
  unfold passes
  rw [tableHit_iff_score score hf score_mod p hp hprime x hx,
    ← rowHit_iff_score hx, ← long_iff]
  exact h hprime

theorem compress (hf : FiniteRows score) {x : ℝ} (hx : 20 < x) :
    rowFraction x = mass x := by
  obtain ⟨μ,hw⟩ := gross_weak
  exact (gross_cdf hw (by linarith : 0 < x)).symm.trans
    (cdf_from_reduction hx (gross_reduces hf hx) hw)

end LowerLaw
end

#print axioms LowerLaw.gross_law
#print axioms LowerLaw.gross_frequency
#print axioms LowerLaw.gross_reduces
#print axioms LowerLaw.compress
