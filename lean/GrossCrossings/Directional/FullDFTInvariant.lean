import GrossCrossings.Directional.FullDFTFinal

/-!
# Independence of the finite vector support

The intrinsic sum is over the entire parity-resolved integer plane.
A finite box is one possible representation. No nesting of two supports
is needed, and their sizes may depend arbitrarily on the scale.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Filter Finset PartnerSieve
open CriticalEnergy (Label)
open PartnerScale (probability)
open scoped Topology

/-- The grouped coefficient without an auxiliary finite vector set. -/
def intrinsic (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity) (R : ℝ)
    {D : ℕ} [NeZero D] (j : ZMod D) : ℂ :=
  (∑ b ∈ SourceMass.fibre (Ω.blocks R) D, ∑' v : Vec,
    (sample φ ρ (width R) v : ℂ) *
      ZMod.stdAddChar (CriticalEnergy.phase D (pack (b,v)).form * j)) / D

/-- The unit source weight, defined without choosing a truncation. -/
def intrinsicWeight (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity) (R : ℝ) (D j : ℕ) : ℝ :=
  if h : D = 0 then 0 else
    letI : NeZero D := ⟨h⟩
    if IsUnit (j : ZMod D) then
      (D:ℝ) * ‖intrinsic Ω φ ρ R (j : ZMod D)‖^2 else 0

variable (Ω : Rect) {φ : Plane → ℝ} {ρ : Parity} {R : ℝ}
  {V W : ℝ → Finset Vec}

theorem coefficient_intrinsic {D : ℕ} [NeZero D]
    (hV : ∀ v ∉ V R, sample φ ρ (width R) v = 0) (j : ZMod D) :
    CriticalEnergy.coefficient (gridSet Ω V R D) Label.form (gridSample φ ρ R D) j =
      intrinsic Ω φ ρ R j := by
  rw [CriticalEnergy.coefficient,CriticalEnergy.packet,gridSet,label_sum,intrinsic]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  symm
  exact tsum_eq_sum fun v hv => by simp only [hV v hv,Complex.ofReal_zero,zero_mul]

theorem grid_intrinsic (hV : ∀ v ∉ V R, sample φ ρ (width R) v = 0) :
    gridWeight Ω V φ ρ R = intrinsicWeight Ω φ ρ R := by
  funext D j
  by_cases hd : D = 0
  · simp only [gridWeight,SourceMass.weight,intrinsicWeight,dif_pos hd]
  let : NeZero D := ⟨hd⟩
  simp only [gridWeight,SourceMass.weight,intrinsicWeight,dif_neg hd,
    coefficient_intrinsic Ω hV]

theorem intrinsic_source {D : ℕ} [NeZero D] (ho : Odd D)
    (hV : ∀ v ∉ V R, sample φ ρ (width R) v = 0) (j : (ZMod D)ˣ) :
    intrinsic Ω φ ρ R (j : ZMod D) =
      ∑ b ∈ SourceMass.fibre (Ω.blocks R) D,
        source φ ρ (width R) b.1 b.2.1 b.2.2 ho j := by
  rw [← coefficient_intrinsic Ω hV]
  exact row_eq _ _ _ _ _ _ _ ho (fun r => mem_labels r) (fun _ _ => rfl) hV j

theorem grid_invariant (hV : ∀ v ∉ V R, sample φ ρ (width R) v = 0)
    (hW : ∀ v ∉ W R, sample φ ρ (width R) v = 0) :
    gridWeight Ω V φ ρ R = gridWeight Ω W φ ρ R :=
  (grid_intrinsic Ω hV).trans (grid_intrinsic Ω hW).symm

theorem probability_invariant (n : ℕ → ℕ → ℕ)
    (hV : ∀ v ∉ V R, sample φ ρ (width R) v = 0)
    (hW : ∀ v ∉ W R, sample φ ρ (width R) v = 0) :
    probability (Ω.support R) n (gridWeight Ω V φ ρ R) =
      probability (Ω.support R) n (gridWeight Ω W φ ρ R) := by
  rw [grid_invariant Ω hV hW]

/-- In particular a limit proved using one convenient box is a limit
of the intrinsic source, for any scale-dependent partner count. -/
theorem probability_intrinsic (n : ℝ → ℕ → ℕ → ℕ)
    (hV : ∀ᶠ R in atTop, ∀ v ∉ V R, sample φ ρ (width R) v = 0) {p : ℝ}
    (h : Tendsto (fun R => probability (Ω.support R) (n R) (gridWeight Ω V φ ρ R))
      atTop (𝓝 p)) :
    Tendsto (fun R => probability (Ω.support R) (n R) (intrinsicWeight Ω φ ρ R))
      atTop (𝓝 p) := by
  refine h.congr' ?_
  filter_upwards [hV] with R hv
  rw [grid_intrinsic Ω hv]

theorem probability_transfer (n : ℝ → ℕ → ℕ → ℕ)
    (hV : ∀ᶠ R in atTop, ∀ v ∉ V R, sample φ ρ (width R) v = 0)
    (hW : ∀ᶠ R in atTop, ∀ v ∉ W R, sample φ ρ (width R) v = 0) {p : ℝ}
    (h : Tendsto (fun R => probability (Ω.support R) (n R) (gridWeight Ω V φ ρ R))
      atTop (𝓝 p)) :
    Tendsto (fun R => probability (Ω.support R) (n R) (gridWeight Ω W φ ρ R))
      atTop (𝓝 p) := by
  refine h.congr' ?_
  filter_upwards [hV,hW] with R hv hw
  exact probability_invariant Ω (n R) hv hw

open scoped ContDiff

theorem intrinsic_bound (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ ρ : Parity,
      ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, intrinsicWeight Ω φ ρ R D j.val ^ 2) / (D : ℝ) ≤
          (C * R ^ ε * PartnerScale.h R * (Ω.mult R D : ℝ)^2)^2 := by
  obtain ⟨K,V,_,hv,h⟩ := source_grid_exists Ω hc hs
  obtain ⟨C,hC,hb⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,hb] with R hV hgrid
  intro ρ
  rw [← grid_intrinsic Ω (hV.1 ρ)]
  exact hgrid ρ

end GrossCrossings.Directional.FullDFT
