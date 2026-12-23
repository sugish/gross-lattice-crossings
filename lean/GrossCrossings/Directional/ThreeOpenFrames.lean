import GrossCrossings.Directional.ThreeIncidence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Strict overlap above the three-dimensional threshold

The diagonal unit-determinant frame of lengths `h⁻², h, h` witnesses
strict inequalities. Full support then suffices for the positive-mass
input to `ThreeIncidence.joint_law`, given either a local continuous lift
of these vectors or an open projection from unit-determinant frames.
No regularity assumption is needed at the diagonal lattice itself.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeOpenFrames

open MeasureTheory Filter Topology
open ThreeIncidence

variable {a b h : ℝ}

/-- The oriented standard orthonormal basis. -/
def standard : Module.Basis (Fin 3) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def scales (h : ℝ) : Fin 3 → ℝ := ![(h ^ 2)⁻¹, h, h]

def diagonal (h : ℝ) (i : Fin 3) : Space := scales h i • standard i

theorem det_diagonal (hp : 0 < h) : standard.det (diagonal h) = 1 := by
  unfold diagonal
  rw [AlternatingMap.map_smul_univ, standard.det_self, smul_eq_mul, mul_one]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change (h ^ 2)⁻¹ * (h * h) = 1
  rw [← sq, inv_mul_cancel₀ (sq_pos_of_pos hp).ne']

theorem norm_diagonal (hp : 0 < h) (i : Fin 3) : ‖diagonal h i‖ = scales h i := by
  have hi : 0 ≤ scales h i := by
    fin_cases i <;> simp [scales, hp.le]
  have hu : ‖standard i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  rw [diagonal, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, hu, mul_one]

/-- Open set of ordered frames with strict length bounds. -/
def strict (a b : ℝ) : Set (Fin 3 → Space) :=
  {p | LinearIndependent ℝ p ∧ ‖p 0‖ < a ∧ ‖p 1‖ < b ∧ ‖p 2‖ < b}

theorem isOpen_strict (a b : ℝ) : IsOpen (strict a b) := by
  have hlt (i : Fin 3) (c : ℝ) : IsOpen {p : Fin 3 → Space | ‖p i‖ < c} :=
    isOpen_lt (continuous_apply i).norm continuous_const
  exact isOpen_setOfPred_linearIndependent.inter
    ((hlt 0 a).inter ((hlt 1 b).inter (hlt 2 b)))

theorem diagonal_mem (hp : 0 < h) (h₁ : (h ^ 2)⁻¹ < a) (h₂ : h < b) :
    diagonal h ∈ strict a b := by
  have hd : IsUnit (standard.det (diagonal h)) := by
    rw [det_diagonal hp]
    exact isUnit_one
  refine ⟨(standard.is_basis_iff_det.mpr hd).1, ?_, ?_, ?_⟩
  · rw [norm_diagonal hp]
    exact h₁
  · rw [norm_diagonal hp]
    exact h₂
  · rw [norm_diagonal hp]
    exact h₂

/-- Choosing the two equal lengths strictly inside the cut. -/
theorem exists_parameter (hab : a ≤ b) (h : 1 < a * b ^ 2) :
    ∃ t : ℝ, 1 < t ∧ t < b ∧ (t ^ 2)⁻¹ < a := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans h) (sq_nonneg _)
  have hb : 1 < b := by
    by_contra! hb
    exact (not_lt_of_ge (mul_le_one₀ (hab.trans hb) (sq_nonneg _)
      (pow_le_one₀ (ha.le.trans hab) hb))) h
  have hc : Continuous (fun t : ℝ => a * t ^ 2) := by fun_prop
  have ho : IsOpen {t : ℝ | 1 < t ∧ 1 < a * t ^ 2} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const hc)
  have hev : ∀ᶠ t in 𝓝[<] b, 1 < t ∧ 1 < a * t ^ 2 :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hb, h⟩)
  obtain ⟨t, ⟨ht, hat⟩, htb⟩ :=
    (hev.and (show ∀ᶠ t in 𝓝[<] b, t < b from self_mem_nhdsWithin)).exists
  refine ⟨t, ht, htb, ?_⟩
  rw [← one_div, div_lt_iff₀ (sq_pos_of_pos (zero_lt_one.trans ht))]
  exact hat

theorem triple_of_strict {L : Lattice} {p : Fin 3 → Space}
    (hs : p ∈ strict a b) (hm : ∀ i, p i ∈ L) : triple L a b := by
  refine ⟨_, hm 0, _, hm 1, _, hm 2, ?_, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.le⟩
  have he : p ∘ (fun i : Fin 3 => i + 2) =
      (Fin.cons (p 2) ![p 0, p 1] : Fin 3 → Space) := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hs.1.comp _ (fun _ _ heq => add_right_cancel heq)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (Λ : Ω → Lattice)

/-- A local continuous choice of the three marked vectors near each
diagonal point suffices. The choice need only be continuous at that point. -/
theorem positive_of_local (hab : a ≤ b)
    (hchart : ∀ h : ℝ, 1 < h → ∃ ω : Ω, ∃ F : Ω → Fin 3 → Space,
      ContinuousAt F ω ∧ F ω = diagonal h ∧ ∀ᶠ z in 𝓝 ω, ∀ i, F z i ∈ Λ z) :
    1 < a * b ^ 2 → 0 < μ.real {ω | triple (Λ ω) a b} := by
  intro h
  obtain ⟨t, ht, htb, hat⟩ := exists_parameter hab h
  obtain ⟨ω, F, hc, he, hm⟩ := hchart t ht
  have hf : F ω ∈ strict a b := he.symm ▸ diagonal_mem (zero_lt_one.trans ht) hat htb
  have hn : {z | triple (Λ z) a b} ∈ 𝓝 ω := by
    filter_upwards [hc.eventually ((isOpen_strict a b).mem_nhds hf), hm] with z hz hmz
    exact triple_of_strict hz hmz
  exact ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hn).ne' (measure_ne_top μ _)

/-- The space of oriented, volume-one frames. -/
abbrev Bases := {p : Fin 3 → Space // standard.det p = 1}

/-- For an open projection of frames to lattices, no local section is
needed. Only the three columns of each frame must belong to its lattice. -/
theorem positive_of_openMap (hab : a ≤ b) (π : Bases → Ω)
    (ho : IsOpenMap π) (hm : ∀ p : Bases, ∀ i, p.val i ∈ Λ (π p)) :
    1 < a * b ^ 2 → 0 < μ.real {ω | triple (Λ ω) a b} := by
  intro h
  obtain ⟨t, ht, htb, hat⟩ := exists_parameter hab h
  let U := (Subtype.val : Bases → Fin 3 → Space) ⁻¹' strict a b
  have hU : IsOpen U := (isOpen_strict a b).preimage continuous_subtype_val
  have hn : U.Nonempty := ⟨⟨diagonal t, det_diagonal (zero_lt_one.trans ht)⟩,
    diagonal_mem (zero_lt_one.trans ht) hat htb⟩
  have hsub : π '' U ⊆ {ω | triple (Λ ω) a b} := by
    rintro _ ⟨p, hp, rfl⟩
    exact triple_of_strict hp (hm p)
  exact ENNReal.toReal_pos
    (((ho _ hU).measure_pos μ (hn.image π)).trans_le (measure_mono hsub)).ne'
    (measure_ne_top μ _)

end GrossCrossings.Directional.ThreeOpenFrames
