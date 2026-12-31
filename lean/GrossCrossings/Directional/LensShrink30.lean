import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete contraction of a compact contractible subset

Sample a nullhomotopy of the identity at equally spaced times, clamped
to the unit interval. One radius works for every pair of adjacent times.
The ambient maps below have no continuity requirement outside the subset.
-/

namespace GrossCrossings.Directional.LensShrink30

private theorem times {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (t : ℕ → unitInterval), t 0 = 0 ∧ t N = 1 ∧
      ∀ i j : ℕ, i ≤ j+1 → j ≤ i+1 → dist (t i) (t j) < r := by
  let t : ℕ → unitInterval := Set.Icc.addNSMul zero_le_one (r/2)
  have hhalf := half_pos hr
  obtain ⟨N, hN⟩ := Set.Icc.addNSMul_eq_right (zero_le_one : (0:ℝ) ≤ 1) hhalf
  have hmono : Monotone t := Set.Icc.monotone_addNSMul zero_le_one hhalf.le
  have hstep : ∀ i j : ℕ, i ≤ j → j ≤ i+1 → dist (t i) (t j) < r := by
    intro i j hij hji
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    exact lt_of_le_of_lt
      (Set.Icc.abs_sub_addNSMul_le zero_le_one hhalf.le (t := t j) i
        ⟨hmono hij, hmono hji⟩) (half_lt_self hr)
  refine ⟨N, t, Subtype.ext (Set.Icc.addNSMul_zero zero_le_one),
    Subtype.ext (hN N le_rfl), ?_⟩
  intro i j hij hji
  rcases le_total i j with h | h
  · exact hstep i j h hji
  · rw [dist_comm]
    exact hstep j i h hij

/-- Discretize a contraction so that close points at equal or adjacent
time steps have images at distance strictly below the prescribed bound. -/
theorem shrink {X : Type*} [MetricSpace X] {D : Set X} (hd : IsCompact D)
    (hc : ContractibleSpace ↥D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : X) (N : ℕ) (f : ℕ → X → X) (r : ℝ),
      p ∈ D ∧ 0 < r ∧ (∀ x ∈ D, f 0 x = x) ∧ (∀ x ∈ D, f N x = p) ∧
      (∀ i x, x ∈ D → f i x ∈ D) ∧
      ∀ i j : ℕ, i ≤ j+1 → j ≤ i+1 →
        ∀ x ∈ D, ∀ y ∈ D, dist x y < r → dist (f i x) (f j y) < ε := by
  classical
  obtain ⟨p, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic ↥D).mp hc
  let _ : CompactSpace ↥D := isCompact_iff_compactSpace.mp hd
  have hu := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨N, t, ht0, htN, htimes⟩ := times hr
  let f : ℕ → X → X := fun i x => if hx : x ∈ D then (H (t i, ⟨x, hx⟩) : X) else x
  have hf (i : ℕ) (x : X) (hx : x ∈ D) : f i x = (H (t i, ⟨x, hx⟩) : X) := by
    exact dif_pos hx
  refine ⟨p, N, f, r, p.property, hr, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf 0 x hx, ht0, H.apply_zero]
    rfl
  · intro x hx
    rw [hf N x hx, htN, H.apply_one]
    rfl
  · intro i x hx
    rw [hf i x hx]
    exact (H (t i, ⟨x, hx⟩)).property
  · intro i j hij hji x hx y hy hxy
    rw [hf i x hx, hf j y hy]
    apply hclose (a := (t i, ⟨x, hx⟩)) (b := (t j, ⟨y, hy⟩))
    rw [Prod.dist_eq]
    exact max_lt (htimes i j hij hji) hxy

#print axioms shrink

end GrossCrossings.Directional.LensShrink30
