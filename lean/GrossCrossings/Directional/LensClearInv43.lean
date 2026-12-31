import GrossCrossings.Directional.LensClear43
import GrossCrossings.Directional.LensAverage31

/-! # Invariant approximation and orbit separation

Average an ambient C¹ approximation before separating the prescribed
pairs. Invariance of both scalar tags lets every subsequent perturbation
preserve this symmetry.
-/

namespace GrossCrossings.Directional.LensClearInv43

open LensSphere31 LensOrbitBatch40 LensOrbitAvoid40

variable {Z U W ι G : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Finite ι] [Group G] [Finite G] [MulAction G W] [MulAction G Z] {n : ℕ}

/-- Invariance is required on the whole ambient space. The error bound
is only tested on the compact embedded set. -/
theorem approx (j : Z → W) (hj : Topology.IsClosedEmbedding j)
    (F : Z → E n) (hF : Continuous F) (C : ι → Chart U W)
    (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ (E n))
    (ha : ∀ a : G, ContDiff ℝ 1 (fun x : W => a • x))
    (hjg : ∀ (a : G) z, j (a • z) = a • j z)
    (hFg : ∀ (a : G) z, F (a • z) = F z)
    (hβ : ∀ i (a : G) x, (C i).β₀ (a • x) = (C i).β₀ x ∧
      (C i).β₁ (a • x) = (C i).β₁ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : W → E n, ContDiff ℝ 1 h ∧ (∀ z, dist (h (j z)) (F z) < ε) ∧
      (∀ (a : G) x, h (a • x) = h x) ∧ ∀ i, (C i).Clear h := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg, hnear, -⟩ := LensClear43.approx j hj F hF
    (fun i : Empty => (i.elim : Chart U W)) hd hε
  let w := (Fintype.card G : ℝ)⁻¹
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _a : G, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  let v (x : W) := ∑ a : G, w • g (a • x)
  have hv : ContDiff ℝ 1 v :=
    ContDiff.sum fun a _ => (hg.comp (ha a)).const_smul w
  let P (u : W → E n) := (∀ z, dist (u (j z)) (F z) < ε) ∧
    ∀ (a : G) x, u (a • x) = u x
  have hp : P v := by
    constructor
    · intro z
      apply Metric.mem_ball.mp
      refine (convex_ball (F z) ε).sum_mem (z := fun a : G => g (a • j z))
        (fun _ _ => (inv_pos.mpr hc).le) hw ?_
      intro a _
      apply Metric.mem_ball.mpr
      simpa only [hjg a z, hFg a z] using hnear (a • z)
    · intro a x
      unfold v
      refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
      intro b
      rw [← mul_smul]
      rfl
  have hop : ∀ i (u : W → E n), ContDiff ℝ 1 u → P u →
      IsOpen {A : E n × E n | P (tilt u (C i).β₀ (C i).β₁ A)} := by
    intro i u hu hP
    let T := tilt u (C i).β₀ (C i).β₁
    have hi (A : E n × E n) (a : G) (x : W) : T A (a • x) = T A x := by
      simp only [T, tilt, hP.2 a x, (hβ i a x).1, (hβ i a x).2]
    have hT : Continuous (Function.uncurry T) :=
      joint hu.continuous (C i).hb₀.continuous (C i).hb₁.continuous
    let bad := {y : (E n × E n) × Z | ε ≤ dist (T y.1 (j y.2)) (F y.2)}
    have hb : IsClosed bad := isClosed_le continuous_const
      ((hT.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))).dist
        (hF.comp continuous_snd))
    have heq : {A : E n × E n | P (T A)} = (Prod.fst '' bad)ᶜ := by
      ext A
      constructor
      · rintro h ⟨⟨B, z⟩, hz, rfl⟩
        exact (h.1 z).not_ge hz
      · intro h
        refine ⟨fun z => ?_, hi A⟩
        exact lt_of_not_ge fun hz => h ⟨(A,z), hz, rfl⟩
    exact heq.symm ▸ (isClosedMap_fst_of_compactSpace bad hb).isOpen_compl
  obtain ⟨h, hh, hP, -, hclear⟩ := perturb_open hd v hv C P hp hop
  exact ⟨h, hh, hP.1, hP.2, hclear⟩

#print axioms approx

end GrossCrossings.Directional.LensClearInv43
