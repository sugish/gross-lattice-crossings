import GrossCrossings.Directional.LensAverage31
import GrossCrossings.Directional.LensApprox31

/-!
# Equivariant smooth approximation on a product of spheres and an interval

Extend the given map along the compact embedding, approximate by a smooth
map, then average the rotated approximants with inverse target rotations.
Each corrected value stays in the same open ball around the original value.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSmooth37

open LensSphere31 Metric
open scoped ContDiff

variable {p q k : ℕ} [NeZero p]

/-- Include both spheres and the time coordinate into the ambient space. -/
def inc (z : (S q × S q) × unitInterval) : (E q × E q) × ℝ :=
  (((z.1.1 : E q), (z.1.2 : E q)), (z.2 : ℝ))

theorem closed_inc : Topology.IsClosedEmbedding (inc (q := q)) := by
  have hs : Topology.IsClosedEmbedding (Subtype.val : S q → E q) :=
    isClosed_sphere.isClosedEmbedding_subtypeVal
  have ht : Topology.IsClosedEmbedding (Subtype.val : unitInterval → ℝ) :=
    isClosed_Icc.isClosedEmbedding_subtypeVal
  exact (hs.prodMap hs).prodMap ht

private theorem approx_raw (V : (S q × S q) × unitInterval → E k) (hV : Continuous V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (E q × E q) × ℝ → E k, ContDiff ℝ 1 g ∧ ∀ z, dist (g (inc z)) (V z) < ε := by
  obtain ⟨u, hu⟩ := ContinuousMap.exists_extension (closed_inc (q := q)) ⟨V, hV⟩
  have hd : u ∈ closure {g : C((E q × E q) × ℝ, E k) | ContDiff ℝ ∞ g} :=
    ContinuousMap.dense_setOfPred_contDiff u
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hd
  obtain ⟨g, hg, hdist⟩ := hd (Set.range (inc (q := q)), ε)
    ⟨isCompact_range closed_inc.continuous, hε⟩
  change ContDiff ℝ ∞ g at hg
  change ∀ y ∈ Set.range (inc (q := q)), dist (g y) (u y) < ε at hdist
  refine ⟨g, hg.of_le (by simp), fun z => ?_⟩
  have huz : u (inc z) = V z := DFunLike.congr_fun hu z
  rw [← huz]
  exact hdist _ ⟨z, rfl⟩

private def χ : C p × C p →* C p :=
  (MonoidHom.fst _ _)⁻¹ * MonoidHom.snd _ _

private def turn (a : C p × C p) (z : (E q × E q) × ℝ) : (E q × E q) × ℝ :=
  ((scalarIso a.1 z.1.1, scalarIso a.2 z.1.2), z.2)

private theorem rot_mul (a b : C p) (x : E k) :
    scalarIso (a * b) x = scalarIso a (scalarIso b x) :=
  mul_smul (a.val : ℂ) (b.val : ℂ) x

private theorem turn_mul (a b : C p × C p) (z : (E q × E q) × ℝ) :
    turn (a * b) z = turn a (turn b z) := by
  simp only [turn, Prod.fst_mul, Prod.snd_mul, rot_mul]

private theorem cd_turn (a : C p × C p) : ContDiff ℝ 1 (turn (q := q) a) :=
  (((scalarIso (n := q) a.1).contDiff.comp contDiff_fst.fst).prodMk
    ((scalarIso (n := q) a.2).contDiff.comp contDiff_fst.snd)).prodMk contDiff_snd

/-- Difference-equivariant approximation to any prescribed positive accuracy. -/
theorem approx_lt (V : (S q × S q) × unitInterval → E k) (hV : Continuous V)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (E q × E q) × ℝ → E k, ContDiff ℝ 1 G ∧
      (∀ z, dist (G (inc z)) (V z) < ε) ∧
      ∀ (a b : C p) x y t, G (inc ((a • x, b • y), t)) =
        ((a⁻¹ * b).val : ℂ) • G (inc ((x,y),t)) := by
  classical
  obtain ⟨g, hg, hclose⟩ := approx_raw V hV hε
  let _ : Fintype (C p) := Fintype.ofFinite _
  let w := (Fintype.card (C p × C p) : ℝ)⁻¹
  have hc : 0 < (Fintype.card (C p × C p) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _a : C p × C p, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  let G (z : (E q × E q) × ℝ) :=
    ∑ a : C p × C p, w • scalarIso (χ a)⁻¹ (g (turn a z))
  refine ⟨G, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun a _ =>
      ((scalarIso (n := k) (χ a)⁻¹).contDiff.comp (hg.comp (cd_turn a))).const_smul w
  · intro z
    apply Metric.mem_ball.mp
    refine (convex_ball (V z) ε).sum_mem
      (z := fun a : C p × C p => scalarIso (χ a)⁻¹ (g (turn a (inc z))))
      (fun _ _ => (inv_pos.mpr hc).le) hw ?_
    intro a _
    apply Metric.mem_ball.mpr
    have h := hclose ((a.1 • z.1.1, a.2 • z.1.2), z.2)
    rw [he] at h
    change dist (g (turn a (inc z))) (scalarIso (χ a) (V z)) < ε at h
    have h1 (x : E k) : scalarIso (1 : C p) x = x := one_smul ℂ x
    rw [← (scalarIso (χ a)).isometry.dist_eq, ← rot_mul, mul_inv_cancel, h1]
    exact h
  · intro a b x y t
    change G (turn (a, b) (inc ((x, y), t))) = scalarIso (χ (a, b)) (G (inc ((x, y),t)))
    unfold G
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (a,b)) _ _ ?_
    intro c
    rw [map_smul, ← rot_mul, show Equiv.mulRight (a, b) c = c * (a, b) by rfl,
      map_mul, mul_inv_rev,
      mul_inv_cancel_left, turn_mul]

/-- In particular a uniform strict error below one is attainable. -/
theorem approx (V : (S q × S q) × unitInterval → E k) (hV : Continuous V)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t)) :
    ∃ G : (E q × E q) × ℝ → E k, ContDiff ℝ 1 G ∧
      (∀ z, dist (G (inc z)) (V z) < 1) ∧
      ∀ (a b : C p) x y t, G (inc ((a • x, b • y), t)) =
        ((a⁻¹ * b).val : ℂ) • G (inc ((x,y),t)) :=
  approx_lt V hV he one_pos

#print axioms approx_lt
#print axioms approx

end GrossCrossings.Directional.LensSmooth37
