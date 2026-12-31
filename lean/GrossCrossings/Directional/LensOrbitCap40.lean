import GrossCrossings.Directional.LensCap39
import GrossCrossings.Directional.LensNormalize39
import GrossCrossings.Directional.LensOrbitFold40

/-! # A uniform cap for translates of a compact family

The minimum of two translated heights stays below one. The compact union
of its ranges over the nonidentity elements gives a single cutoff for all
pairs and all times. The parameter space may in particular be the unit interval.
-/

noncomputable section
namespace GrossCrossings.Directional.LensOrbitCap40

open LensSphere31 LensCap39 LensNormalize39

variable {n : ℕ} {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace T] [CompactSpace T]

private theorem north_of_one_le {z : E n × ℝ} (hu : normSq z = 1) (h : 1 ≤ z.2) :
    z = (0,1) := by
  unfold normSq at hu
  have ht : z.2 = 1 := by nlinarith [sq_nonneg ‖z.1‖]
  rw [ht] at hu
  exact Prod.ext (norm_eq_zero.mp (by nlinarith)) ht

/-- Even if the group is trivial or a parameter space is empty, the
height bound can be chosen strictly between zero and one. -/
theorem threshold (G : Type*) [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X]
    (H : X × T → E n × ℝ) (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hsep : ∀ g : G, g ≠ 1 → ∀ x t, H (x,t) = (0,1) → H (g • x,t) ≠ (0,1)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x t (i j : G), i ≠ j →
      cap a (H (i • x,t)) = (0,-1) ∨ cap a (H (j • x,t)) = (0,-1) := by
  let f (g : {g : G // g ≠ 1}) (z : X × T) :=
    min (H z).2 (H (g.val • z.1,z.2)).2
  have hf (g) : Continuous (f g) :=
    hc.snd.min (hc.snd.comp ((continuous_fst.const_smul g.val).prodMk continuous_snd))
  let K : Set ℝ := insert 0 (⋃ g, Set.range (f g))
  have hK : IsCompact K := (isCompact_iUnion fun g => isCompact_range (hf g)).insert 0
  have hz : (0 : ℝ) ∈ K := Set.mem_insert _ _
  obtain ⟨u, huK, hmax⟩ := hK.exists_isGreatest ⟨0,hz⟩
  have hu0 : 0 ≤ u := hmax hz
  have hu1 : u < 1 := by
    rcases Set.mem_insert_iff.mp huK with rfl | h
    · exact zero_lt_one
    obtain ⟨g, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨⟨x,t⟩, rfl⟩ := h
    by_contra! h
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
    exact hsep g.val g.property x t (north_of_one_le (hu _) h₁) (north_of_one_le (hu _) h₂)
  refine ⟨(u+1)/2, by linarith, by linarith, ?_⟩
  intro x t i j hij
  let g : {g : G // g ≠ 1} := ⟨j * i⁻¹, fun h => hij (mul_inv_eq_one.mp h).symm⟩
  have hm : f g (i • x,t) ≤ u :=
    hmax (Set.mem_insert_iff.mpr (.inr (Set.mem_iUnion.mpr ⟨g, _, rfl⟩)))
  change min (H (i • x,t)).2 (H ((j * i⁻¹) • (i • x),t)).2 ≤ u at hm
  rw [mul_smul, inv_smul_smul] at hm
  exact (min_le_iff.mp (hm.trans (show u ≤ (u+1)/2 by linarith))).imp
    (LensCap39.south _) (LensCap39.south _)

theorem above_ne_south {a : ℝ} (ha : a < 1) {z : E n × ℝ} (hz : a < z.2) :
    cap a z ≠ (0,-1) := by
  intro h
  have he : 2 * max (z.2 - a) 0 / (1 - a) - 1 = -1 := congrArg Prod.snd h
  rw [max_eq_left (sub_nonneg.mpr hz.le)] at he
  linarith [div_pos (mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hz)) (sub_pos.mpr ha)]

open LensOrbitFold40

/-- The folded family agrees with the capped translate on the unique
active slot and is the south pole if there is no active slot. -/
theorem exists_fold (G : Type*) [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X]
    (H : X × T → E n × ℝ) (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hsep : ∀ g : G, g ≠ 1 → ∀ x t, H (x,t) = (0,1) → H (g • x,t) ≠ (0,1)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      let F := fun z => cap a (H z)
      let R := foldTime G F
      (∀ t, Sparse G (fun x => F (x,t))) ∧
      Continuous R ∧
      (∀ z, normSq (R z) = 1) ∧
      (∀ (g : G) x t, R (g • x,t) = R (x,t)) ∧
      (∀ x t (i : G), a < (H (i • x,t)).2 → R (x,t) = F (i • x,t)) ∧
      (∀ x t (i : G), H (i • x,t) = (0,1) → R (x,t) = (0,1)) ∧
      ∀ x t, (∀ i : G, (H (i • x,t)).2 ≤ a) → R (x,t) = (0,-1) := by
  obtain ⟨a, ha, ha', h⟩ := threshold G H hc hu hsep
  let F := fun z => cap a (H z)
  have hF : Continuous F := (continuous_cap n a).comp hc
  have hunit (z) : normSq (F z) = 1 := LensCap39.sphere ha ha' _ (hu z)
  have hs : ∀ t, Sparse G (fun x => F (x,t)) := fun t x i j => h x t i j
  have hactive (x) (t) (i : G) (hi : a < (H (i • x,t)).2) :
      foldTime G F (x,t) = F (i • x,t) := by
    apply time_single G F x t i
    intro j hj
    exact (h x t j i hj).resolve_right (above_ne_south ha' hi)
  refine ⟨a, ha, ha', hs, continuous_time G F hF, time_sphere G F hunit hs,
    time_invariant G F, hactive, ?_, ?_⟩
  · intro x t i hi
    have hit : a < (H (i • x,t)).2 := by rw [hi]; exact ha'
    rw [hactive x t i hit]
    exact (congrArg (cap a) hi).trans (LensCap39.north n ha')
  · intro x t ht
    exact time_south G F x t (fun i => LensCap39.south _ (ht i))

#print axioms threshold
#print axioms exists_fold

end GrossCrossings.Directional.LensOrbitCap40
