import GrossCrossings.Directional.LensJoinBottom41
import GrossCrossings.Directional.LensJoinScale41
import GrossCrossings.Directional.LensJoinExtend41
import GrossCrossings.Directional.LensJoinProject41

/-!
# An actual pointed representative on a pair of finite joins

Every positive cyclic order works. The homotopy lives on all arrays.
Only its endpoint is constrained on a neighborhood of the lower skeleton.
This does not identify its additive class with any specified sum.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinPole41

open LensSphere31 LensJoinModel41 LensJoinScale41 LensProject41 LensNormalize39

variable {p N k m : ℕ} [NeZero p] [Fintype (C p)]

/-- Starting with any equivariant vector nonzero over the lower skeleton
also allows later use of a vector chosen in general position. -/
theorem compactify (c : Pair p N → E k) (hc : Continuous c)
    (he : ∀ (a b : C p) x y, MovesBy a b x y → c y = ((a⁻¹*b).val : ℂ) • c x)
    (hn : ∀ x ∈ lowSet p N m, c x ≠ 0) :
    ∃ F : Pair p N × unitInterval → E k × ℝ, Continuous F ∧
      (∀ (a b : C p) x y, MovesBy a b x y → ∀ t,
        F (y,t) = (((a⁻¹*b).val : ℂ) • (F (x,t)).1, (F (x,t)).2)) ∧
      (∀ x t, normSq (F (x,t)) = 1) ∧ (∀ x, F (x,0) = (0,1)) ∧
      ∃ U : Set (Pair p N), IsOpen U ∧ lowSet p N m ⊆ U ∧ ∀ x ∈ U, F (x,1) = (0,-1) := by
  obtain ⟨ε,hε,_,U,hU,hs,hu⟩ := exists_scale c hc hn
  let ρ := fun x => scale ε (c x)
  have hr : Continuous ρ := (continuous_scale ε).comp hc
  have hpos : ∀ x, 0 ≤ ρ x := fun x => scale_nonneg _ _
  have hv : ∀ x, ρ x = 0 → c x ≠ 0 := fun _ h => ne_zero hε h
  refine ⟨fun z => H (c z.1) (ρ z.1) z.2, continuous_path hc hr hpos hv, ?_,
    fun x t => normSq_H (hpos x) (hv x) t, fun _ => H_zero _ _, U, hU, hs, ?_⟩
  · intro a b x y e t
    have hi : ρ y = ρ x := by
      unfold ρ
      rw [he a b x y e,scale_equiv]
    dsimp only
    rw [hi,he a b x y e]
    exact H_smul (norm_scalar (a⁻¹*b)) _ _ _
  · intro x hx
    exact (H_south_iff (hpos x) (hv x) 1).mpr ⟨rfl,hu x hx⟩

theorem pole (p N : ℕ) [NeZero p] [Fintype (C p)] (hk : 0 < k) :
    ∃ F : Pair p N × unitInterval → E k × ℝ, Continuous F ∧
      (∀ (a b : C p) x y, MovesBy a b x y → ∀ t,
        F (y,t) = (((a⁻¹*b).val : ℂ) • (F (x,t)).1, (F (x,t)).2)) ∧
      (∀ x t, normSq (F (x,t)) = 1) ∧ (∀ x, F (x,0) = (0,1)) ∧
      ∃ U : Set (Pair p N), IsOpen U ∧ lowSet p N (2*k-1) ⊆ U ∧
        ∀ x ∈ U, F (x,1) = (0,-1) := by
  obtain ⟨f,hf,he⟩ := LensJoinBottom41.bottom_any p N hk
  obtain ⟨c,hc,heq,hext⟩ := LensJoinExtend41.extend f hf he
  apply compactify c hc heq
  intro x hx
  let y : ↥(lowSet p N (2*k-1)) := ⟨x,hx⟩
  change c y.val ≠ 0
  rw [hext]
  exact norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (f y).property]; norm_num)

#print axioms compactify
#print axioms pole
end GrossCrossings.Directional.LensJoinPole41
