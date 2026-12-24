import GrossCrossings.Directional.WindowActualTriple
import GrossCrossings.Directional.ThreeMinimaContinuous

/-!
# Local constancy of the three minimizing lines in basis coordinates

The label on each of three ordered minimizing lines remains fixed up to
sign near a sample without ties. Only the central lattice needs a
discreteness hypothesis. No determinant cutoff or uniform bound on the
inverses of moving matrices is required.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open Filter ThreeMinimaContinuous
open scoped Topology

noncomputable section

variable {L M : Submodule ℤ Space} {u v a u' v' a' : Space}
  {R : Type*} [TopologicalSpace R] {e : R → (Space ≃L[ℝ] Space)} {r₀ : R}

/-- The central ball of radius three times the comparison length suffices.
Beyond that ball a single displacement bound handles every label. -/
theorem preserve_strict [DiscreteTopology L]
    (he : ContinuousAt (fun r => (e r).toContinuousLinearMap) r₀) (x : Space) :
    ∀ᶠ r in 𝓝 r₀, ∀ y ∈ L, ‖x‖ < ‖y‖ →
      ‖e r ((e r₀).symm x)‖ < ‖e r ((e r₀).symm y)‖ := by
  classical
  let S := {y : Space | y ∈ L ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ ≤ 3 * ‖x‖}
  have hb : (Metric.closedBall (0 : Space) (3 * ‖x‖) ∩ (L : Set Space)).Finite := by
    change (_ ∩ (L.toAddSubgroup : Set Space)).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hs : S.Finite := hb.subset fun _ hy => ⟨mem_closedBall_zero_iff.mpr hy.2.2,hy.1⟩
  let T := fun r => (e r₀).symm.trans (e r)
  have ht (y : Space) : Tendsto (fun r => ‖T r y‖) (𝓝 r₀) (𝓝 ‖y‖) := by
    have h : ContinuousAt (fun r => e r ((e r₀).symm y)) r₀ :=
      he.clm_apply continuousAt_const
    simpa only [T, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply] using h.norm.tendsto
  have hfin : ∀ᶠ r in 𝓝 r₀, ∀ y ∈ hs.toFinset, ‖T r x‖ < ‖T r y‖ := by
    apply (eventually_all_finset _).mpr
    intro y hy
    exact (ht x).eventually_lt (ht y) (hs.mem_toFinset.mp hy).2.1
  have hd := (displacement_tendsto he).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hfin,hd] with r hr hδ
  intro y hy hxy
  change ‖T r x‖ < ‖T r y‖
  by_cases h : ‖y‖ ≤ 3 * ‖x‖
  · exact hr y (hs.mem_toFinset.mpr ⟨hy,hxy,h⟩)
  change displacement (T r) < 1/2 at hδ
  linarith only [not_le.mp h, (abs_le.mp (norm_error (T r) x)).2,
    (abs_le.mp (norm_error (T r) y)).1, mul_le_mul_of_nonneg_right hδ.le (norm_nonneg x),
    mul_le_mul_of_nonneg_right hδ.le (norm_nonneg y)]

private theorem same_line (T : Space ≃L[ℝ] Space)
    (hm : ∀ x, x ∈ L ↔ T x ∈ M)
    (hu : ∀ x ∈ L, ∀ y ∈ L, ‖x‖ = ‖y‖ → x = y ∨ x = -y)
    (hx : u ∈ L) (hy : u' ∈ M)
    (hs : ∀ y ∈ L, ‖u‖ < ‖y‖ → ‖T u‖ < ‖T y‖)
    (h₀ : ‖u‖ ≤ ‖T.symm u'‖) (h₁ : ‖u'‖ ≤ ‖T u‖) :
    u' = T u ∨ u' = -T u := by
  have hmem : T.symm u' ∈ L := (hm _).mpr (by simpa using hy)
  have he : ‖T.symm u'‖ = ‖u‖ := by
    refine le_antisymm (le_of_not_gt fun h => ?_) h₀
    have h' := hs _ hmem h
    rw [T.apply_symm_apply] at h'
    exact h'.not_ge h₁
  rcases hu _ hmem _ hx he with h | h
  · exact .inl (by simpa using congrArg T h)
  exact .inr (by simpa using congrArg T h)

private theorem supply (h : u' = u ∨ u' = -u) (b : ℝ) :
    ∃ c : ℝ, c • u' = b • u := by
  rcases h with rfl | rfl
  · exact ⟨b,rfl⟩
  exact ⟨-b,by simp⟩

private theorem reverse_sign (h : u' = u ∨ u' = -u) : u = u' ∨ u = -u' := by
  rcases h with rfl | rfl
  · exact .inl rfl
  exact .inr (neg_neg _).symm

private theorem pair_transport (T : Space ≃L[ℝ] Space) (hu : u ≠ 0)
    (h : u' = T u ∨ u' = -T u) (x : Space) :
    LinearIndependent ℝ ![u',T x] ↔ LinearIndependent ℝ ![u,x] := by
  have hu' : u' ≠ 0 := by rcases h with rfl | rfl <;> simp [hu]
  rw [LinearIndependent.pair_iff' hu', LinearIndependent.pair_iff' hu]
  constructor
  · intro hi b hb
    obtain ⟨c,hc⟩ := supply h b
    exact hi c (hc.trans (by rw [← map_smul,hb]))
  · intro hi b hb
    obtain ⟨c,hc⟩ := supply (reverse_sign h) b
    exact hi c (T.injective (by rw [map_smul,hc,hb]))

private theorem plane_transport (T : Space ≃L[ℝ] Space)
    (h : u' = T u ∨ u' = -T u) (k : v' = T v ∨ v' = -T v) (x : Space) :
    T x ∈ Submodule.span ℝ ({u',v'} : Set Space) ↔
      x ∈ Submodule.span ℝ ({u,v} : Set Space) := by
  rw [Submodule.mem_span_pair, Submodule.mem_span_pair]
  constructor
  · rintro ⟨b,c,hbc⟩
    obtain ⟨d,hd⟩ := supply (reverse_sign h) b
    obtain ⟨f,hf⟩ := supply (reverse_sign k) c
    exact ⟨d,f,T.injective (by rw [map_add,map_smul,map_smul,hd,hf,hbc])⟩
  · rintro ⟨b,c,hbc⟩
    obtain ⟨d,hd⟩ := supply h b
    obtain ⟨f,hf⟩ := supply k c
    exact ⟨d,f,by rw [hd,hf,← map_smul,← map_smul,← map_add,hbc]⟩

/-- Strict order at the three reference lengths preserves all three choices
up to independent signs, even when the moving triple is chosen arbitrarily. -/
theorem transport (T : Space ≃L[ℝ] Space)
    (hm : ∀ x, x ∈ L ↔ T x ∈ M)
    (hu : ∀ x ∈ L, ∀ y ∈ L, ‖x‖ = ‖y‖ → x = y ∨ x = -y)
    (H : Shortest L u v a) (H' : Shortest M u' v' a')
    (h₁ : ∀ y ∈ L, ‖u‖ < ‖y‖ → ‖T u‖ < ‖T y‖)
    (h₂ : ∀ y ∈ L, ‖v‖ < ‖y‖ → ‖T v‖ < ‖T y‖)
    (h₃ : ∀ y ∈ L, ‖a‖ < ‖y‖ → ‖T a‖ < ‖T y‖) :
    (u' = T u ∨ u' = -T u) ∧ (v' = T v ∨ v' = -T v) ∧ (a' = T a ∨ a' = -T a) := by
  have back (x : Space) (hx : x ∈ M) : T.symm x ∈ L :=
    (hm _).mpr (by simpa using hx)
  have h₀ : u ≠ 0 := H.pair.indep.ne_zero 0
  have h₀' : u' ≠ 0 := H'.pair.indep.ne_zero 0
  have hu' := same_line T hm hu H.pair.left H'.pair.left h₁
    (H.pair.first _ (back _ H'.pair.left) (by simpa using h₀'))
    (H'.pair.first _ ((hm _).mp H.pair.left) (by simpa using h₀))
  have hv' := same_line T hm hu H.pair.right H'.pair.right h₂
    (H.pair.second _ (back _ H'.pair.right)
      ((pair_transport T h₀ hu' _).mp (by simpa using H'.pair.indep)))
    (H'.pair.second _ ((hm _).mp H.pair.right) ((pair_transport T h₀ hu' _).mpr H.pair.indep))
  refine ⟨hu',hv',same_line T hm hu H.top H'.top h₃ ?_ ?_⟩
  · apply H.least _ (back _ H'.top)
    rw [← plane_transport T hu' hv', T.apply_symm_apply]
    exact H'.out
  · apply H'.least _ ((hm _).mp H.top)
    rw [plane_transport T hu' hv']
    exact H.out

/-- In a moving basis chart all three ordered labels are locally constant
up to sign at every lattice without equal lengths on distinct lines. -/
theorem labels {Λ : R → Submodule ℤ Space} {v : R → Fin 3 → Space}
    [DiscreteTopology (Λ r₀)]
    (he : ContinuousAt (fun r => (e r).toContinuousLinearMap) r₀)
    (hΛ : ∀ᶠ r in 𝓝 r₀, ∀ x, x ∈ Λ r ↔ (e r).symm x ∈ L)
    (hf : ∀ᶠ r in 𝓝 r₀, Shortest (Λ r) (v r 0) (v r 1) (v r 2))
    (hu : ∀ x ∈ Λ r₀, ∀ y ∈ Λ r₀, ‖x‖ = ‖y‖ → x = y ∨ x = -y) :
    ∀ᶠ r in 𝓝 r₀, ∀ i, v r i = e r ((e r₀).symm (v r₀ i)) ∨
      v r i = -e r ((e r₀).symm (v r₀ i)) := by
  have hp := preserve_strict (L := Λ r₀) he
  filter_upwards [hΛ,hf,hp (v r₀ 0),hp (v r₀ 1),hp (v r₀ 2)] with r hm h h₁ h₂ h₃
  have hmap (x : Space) : x ∈ Λ r₀ ↔ ((e r₀).symm.trans (e r)) x ∈ Λ r := by
    rw [hΛ.self_of_nhds x, hm, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨ha,hb,hc⟩ := transport _ hmap hu hf.self_of_nhds h h₁ h₂ h₃
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hc

end

end GrossCrossings.Directional.WindowVoronoi
