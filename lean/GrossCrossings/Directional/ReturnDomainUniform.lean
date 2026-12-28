import GrossCrossings.Directional.ReturnDomainIndicator

/-! # Uniform inner and outer tests on compact sets

For each fixed tolerance the same cutoff for s works for all rescaled
coordinates in a compact set, all positive determinants, and all
completions having the prescribed determinant.
-/

namespace GrossCrossings.Directional.ReturnDomain

open Filter Topology Set
noncomputable section

private theorem uniform_zero {K : Set Space} (hK : IsCompact K)
    {P : ℝ × Space → Prop} (h : ∀ w ∈ K, ∀ᶠ q in 𝓝 ((0:ℝ), w), P q) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ w ∈ K, P (s,w) := by
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior {q | P q} := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    change s = 0 at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (h w hw)
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  filter_upwards [hU.mem_nhds (h0 (mem_singleton (0:ℝ)))] with s hs w hw
  exact interior_subset (hUV (show (s,w) ∈ U ×ˢ V from ⟨hs,hV hw⟩))

theorem uniform_coefficients {K : Set Space} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ w ∈ K, minor s w ≠ 0 ∧
      ∀ i, |coefficient i s w - limitValue i w| < ε := by
  apply uniform_zero (P := fun q => minor q.1 q.2 ≠ 0 ∧
    ∀ i, |coefficient i q.1 q.2 - limitValue i q.2| < ε) hK
  intro w _
  have hm := (minor_continuous.tendsto (0,w)).eventually_ne (by simp [minor_zero] : minor 0 w ≠ 0)
  refine hm.and (eventually_all.mpr fun i => ?_)
  have he : Continuous (fun q : ℝ × Space => limitValue i q.2) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
      subst i <;> simp only [limitValue, Matrix.cons_val] <;> fun_prop
  have hc := (coefficient_continuousAt i w).tendsto.sub (he.tendsto (0,w))
  have hv : Tendsto (fun q : ℝ × Space => coefficient i q.1 q.2 - limitValue i q.2)
      (𝓝 (0,w)) (𝓝 (0:ℝ)) := by simpa only [coefficient_zero, sub_self] using hc
  simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp hv ε hε)

def strip (ε : ℝ) : Set Space :=
  {w | ∀ i, limitValue i w ≤ 2/3 + ε}

theorem strip_zero : strip 0 = domain := by
  ext w
  simp only [strip, mem_ofPred_eq, add_zero, mem_domain_iff]

theorem uniform_bracket {K : Set Space} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ K, ∀ (r l : ℝ), r ≠ 0 →
      (frame s r l w).det = r^3 →
      (w ∈ strip (-ε) → w ∈ event s r l) ∧ (w ∈ event s r l → w ∈ strip ε) := by
  have he : 0 < ε/2 := by linarith
  have ht : Tendsto (fun s : ℝ => (Real.exp (2*s/3)-1) / s)
      (𝓝[>] 0) (𝓝 (2/3)) :=
    tendsto_threshold (s := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  have hu := (uniform_coefficients hK he).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [hu, Metric.tendsto_nhds.mp ht _ he, self_mem_nhdsWithin]
    with s hs hcap hpos w hw r l hr hd
  change 0 < s at hpos
  rw [Real.dist_eq] at hcap
  obtain ⟨hm,hc⟩ := hs w hw
  have hv (i : Fin 3) : diagonal i s r l w ≤ Real.exp (2*s/3) ↔
      coefficient i s w ≤ (Real.exp (2*s/3)-1)/s := by
    rw [diagonal_eq hpos.le hr hm hd, le_div_iff₀ hpos]
    constructor <;> intro hi <;> linarith only [hi]
  constructor
  · intro hw' i
    exact (hv i).mpr (by linarith only [hw' i, (abs_lt.mp (hc i)).2, (abs_lt.mp hcap).1])
  · intro hw' i
    linarith only [(hv i).mp (hw' i), (abs_lt.mp (hc i)).1, (abs_lt.mp hcap).2]

end
end GrossCrossings.Directional.ReturnDomain
