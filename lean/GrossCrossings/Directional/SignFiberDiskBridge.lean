import GrossCrossings.Directional.SignFiberDiskLaw

/-!
# From measurable disk paths to the selected mixed moments

Mix the shear and both translations over an arbitrary probability space.
The actual finite disk counts and their integrals are measurable in the
parameter under joint measurability of the three coordinates. This gives
the selected row estimates without a separate row realization or estimates
for the single fibers. Empirical identification of the two moments and
bounds outside the single-fiber region are still required.
-/

namespace GrossCrossings.Directional.SignFiberDiskBridge

open Real Filter Finset MeasureTheory SignFiberGrid SignFiberDiskEvent
  SignFiberDiskLaw SignFiberDiskAssembly SignFiberVerticalPattern
  SignFiberAllHits SignFiberFullIntegral SignFiberPins SignFiberAssembly
  SignFiberAssemblyRate SignFiberRowBridge SignFiberGeneral SignFiberShape
  SignFiberKernelTail SignFiberAverageRows SignFiberClipped SignFiberFormula Topology

noncomputable section

variable {ξ ι : Type*} [MeasurableSpace ξ] [Fintype ι] [DecidableEq ι]

/-- Joint measurability in the mixing variable and the shortest length. -/
structure Joint (P : ξ → SignFiberDiskLaw.Path) : Prop where
  shear : Measurable (fun z : ξ × ℝ ↦ (P z.1).shear z.2)
  hor : Measurable (fun z : ξ × ℝ ↦ (P z.1).hor z.2)
  vert : Measurable (fun z : ξ × ℝ ↦ (P z.1).vert z.2)

variable {P : ξ → SignFiberDiskLaw.Path}

omit [DecidableEq ι] in
private theorem measurable_hit (hP : Joint P) (N : ι → ℕ) (x : ∀ i, Point (N i))
    (u : ℝ) (σ : ι → Bool) :
    MeasurableSet {z : ξ × ℝ | signedHit N x z.2 ((P z.1).shear z.2) u
      ((P z.1).hor z.2) ((P z.1).vert z.2) σ} := by
  unfold signedHit SignFiberMetric.Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hx := (hP.hor.add_const (signed σ (fun l ↦ a (x l)))).sub_const (i : ℝ)
  have hy := (hP.vert.add_const (signed σ (fun l ↦ b (x l)))).sub_const (j : ℝ)
  have h₁ := (measurable_snd.mul (hx.add (hP.shear.mul hy))).pow_const 2
  have h₂ := (hy.div measurable_snd).pow_const 2
  exact measurableSet_le (h₁.add h₂).sqrt measurable_const

private theorem measurable_card (hP : Joint P) (N : ι → ℕ) (J : Finset ι)
    (σ : ↥Jᶜ → Bool) (x : ∀ i, Point (N i)) (u : ℝ) :
    Measurable (fun z : ξ × ℝ ↦ (diskHits N J σ x z.2 ((P z.1).shear z.2) u
      ((P z.1).hor z.2) ((P z.1).vert z.2)).card) := by
  simp only [diskHits, card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  exact Measurable.ite (measurable_hit hP N x u _) measurable_const measurable_const

omit [DecidableEq ι] in
private theorem measurable_all (hP : Joint P) (N : ι → ℕ) (i : ι)
    (x : ∀ i, Point (N i)) (u : ℝ) :
    Measurable (fun z : ξ × ℝ ↦ (allHits N i x z.2 ((P z.1).shear z.2) u
      ((P z.1).hor z.2) ((P z.1).vert z.2)).card) := by
  simp only [allHits, card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  apply Measurable.ite _ measurable_const measurable_const
  by_cases ht : τ i = true
  · simp only [ht, true_and]
    exact measurable_hit hP N x u τ
  · simp [ht]

private theorem measurable_integral {f : ξ → ℝ → ℝ} {b : ℝ}
    (h : Measurable (fun z : ξ × ℝ ↦ f z.1 z.2)) :
    Measurable (fun z ↦ ∫ s in Set.Ioc (0:ℝ) b, f z s) :=
  (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 b))).measurable

/-- The path-integral measurability required by DiskLaw.mixed follows from
the three coordinate maps. This includes the all-free row. -/
theorem count_measurable (hP : Joint P) (N : ι → ℕ) (i : ι)
    (pin : ∀ J : Finset ι, J ≠ univ → ↥Jᶜ) {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a)
    (r : ℕ) (J : Finset ι) :
    Measurable (fun z ↦ (P z).count N i pin u a r J) := by
  have hcast : Measurable (fun n : ℕ ↦ (n.descFactorial r : ℝ)) := measurable_of_countable _
  unfold SignFiberDiskLaw.Path.count single
  by_cases hJ : J = univ
  · simp only [dif_pos hJ, full, intervalIntegral.integral_of_le (mul_nonneg hu.le ha)]
    apply measurable_integral
    apply Measurable.mul (by fun_prop)
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro q _
    exact hcast.comp (measurable_all hP N i q.val u)
  · simp only [dif_neg hJ, visible, intervalIntegral.integral_of_le (mul_nonneg hu.le ha)]
    apply measurable_integral
    apply Measurable.mul (by fun_prop)
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro q _
    apply Finset.measurable_fun_sum
    intro σ _
    exact hcast.comp (measurable_card hP N J σ q.val u)

variable {δ γ : ℝ} {L : Rates γ}

/-- A sampler on the actual finite type of selected indices, leaving
the numerical threshold and the geometric constraints to the bridge. -/
structure Design (ξ : Type*) [MeasurableSpace ξ] (I : Finset ℕ) where
  N : ↥I → ℕ
  min : ∀ i, 3 ≤ N i
  coprime : Pairwise (fun i j ↦ (N i).Coprime (N j))
  i : ↥I
  pin : ∀ J : Finset ↥I, J ≠ univ → ↥Jᶜ
  P : ξ → SignFiberDiskLaw.Path
  joint : Joint P

def radius (I : Finset ℕ) := √(1 / (π * M I))

variable {I : Finset ℕ}

/-- Use only the intersection with I. No values on other subsets
enter the selected sum. -/
def component (D : Design ξ I) (μ : Measure ξ) (r : ℕ) (a o t : ℝ) : SignFiberRowBridge.Part ℕ where
  f J := ∫ z, (D.P z).count D.N D.i D.pin (radius I) a r (J.subtype (· ∈ I)) ∂μ
  o := o
  z := t

theorem component_pull (D : Design ξ I) (μ : Measure ξ) (r : ℕ) (a o t : ℝ) :
    pull I (component D μ r a o t).f =
      fun J ↦ ∫ z, (D.P z).count D.N D.i D.pin (radius I) a r J ∂μ := by
  funext J
  have hs : (J.image Subtype.val).subtype (· ∈ I) = J := by
    ext i
    simp
  simp only [component, pull, hs]


universe w'

/-- The integers, signs and probability law can change with the row.
The two outputs use the same sampler. No bound on a single integral is
part of these hypotheses. -/
structure Identified (L : Rates γ) (I : Finset ℕ) (r : ℕ) (a : ℝ)
    {Ξ : Type w'} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (P Q : SignFiberRowBridge.Part ℕ) : Prop where
  restricted : Outside L I.card 0 P.o P.z
  total : Outside L I.card 1 Q.o Q.z
  disk : ∃ D : Design Ξ I,
    pull I P.f = pull I (component D μ r a P.o P.z).f ∧
    pull I Q.f = pull I (component D μ r (exp (L.ε * I.card)) Q.o Q.z).f

/-- A single threshold works even when a varies anywhere between zero
and the full exponential height. -/
theorem rows (S : Setup L δ) (he : L.ε < log 2)
    {I : ℕ → Finset ℕ} {r : ℕ → ℕ}
    (hm : Tendsto (fun i => (I i).card) atTop atTop) (hr : Tendsto r atTop atTop)
    (hrm : ∀ᶠ i in atTop, r i ≤ (I i).card) :
    ∀ᶠ i in atTop, ∀ {Ξ : Type w'} [MeasurableSpace Ξ] (μ : Measure Ξ)
      [IsProbabilityMeasure μ] (a : ℝ), 0 ≤ a → a ≤ exp (L.ε * (I i).card) →
    ∀ P Q, Identified L (I i) (r i) a μ P Q →
    Rows L (I i) (r i) (S.threshold (I i).card) δ a
      (P.term L (I i).card 0) (Q.term L (I i).card (4*A)) := by
  filter_upwards [hm.eventually (mixed.{0,w'} S.pos S.small L.ε_nonneg),
    S.eventually_geometry he hm 0, hr.eventually_gt_atTop 0, hrm,
    SignFiberKernelTail.eventually_geometry S.height hm hr (L.c₂-3*L.ε)]
      with i h hgeom hpos hi ht
  intro Ξ _ μ _ a ha ha' P Q H
  obtain ⟨hl,hg,_,hheight⟩ := hgeom
  obtain ⟨D,hp,hq⟩ := H.disk
  have hu : 0 < radius (I i) := by unfold radius M; positivity
  have hu2 : (radius (I i))^2 = 1/(π*M (I i)) := by
    unfold radius
    exact Real.sq_sqrt (by unfold M; positivity)
  have hh := (hheight _ hu2).le
  have hc : (univ : Finset ↥(I i)).card = (I i).card := by simp
  have hu' : (radius (I i))^2 = (1:ℝ)/(π*M (univ : Finset ↥(I i))) := by
    simpa only [M,hc] using hu2
  have hbase := h _ D.N hc D.min D.coprime _ _ hpos hi hl hg
    1 _ a (by norm_num) (by norm_num) hu hu' ha ha'
  have hcut := hbase ((mul_le_mul_of_nonneg_left ha' (sq_nonneg _)).trans hh)
    D.i D.pin Ξ μ D.P (count_measurable D.joint D.N D.i D.pin hu ha _) P.o P.z
  have hfull := h _ D.N hc D.min D.coprime _ _ hpos hi hl hg
    1 _ _ (by norm_num) (by norm_num) hu hu' (exp_pos _).le le_rfl hh
    D.i D.pin Ξ μ D.P (count_measurable D.joint D.N D.i D.pin hu (exp_pos _).le _) Q.o Q.z
  refine ⟨hl.trans_le (mul_le_mul_of_nonneg_right S.within (by positivity)),?_,?_,
    costs S (by have := A_pos; positivity) H.restricted, costs S le_rfl H.total⟩
  · apply SignFiberRowBridge.lift
    simpa only [SignFiberRowBridge.Part.term, piece, data, S.gain, add_zero, A, one_pow,
      mul_one, hp, component_pull] using hcut
  · have hq' : Conditional (I i) (r i) (S.threshold (I i).card)
        (A*K (r i) (exp (L.ε*(I i).card))) (Q.term L (I i).card 0) := by
      apply SignFiberRowBridge.lift
      simpa only [SignFiberRowBridge.Part.term, piece, data, S.gain, add_zero, A, one_pow,
        mul_one, hq, component_pull] using hfull
    have hx : -(L.c₂-3*L.ε) = 3*L.ε-L.c₂ := by ring
    simpa only [SignFiberRowBridge.Part.term,piece,hx,add_zero,add_mul] using restore ht hq'

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {ν : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℕ} {Z : ∀ i, Ω i → ℝ}
  {p k r : ℕ → ℕ} {v : ℝ}

/-- The fixed-cutoff version allows the rates and the sampler to depend
on that cutoff. It asserts no uniformity of the empirical input. -/
def Observation (ν : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℕ) (Z : ∀ i, Ω i → ℝ)
    (p k r : ℕ → ℕ) (δ γ : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ (L : Rates γ) (_ : Setup L δ)
    (P Q : ℕ → SignFiberRowBridge.Part ℕ), L.ε < log 2 ∧
    ∀ᶠ i in atTop,
      (∃ (Ξ : Type w') (_ : MeasurableSpace Ξ) (μ : Measure Ξ), IsProbabilityMeasure μ ∧
        Identified L (range (k i)) (r i) a μ (P i) (Q i)) ∧
      SignFiberGridMoment.truncated (ν i) (X i) (Z i) (r i) a =
        (P i).read (range (k i)) (selected p i) ∧
      SignFiberGridMoment.total (ν i) (X i) (r i) =
        (Q i).read (range (k i)) (selected p i)

theorem selected_rows (hk : Tendsto k atTop atTop) (hr : Tendsto r atTop atTop)
    (hrk : ∀ᶠ i in atTop, r i ≤ k i)
    (h : Observation ν X Z p k r δ γ) : SelectedRows ν X Z p k r δ γ := by
  intro a ha
  obtain ⟨L,S,P,Q,he,hobs⟩ := h a ha
  refine ⟨L,fun i => S.threshold (range (k i)).card,fun i => (P i).term L (range (k i)).card 0,
    fun i => (Q i).term L (range (k i)).card (4*A), ?_⟩
  have ht : Tendsto (fun i => (range (k i)).card) atTop atTop := by simpa only [card_range] using hk
  have hs : ∀ᶠ i in atTop, r i ≤ (range (k i)).card := by simpa only [card_range] using hrk
  filter_upwards [rows (I := fun i => range (k i)) S he ht hr hs,
    S.eventually_geometry he ht a, hobs] with i hi hg hi'
  obtain ⟨Ξ, hΞ, μ, hμ, hd⟩ := hi'.1
  exact ⟨hi μ a ha hg.2.2.1 _ _ hd,hi'.2⟩

/-- At any finite critical ratio, joint measurability and the mixed
disk identities suffice for the single-fiber part of both estimates. -/
theorem moments (hk : Tendsto k atTop atTop) (hr : Tendsto r atTop atTop)
    {x : ℝ} (hx : Tendsto (fun i => (2:ℝ)^(r i-1) / ((k i:ℝ) * log (k i))) atTop (𝓝 x))
    (hw : Weights (fun i => range (k i)) (selected p) r δ γ v)
    (h : Observation ν X Z p k r δ γ) :
    SignFiberGridMoment.MomentEstimates ν X Z r
      (fun i => SignFiberCrossing.T p (2^(r i-1)) (k i)) :=
  moments_of_selected hk hr hw (selected_rows hk hr (eventually_rank hk hx) h)

end
end GrossCrossings.Directional.SignFiberDiskBridge
