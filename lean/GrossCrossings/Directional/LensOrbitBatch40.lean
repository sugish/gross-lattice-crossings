import GrossCrossings.Directional.LensOrbitAvoid40
import Mathlib.Topology.Maps.Proper.Basic

/-! Simultaneous avoidance on finitely many compact parameter sets.
The charts share a parameter space, so smaller charts can be padded. -/

namespace GrossCrossings.Directional.LensOrbitBatch40

open LensOrbitAvoid40

/-- The tag identities are local to the compact set of parameters. -/
structure Chart (U E : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Set U
  g₀ : U → E
  g₁ : U → E
  β₀ : E → ℝ
  β₁ : E → ℝ
  compact : IsCompact K
  hg₀ : ContDiff ℝ 1 g₀
  hg₁ : ContDiff ℝ 1 g₁
  hb₀ : ContDiff ℝ 1 β₀
  hb₁ : ContDiff ℝ 1 β₁
  h0 : ∀ x ∈ K, β₀ (g₀ x) = 1 ∧ β₁ (g₀ x) = 0
  h1 : ∀ x ∈ K, β₀ (g₁ x) = 0 ∧ β₁ (g₁ x) = 1

private theorem open_all {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) (P : Y → X → Prop)
    (ho : IsOpen {z : Y × X | P z.1 z.2}) :
    IsOpen {y : Y | ∀ x ∈ K, P y x} := by
  let := isCompact_iff_compactSpace.mp hK
  let bad := {z : Y × K | ¬ P z.1 z.2.val}
  have hb : IsClosed bad := ho.isClosed_compl.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : {y : Y | ∀ x ∈ K, P y x} = (Prod.fst '' bad)ᶜ := by
    ext y
    constructor
    · rintro hy ⟨⟨z, x⟩, hx, rfl⟩
      exact hx (hy x.val x.property)
    · intro hy x hx
      by_contra h
      exact hy ⟨(y, ⟨x, hx⟩), h, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hb).isOpen_compl

variable {U E V ι : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V]

def Chart.Clear (D : Chart U E) (h : E → V) : Prop :=
  ∀ x ∈ D.K, h (D.g₀ x) ≠ 0 ∨ h (D.g₁ x) ≠ 0

/-- Each previously achieved avoidance condition is open in the new parameters. -/
theorem Chart.isOpen_clear (D : Chart U E) {Y : Type*} [TopologicalSpace Y]
    {F : Y → E → V} (hf : Continuous (Function.uncurry F)) :
    IsOpen {y : Y | D.Clear (F y)} := by
  apply open_all D.compact (fun y x => F y (D.g₀ x) ≠ 0 ∨ F y (D.g₁ x) ≠ 0)
  have h₀ : Continuous (fun z : Y × U => F z.1 (D.g₀ z.2)) :=
    hf.comp (continuous_fst.prodMk (D.hg₀.continuous.comp continuous_snd))
  have h₁ : Continuous (fun z : Y × U => F z.1 (D.g₁ z.2)) :=
    hf.comp (continuous_fst.prodMk (D.hg₁.continuous.comp continuous_snd))
  exact (isClosed_eq h₀ continuous_const).isOpen_compl.union
    (isClosed_eq h₁ continuous_const).isOpen_compl

variable [NormedSpace ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

/-- Preserve any condition that is open in the translation parameters at
each step. The map stays unchanged on the common zero locus of all tags. -/
theorem perturb_open [Finite ι] (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ V)
    (h : E → V) (hh : ContDiff ℝ 1 h) (C : ι → Chart U E)
    (P : (E → V) → Prop) (hp : P h)
    (hop : ∀ i (u : E → V), ContDiff ℝ 1 u → P u →
      IsOpen {A : V × V | P (tilt u (C i).β₀ (C i).β₁ A)}) :
    ∃ h' : E → V, ContDiff ℝ 1 h' ∧ P h' ∧
      (∀ x, (∀ i, (C i).β₀ x = 0 ∧ (C i).β₁ x = 0) → h' x = h x) ∧
      ∀ i, (C i).Clear h' := by
  classical
  let := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι, ∃ u : E → V, ContDiff ℝ 1 u ∧ P u ∧
      (∀ x, (∀ i, (C i).β₀ x = 0 ∧ (C i).β₁ x = 0) → u x = h x) ∧
      ∀ i ∈ s, (C i).Clear u by
    obtain ⟨u, hu, hpu, hfix, hc⟩ := hs Finset.univ
    exact ⟨u, hu, hpu, hfix, fun i => hc i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨h, hh, hp, fun _ _ => rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu, hpu, hfix, hc⟩ := ih
    let F := tilt u (C i).β₀ (C i).β₁
    have hF : Continuous (Function.uncurry F) :=
      joint hu.continuous (C i).hb₀.continuous (C i).hb₁.continuous
    let W := {A | P (F A)} ∩ ⋂ j ∈ s, {A | (C j).Clear (F A)}
    have hW : IsOpen W := (hop i u hu hpu).inter
      (isOpen_biInter_finset fun j _ => (C j).isOpen_clear hF)
    have hw : (0 : V × V) ∈ W := by
      refine ⟨?_, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_⟩
      · change P (F 0)
        simpa only [F, tilt_zero] using hpu
      · change (C j).Clear (F 0)
        simpa only [F, tilt_zero] using hc j hj
    obtain ⟨A, ⟨hpa, hold⟩, ha, hi⟩ :=
      LensOrbitAvoid40.perturb hd u (C i).g₀ (C i).g₁ (C i).β₀ (C i).β₁ hu
        (C i).hg₀ (C i).hg₁ (C i).hb₀ (C i).hb₁ (C i).K (C i).h0 (C i).h1 W hW hw
    refine ⟨F A, ha, hpa, ?_, ?_⟩
    · intro x hx
      exact (tilt_off u _ _ A x (hx i).1 (hx i).2).trans (hfix x hx)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact Set.mem_iInter.mp (Set.mem_iInter.mp hold j) hj

/-- Preserve a fixed strict error budget on any compact set in the ambient space. -/
theorem perturb_relative [Finite ι] (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ V)
    (h : E → V) (hh : ContDiff ℝ 1 h) (C : ι → Chart U E)
    (B : Set E) (hB : IsCompact B) (ε : ℝ) (he : 0 < ε) :
    ∃ h' : E → V, ContDiff ℝ 1 h' ∧ (∀ x ∈ B, dist (h' x) (h x) < ε) ∧
      (∀ x, (∀ i, (C i).β₀ x = 0 ∧ (C i).β₁ x = 0) → h' x = h x) ∧
      ∀ i, ∀ x ∈ (C i).K, h' ((C i).g₀ x) ≠ 0 ∨ h' ((C i).g₁ x) ≠ 0 := by
  refine perturb_open hd h hh C (fun u => ∀ x ∈ B, dist (u x) (h x) < ε)
    (fun x _ => by rwa [dist_self]) ?_
  intro i u hu _
  have hj := joint hu.continuous (C i).hb₀.continuous (C i).hb₁.continuous
  exact open_all hB (fun A x => dist (tilt u (C i).β₀ (C i).β₁ A x) (h x) < ε)
    (isOpen_lt (hj.dist (hh.continuous.comp continuous_snd)) continuous_const)

theorem perturb [Finite ι] (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ V)
    (h : E → V) (hh : ContDiff ℝ 1 h) (C : ι → Chart U E)
    (B : Set E) (hB : IsCompact B) (ε : ℝ) (he : 0 < ε) :
    ∃ h' : E → V, ContDiff ℝ 1 h' ∧ (∀ x ∈ B, dist (h' x) (h x) < ε) ∧
      ∀ i, ∀ x ∈ (C i).K, h' ((C i).g₀ x) ≠ 0 ∨ h' ((C i).g₁ x) ≠ 0 := by
  obtain ⟨h', hu, hclose, _, hc⟩ := perturb_relative hd h hh C B hB ε he
  exact ⟨h', hu, hclose, hc⟩

#print axioms perturb_open
#print axioms perturb_relative
#print axioms perturb

end GrossCrossings.Directional.LensOrbitBatch40
