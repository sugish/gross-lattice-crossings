import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith

/-! # Joining three homotopies with the last traversed backwards -/

namespace GrossCrossings.Directional.LensStitch43

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Each entire time slice of a concatenation comes from one of its two pieces. -/
private theorem slice {a b c : ContinuousMap X Y}
    (F : a.Homotopy b) (G : b.Homotopy c) (t : unitInterval) :
    ∃ s : unitInterval, (∀ x, F.trans G (t,x) = F (s,x)) ∨
      (∀ x, F.trans G (t,x) = G (s,x)) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · refine ⟨⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1]⟩, Or.inl ?_⟩
    exact fun x => (F.trans_apply G (t,x)).trans (dif_pos h)
  · refine ⟨⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.2]⟩, Or.inr ?_⟩
    exact fun x => (F.trans_apply G (t,x)).trans (dif_neg h)

/-- Follow `A`, then `B`, then `D` backwards. The choice of piece and its
time parameter are uniform over all points of the domain. -/
theorem stitch (A B D : X × unitInterval → Y)
    (ha : Continuous A) (hb : Continuous B) (hd : Continuous D)
    (h0 : ∀ x, A (x,1) = B (x,0)) (h1 : ∀ x, D (x,1) = B (x,1)) :
    ∃ H : X × unitInterval → Y, Continuous H ∧
      (∀ x, H (x,0) = A (x,0)) ∧ (∀ x, H (x,1) = D (x,0)) ∧
      ∀ t, ∃ s, (∀ x, H (x,t) = A (x,s)) ∨ (∀ x, H (x,t) = B (x,s)) ∨
        (∀ x, H (x,t) = D (x,s)) := by
  let a : ContinuousMap X Y :=
    ⟨fun x => A (x,0), ha.comp (continuous_id.prodMk continuous_const)⟩
  let b : ContinuousMap X Y :=
    ⟨fun x => B (x,0), hb.comp (continuous_id.prodMk continuous_const)⟩
  let c : ContinuousMap X Y :=
    ⟨fun x => B (x,1), hb.comp (continuous_id.prodMk continuous_const)⟩
  let d : ContinuousMap X Y :=
    ⟨fun x => D (x,0), hd.comp (continuous_id.prodMk continuous_const)⟩
  let F : a.Homotopy b :=
    ⟨⟨fun z => A (z.2,z.1), ha.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun _ => rfl, h0⟩
  let G : b.Homotopy c :=
    ⟨⟨fun z => B (z.2,z.1), hb.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun _ => rfl, fun _ => rfl⟩
  let K : d.Homotopy c :=
    ⟨⟨fun z => D (z.2,z.1), hd.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun _ => rfl, h1⟩
  let L := (F.trans G).trans K.symm
  refine ⟨fun z => L (z.2,z.1), L.continuous.comp (continuous_snd.prodMk continuous_fst),
    L.apply_zero, L.apply_one, ?_⟩
  intro t
  obtain ⟨u, hu | hu⟩ := slice (F.trans G) K.symm t
  · obtain ⟨s, hs | hs⟩ := slice F G u
    · exact ⟨s, Or.inl fun x => (hu x).trans (hs x)⟩
    · exact ⟨s, Or.inr (Or.inl fun x => (hu x).trans (hs x))⟩
  · exact ⟨unitInterval.symm u, Or.inr (Or.inr fun x =>
      (hu x).trans (K.symm_apply (u,x)))⟩

#print axioms stitch

end GrossCrossings.Directional.LensStitch43
