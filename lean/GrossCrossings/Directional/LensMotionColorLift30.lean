import GrossCrossings.Directional.LensActions30
import GrossCrossings.Directional.LensMotionLabel30
import GrossCrossings.Directional.LensTC30
import GrossCrossings.Directional.LensColors30

/-!
# Pulling back the coloring obstruction along an equivariant map

Pull the endpoint labels of the planners on the target lens space back
to pairs of points on the three-sphere. The source of the coloring
obstruction stays fixed. No retraction of the target is needed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensMotionColorLift30

open LensSphere30 LensActions30
open LensCubeRoot30 (w label label_w_mul label_inv_w_mul)

private abbrev q (n : ℕ) : S n → L n := Quotient.mk (MulAction.orbitRel C (S n))

private abbrev proj {n : ℕ} (f : S 2 → S n) (x : X) : L n × L n :=
  (q n (f x.1), q n (f x.2))

private theorem planner_label {n : ℕ} (f : S 2 → S n) (hf : Continuous f)
    (he : ∀ (c : C) x, f (c • x) = c • f x)
    {U : Set (L n × L n)} (h : LensTC30.Planner U) :
    ∃ v : {x : X // proj f x ∈ U} → ZMod 3, IsLocallyConstant v ∧
      (∀ x (hx : proj f x ∈ U) (hgx : proj f (G x) ∈ U),
        v ⟨G x, hgx⟩ = v ⟨x, hx⟩ + 1) ∧
      (∀ x (hx : proj f x ∈ U) (hhx : proj f (H x) ∈ U),
        v ⟨H x, hhx⟩ = v ⟨x, hx⟩ - 1) := by
  obtain ⟨P, hP, h0, h1⟩ := h
  obtain ⟨l, hl, spec⟩ := LensMotionLabel30.exists_motion_label (covering n) P hP h0 h1
  let liftPair : {x : X // proj f x ∈ U} → {z : S n × S n // (q n z.1, q n z.2) ∈ U} :=
    fun x => ⟨(f x.1.1, f x.1.2), x.2⟩
  have ht : Continuous liftPair :=
    ((hf.comp continuous_subtype_val.fst).prodMk
      (hf.comp continuous_subtype_val.snd)).subtype_mk _
  refine ⟨fun z => -label (l (liftPair z)),
    (hl.comp_continuous ht).comp (fun c => -label c), ?_, ?_⟩
  · intro x hx hgx
    have h' := spec w 1 (f x.1) (f x.2) hx (by rw [one_smul, ← he]; exact hgx)
    simp only [one_smul, mul_one, ← he] at h'
    have hg : l (liftPair ⟨G x, hgx⟩) = w⁻¹ * l (liftPair ⟨x, hx⟩) := h'
    change -label (l (liftPair ⟨G x, hgx⟩)) = -label (l (liftPair ⟨x, hx⟩)) + 1
    rw [hg, label_inv_w_mul, neg_sub, sub_eq_add_neg, add_comm]
  · intro x hx hhx
    have h' := spec 1 w (f x.1) (f x.2) hx (by rw [one_smul, ← he]; exact hhx)
    simp only [one_smul, inv_one, one_mul, ← he] at h'
    have hh : l (liftPair ⟨H x, hhx⟩) = w * l (liftPair ⟨x, hx⟩) := h'
    change -label (l (liftPair ⟨H x, hhx⟩)) = -label (l (liftPair ⟨x, hx⟩)) - 1
    rw [hh, label_w_mul, neg_add, sub_eq_add_neg]

theorem from_cover_lift {n : ℕ} (f : S 2 → S n) (hf : Continuous f)
    (he : ∀ (c : C) x, f (c • x) = c • f x) (h : LensTC30.Cover (L n) 5) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (color : X → Fin 5) (val : X → ZMod 3),
      (∀ x, color (G x) = color x ∧ color (H x) = color x ∧
        val (G x) = val x + 1 ∧ val (H x) = val x - 1) ∧
      (∀ x y, dist x y < ε → color x = color y → val x = val y) := by
  obtain ⟨U, ho, hp, hc⟩ := h
  choose v hv vg vh using fun i => planner_label f hf he (hp i)
  have orbit (x : S 2) : q n (f (g x)) = q n (f x) := by
    rw [g, he]
    exact (covering n).map_smul w
  have hg : proj f ∘ G = proj f := funext fun x => Prod.ext (orbit x.1) rfl
  have hh : proj f ∘ H = proj f := funext fun x => Prod.ext rfl (orbit x.2)
  have hq : Continuous (q n ∘ f) := (covering n).continuous.comp hf
  have hproj : Continuous (proj f) := (hq.comp continuous_fst).prodMk (hq.comp continuous_snd)
  exact LensColors.exists_colors G H (proj f) hg hh hproj U ho hc v
    (fun i x => (hv i).eventually_eq x) vg vh

/-- The original obstruction follows by taking the identity map. -/
theorem from_cover (h : LensTC30.Cover (L 2) 5) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (color : X → Fin 5) (val : X → ZMod 3),
      (∀ x, color (G x) = color x ∧ color (H x) = color x ∧
        val (G x) = val x + 1 ∧ val (H x) = val x - 1) ∧
      (∀ x y, dist x y < ε → color x = color y → val x = val y) :=
  from_cover_lift id continuous_id (fun _ _ => rfl) h

#print axioms from_cover_lift
#print axioms from_cover

end GrossCrossings.Directional.LensMotionColorLift30
