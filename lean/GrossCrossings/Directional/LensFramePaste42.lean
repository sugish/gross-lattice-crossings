import GrossCrossings.Directional.LensNormalize39

/-! # Extending frame evaluation across a closed south-pole locus

On the complement of the closed set we use joint continuity of evaluation.
At each point of the set the complex component tends to zero by preservation
of its norm, even if the family of frames itself has no limit there.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFramePaste42

open LensSphere31 LensNormalize39

variable {X : Type} {n : ℕ} {A : Set X}

def paste (f : X → E n × ℝ) (U : ↥(Aᶜ : Set X) → E n → E n) (x : X) : E n × ℝ := by
  classical
  exact if h : x ∈ A then (0,-1) else (U ⟨x,h⟩ (f x).1, (f x).2)

variable (f : X → E n × ℝ) (U : ↥(Aᶜ : Set X) → E n → E n)
    (hA : ∀ x ∈ A, f x = (0,-1)) (hn : ∀ x v, ‖U x v‖ = ‖v‖)

theorem paste_of_mem {x : X} (hx : x ∈ A) : paste f U x = (0,-1) := by
  simp [paste, hx]

theorem paste_of_notMem {x : X} (hx : x ∉ A) :
    paste f U x = (U ⟨x,hx⟩ (f x).1, (f x).2) := by
  simp [paste, hx]

include hA in
theorem snd_paste (x : X) : (paste f U x).2 = (f x).2 := by
  by_cases hx : x ∈ A
  · rw [paste_of_mem f U hx, hA x hx]
  · rw [paste_of_notMem f U hx]

include hA hn in
theorem norm_fst_paste (x : X) : ‖(paste f U x).1‖ = ‖(f x).1‖ := by
  by_cases hx : x ∈ A
  · rw [paste_of_mem f U hx, hA x hx]
  · rw [paste_of_notMem f U hx]
    exact hn _ _

include hA hn in
theorem normSq_paste (x : X) : normSq (paste f U x) = normSq (f x) := by
  rw [normSq, normSq, norm_fst_paste f U hA hn, snd_paste f U hA]

include hA hn in
theorem south_iff (x : X) : paste f U x = (0,-1) ↔ f x = (0,-1) := by
  have hv : (paste f U x).1 = 0 ↔ (f x).1 = 0 := by
    rw [← norm_eq_zero, norm_fst_paste f U hA hn, norm_eq_zero]
  rw [Prod.ext_iff, Prod.ext_iff, snd_paste f U hA]
  exact and_congr_left' hv

variable [TopologicalSpace X]

include hA hn in
theorem continuous_paste (hc : IsClosed A) (hf : Continuous f)
    (hU : Continuous (Function.uncurry U)) : Continuous (paste f U) := by
  have hout : ContinuousOn (paste f U) Aᶜ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun x : ↥(Aᶜ : Set X) => f x.val) :=
      hf.comp continuous_subtype_val
    exact ((hU.comp (continuous_id.prodMk h.fst)).prodMk h.snd).congr
      (fun x => (paste_of_notMem f U x.property).symm)
  have hsnd : Continuous (fun x => (paste f U x).2) := by
    simp only [snd_paste f U hA]
    exact hf.snd
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ A
  · have hfst : ContinuousAt (fun y => (paste f U y).1) x := by
      rw [ContinuousAt, paste_of_mem f U hx]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_fst_paste f U hA hn]
      have h := hf.fst.norm.continuousAt (x := x)
      simpa only [ContinuousAt, hA x hx, norm_zero] using h
    exact hfst.prodMk hsnd.continuousAt
  · exact hout.continuousAt (hc.isOpen_compl.mem_nhds hx)

#print axioms continuous_paste
#print axioms normSq_paste
#print axioms south_iff

end GrossCrossings.Directional.LensFramePaste42
