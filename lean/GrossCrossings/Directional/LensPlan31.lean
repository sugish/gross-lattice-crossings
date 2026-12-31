import GrossCrossings.Directional.LensCharts31
import GrossCrossings.Directional.LensFrame31
import GrossCrossings.Directional.LensGluing30
import GrossCrossings.Directional.LensSegment30
import GrossCrossings.Directional.LensTC30
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Planners for arbitrary odd cyclic actions

A nonzero difference-equivariant map with a prescribed value at antipodes
gives two planning domains per complex coordinate. The source and target
dimensions can differ. No estimate for diagonal TC is used.
-/
noncomputable section
namespace GrossCrossings.Directional.LensPlan31
open LensSphere31 LensTC30
open LensCharts31 (U)
open Topology
variable {p n k : ℕ} [NeZero p]

abbrev q {p : ℕ} [NeZero p] {n : ℕ} : S n → L p n := Quotient.mk _
abbrev pair {p : ℕ} [NeZero p] {n : ℕ} : S n × S n → L p n × L p n := Prod.map q q

theorem rotate (a : C p) (x : S n) : q (p := p) (a • x) = q x :=
  Quotient.sound ⟨a,rfl⟩

abbrev Index (k : ℕ) := Fin k × Fin 2

theorem plan (ho : Odd p) (w : C p) (hw : w ≠ 1)
    (B : S n × S n → Fin k → ℂ) (hB : Continuous B) (hn : ∀ z, B z ≠ 0)
    (hact : ∀ (a b : C p) x y i, B (a • x,b • y) i =
      ((a⁻¹*b).val : ℂ) * B (x,y) i)
    (hanti : ∀ x i, B (x,-x) i = if i.val = 0 then (w.val : ℂ) else 0) :
    Cover (L p n) (k*2) := by
  let W (i : Index k) : Set (S n × S n) := {z | B z i.1 ∈ U p i.2}
  have hopen (i : Index k) : IsOpen (W i) :=
    (LensCharts31.isOpen_U p i.2).preimage ((continuous_apply i.1).comp hB)
  have avoid (i : Index k) (z : S n × S n) (hz : z ∈ W i) :
      (z.1 : E n) ≠ -(z.2 : E n) := by
    rintro h
    have hy : z.2 = -z.1 := by
      apply Subtype.ext
      change (z.2 : E n) = -(z.1 : E n)
      rw [h, neg_neg]
    change B (z.1,z.2) i.1 ∈ U p i.2 at hz
    rw [hy, hanti] at hz
    split at hz
    · exact hw (LensCharts31.root i.2 w hz)
    · exact LensCharts31.zero_notMem p i.2 hz
  have hq := (covering p n).isOpenQuotientMap
  have coverage (z : L p n × L p n) : ∃ i, z ∈ pair '' W i := by
    obtain ⟨x,hx⟩ := (covering p n).surjective z.1
    obtain ⟨y,hy⟩ := (covering p n).surjective z.2
    obtain ⟨r,hr⟩ := Function.ne_iff.mp (hn (x,y))
    obtain ⟨j,c,hc⟩ := LensCharts31.cover ho (B (x,y) r) hr
    refine ⟨(r,j),(x,c • y), ?_, Prod.ext hx ((rotate c y).trans hy)⟩
    change B (x,c • y) r ∈ U p j
    have h := hact 1 c x y r
    rw [one_smul, inv_one, one_mul] at h
    rw [h]
    exact hc
  let pair := pair (p := p) (n := n)
  let q := q (p := p) (n := n)
  have plan (i : Index k) : Planner (pair '' W i) := by
    obtain ⟨H,hH,h₀,h₁,he⟩ := LensSegment.exists_segment (E n)
    have hcont : ContinuousOn (q ∘ H) {z | z.1 ∈ W i} :=
      hq.continuous.comp_continuousOn (hH.mono (fun z hz h =>
        avoid i z.1 hz h))
    have hinv : ∀ x ∈ W i, ∀ y ∈ W i, pair x = pair y →
        ∀ t, (q ∘ H) (x,t) = (q ∘ H) (y,t) := by
      rintro ⟨x,y⟩ hu ⟨x',y'⟩ hv h t
      obtain ⟨a,ha⟩ := Quotient.exact (show q x' = q x from congrArg Prod.fst h.symm)
      obtain ⟨b,hb⟩ := Quotient.exact (show q y' = q y from congrArg Prod.snd h.symm)
      change a • x = x' at ha
      change b • y = y' at hb
      subst x' y'
      change B (a • x,b • y) i.1 ∈ U p i.2 at hv
      change B (x,y) i.1 ∈ U p i.2 at hu
      rw [hact] at hv
      have hab := inv_mul_eq_one.mp (LensCharts31.unique i.2 (B (x,y) i.1) hu _ hv)
      subst b
      have hseg : H ((a • x,a • y),t) = a • H ((x,y),t) :=
        Subtype.ext (he (scalarIso a) x y t)
      exact ((congrArg q hseg).trans (rotate _ _)).symm
    obtain ⟨F,hF,hs⟩ := LensGluing30.glue pair (hq.prodMap hq) _ (hopen i) _
      hcont hinv
    refine ⟨F,hF,?_,?_⟩
    · rintro ⟨_,⟨x,y⟩,hm,rfl⟩
      exact (hs _ (x,y) hm rfl).trans (congrArg q (h₀ x y))
    · rintro ⟨_,⟨x,y⟩,hm,rfl⟩
      exact (hs _ (x,y) hm rfl).trans (congrArg q (h₁ x y))
  let e : Index k ≃ Fin (k*2) := finProdFinEquiv
  refine ⟨fun k => pair '' W (e.symm k),
    fun k => (hq.prodMap hq).isOpenMap _ (hopen _), fun k => plan _, fun z => ?_⟩
  obtain ⟨i,hi⟩ := coverage z
  refine ⟨e i, ?_⟩
  change z ∈ pair '' W (e.symm (e i))
  rw [e.symm_apply_apply]
  exact hi


/-- The same frame on a larger sphere gives paths on every smaller sphere. -/
theorem from_frame {m : ℕ} (ho : Odd p) (w : C p) (hw : w ≠ 1)
    (ρ : S m → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (hρ : Continuous (fun z : S m × (Fin k → ℂ) => ρ z.1 z.2))
    (hi : Continuous (fun z : S m × (Fin k → ℂ) => (ρ z.1).symm z.2))
    (he : ∀ (a : C p) x v, ρ (a • x) v = (a.val : ℂ) • ρ x v)
    (hk : 0 < k) (hle : n ≤ m) :
    tc (L p n) ≤ (↑(2*k-1) : ℕ∞) := by
  obtain ⟨B,hB,hn,hact,hanti⟩ := LensFrame31.exists_tag ρ hρ hi he hk w
  apply tc_le_iff.mpr
  rw [show 2*k-1+1 = k*2 by omega]
  refine plan ho w hw (B ∘ Prod.map (pad hle) (pad hle))
    (hB.comp ((continuous_pad hle).prodMap (continuous_pad hle))) (fun _ => hn _) ?_ ?_
  · intro a b x y i
    simp only [Function.comp_apply, Prod.map_apply, pad_smul, hact]
  · intro x i
    simp only [Function.comp_apply, Prod.map_apply, pad_neg, hanti]

#print axioms from_frame
end GrossCrossings.Directional.LensPlan31
