import GrossCrossings.Directional.LensRival43
import GrossCrossings.Directional.LensClockPaste43

/-! # A strong relative version of separation
Only the other members of the same orbit contribute to the clock.
All points on an initially sparse orbit are fixed for the whole deformation.
No regularity or closedness is required of the prescribed subset. -/

noncomputable section
namespace GrossCrossings.Directional.LensRetime43

open scoped Classical
open LensSphere31 LensNormalize39 LensOrbitFold40 LensRival43

variable {n : ℕ} {X : Type*} (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (F : X × unitInterval → E n × ℝ)

/-- All competing points, indexed by group elements rather than distinct images. -/
def rivals (z : X × unitInterval) : ℝ :=
  ∑ g : {g : G // g ≠ 1}, weight (F (g.val • z.1,z.2))

def atTime (z : X × unitInterval) : unitInterval :=
  tick (weight (F z)) (rivals G F z)

theorem le_rivals (x : X) (t : unitInterval) (i j : G) (h : i ≠ j) :
    weight (F (j • x,t)) ≤ rivals G F (i • x,t) := by
  classical
  let g : {g : G // g ≠ 1} := ⟨j * i⁻¹, fun he => h (mul_inv_eq_one.mp he).symm⟩
  have he : g.val • (i • x) = j • x := by
    change (j * i⁻¹) • (i • x) = j • x
    rw [mul_smul, inv_smul_smul]
  rw [← he]
  exact Finset.single_le_sum (f := fun b : {g : G // g ≠ 1} =>
    weight (F (b.val • (i • x),t))) (fun b _ => weight_nonneg _) (Finset.mem_univ g)

def Alone (z : X × unitInterval) : Prop :=
  ∀ g : G, g ≠ 1 → F (g • z.1,z.2) = (0,-1)

theorem zero_of_alone (z) (ha : Alone G F z) : atTime G F z = 0 := by
  have he : rivals G F z = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    rw [ha g.val g.property, weight_south]
  rw [atTime, he, tick_zero]

def adjust (H : (X × unitInterval) × unitInterval → E n × ℝ)
    (z : (X × unitInterval) × unitInterval) : E n × ℝ :=
  H (z.1, z.2 * atTime G F z.1)

variable [TopologicalSpace X] [ContinuousConstSMul G X]

theorem continuous_rivals (hf : Continuous F) : Continuous (rivals G F) :=
  continuous_finsetSum _ fun g _ =>
    continuous_weight.comp (hf.comp ((continuous_fst.const_smul g.val).prodMk continuous_snd))

theorem relative (hf : Continuous F) (hu : ∀ z, normSq (F z) = 1)
    (H : (X × unitInterval) × unitInterval → E n × ℝ)
    (hh : Continuous H) (hv : ∀ z, normSq (H z) = 1)
    (h₀ : ∀ z, H (z,0) = F z) (he : ∀ z, F z = (0,-1) → ∀ t, H (z,t) = (0,-1))
    (hl : ∀ z, (F z).2 ≤ 0 → H (z,1) = (0,-1))
    (hs : ∀ t, Sparse G (fun x => H ((x,t),1))) :
    Continuous (adjust G F H) ∧ (∀ z, normSq (adjust G F H z) = 1) ∧
    (∀ z, adjust G F H (z,0) = F z) ∧
    (∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, adjust G F H (z,u) = F z) ∧
    ∀ t, Sparse G (fun x => adjust G F H ((x,t),1)) := by
  refine ⟨?_, fun _ => hv _, ?_, ?_, ?_⟩
  · apply LensClockPaste43.continuous_eval
      (fun z : ((X × unitInterval) × unitInterval) × unitInterval => H (z.1.1,z.2))
      (fun z => z.2 * atTime G F z.1)
      (hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    intro z
    by_cases hz : F z.1 = (0,-1)
    · exact .inr (fun t => (he z.1 hz t).trans (he z.1 hz 0).symm)
    · have hc : ContinuousAt (atTime G F) z.1 :=
        tick_at (continuous_weight.comp hf) (continuous_rivals G F hf) (weight_pos (hu z.1) hz)
      exact .inl (continuous_snd.continuousAt.mul (hc.comp continuous_fst.continuousAt))
  · intro z
    simp only [adjust, zero_mul, h₀]
  · intro z hz u
    rcases hz with hz | hz
    · exact (he z hz _).trans hz.symm
    · simp only [adjust, zero_of_alone G F z hz, mul_zero, h₀]
  · intro t x i j hij
    simp only [adjust, one_mul]
    exact duel (F (i • x,t)) (F (j • x,t)) (rivals G F (i • x,t)) (rivals G F (j • x,t))
      (fun u => H ((i • x,t),u)) (fun u => H ((j • x,t),u))
      (hu _) (hu _) (le_rivals G F x t i j hij) (le_rivals G F x t j i hij.symm)
      (he _) (he _) (hl _) (hl _) (hs t x i j hij)

#print axioms relative
end GrossCrossings.Directional.LensRetime43
