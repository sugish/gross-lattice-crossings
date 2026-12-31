import GrossCrossings.Directional.LensFaceBudget41
import GrossCrossings.Directional.LensJoinSwap41
import GrossCrossings.Directional.LensRouteAll41
import GrossCrossings.Directional.LensTwoRoute41

/-! # Permutation cylinders for the actual residual faces

The two clocks run consecutively. At every time at least one factor
is at an endpoint, so one extra dimension in total suffices.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFaceRoutes41

open LensSphere31 LensZero38 LensFaceBudget41 LensSpherical41 LensJoinModel41
open LensLocalPath40 LensJoinSwap41 LensTwoRoute41

variable {p q r t d w b : ℕ} [NeZero p] [Fintype (C p)] [DecidableEq (C p)] [Nontrivial (C p)]

theorem routes (ho : Odd p)
    (h : ∀ z : ↥(region q r),
      LensJoinDim41.dim (seed p z.val.1) + LensJoinDim41.dim (seed p z.val.2) ≤ t*d+w) :
    Routes (outputs p q r t ho) d w := by
  intro σ
  obtain ⟨A⟩ := LensRouteAll41.exists_route (q*2) (C p) σ
  refine ⟨fun i z => (A.F (seed p z.1.val.1) (left z.2) i,
    A.F (seed p z.1.val.2) (right z.2) i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hx : Continuous (fun z : ↥(region q r) × unitInterval => seed p z.1.val.1) :=
      (continuous_seed p ho).comp (continuous_subtype_val.comp continuous_fst).fst
    have hy : Continuous (fun z : ↥(region q r) × unitInterval => seed p z.1.val.2) :=
      (continuous_seed p ho).comp (continuous_subtype_val.comp continuous_fst).snd
    exact ((A.cont i).comp (hx.prodMk (continuous_left.comp continuous_snd))).prodMk
      ((A.cont i).comp (hy.prodMk (continuous_right.comp continuous_snd)))
  · exact fun i z s =>
      ⟨A.valid _ (valid_seed p ho z.val.1) (left s) i,
        A.valid _ (valid_seed p ho z.val.2) (right s) i⟩
  · intro a b z s i
    exact ⟨A.equiv (Equiv.mulLeft a) (seed p z.val.1) (seed p (a • z.val.1))
        (seed_smul p a z.val.1) (left s) i,
      A.equiv (Equiv.mulLeft b) (seed p z.val.2) (seed p (b • z.val.2))
        (seed_smul p b z.val.2) (right s) i⟩
  · intro z s
    exact (LensTwoRoute41.budget A (valid_seed p ho z.val.1) (valid_seed p ho z.val.2) s).trans
      (Nat.succ_le_succ (h z))
  · intro i z
    simp only [left_zero, right_zero]
    exact Prod.ext (A.start _ (valid_seed p ho z.val.1) i) (A.start _ (valid_seed p ho z.val.2) i)
  · intro i z
    simp only [left_one, right_one]
    exact Prod.ext (A.stop _ (valid_seed p ho z.val.1) i) (A.stop _ (valid_seed p ho z.val.2) i)

theorem permutable (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let P := p^b
    let q := p^(2*c+b)
    Routes (outputs p q (P-c) (2*p^(2*c)-1) ho) (2*P) (2*c-2) :=
  routes ho (initial hp ho hb)

#print axioms routes
#print axioms permutable
end GrossCrossings.Directional.LensFaceRoutes41
