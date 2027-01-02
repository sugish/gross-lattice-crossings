import GrossCrossings.Directional.LensPrimary46Piece
import GrossCrossings.Directional.LensCriterion45

/-! # The two pure layers of the primary splitting

The projected radius is positive at every zero of the corresponding
whole list. There the local horizontal formula is the one of the
single-factor chart, even if the chart is not a unitary frame.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensJoinDim41 LensProductDomain43 LensFactorLift42 LensFactor45
open LensLiftSteps44 LensRestrictClass44 LensPowerSteps43 LensRay46Frame

variable {p N n m c : ℕ} [NeZero p] [Fintype (C p)]

set_option maxHeartbeats 600000 in
private theorem pure_at (a : ListData p N n true) (b : ListData p N n false)
    (hn : 0 < n) (hk : 2*n < m) (hN : 1 < N) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (LensJoinBand41.bandAct p N n c) n)
    {z : Primary p N n} (hz : IsProduct a b z) (side : Bool)
    (d : ListData p N n side) (I : Finset (Fin n))
    (hi : ∀ (x : B p N (2*n)) i, select a b I x i i =
      d.val (pr side (incl hk.le x)).val i) :
    ∃ f : X p N m → E n × ℝ, ∃ hf : Good (2*n) f,
      Piece a b z I (restrict hk.le
        (pull side f (weaken (show 2*n-2 < 2*n by omega) hf))) := by
  let u (x : X p N m) : E n := WithLp.toLp 2 (d.val x.val)
  have hu : Continuous u := (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    (d.cont.comp continuous_subtype_val)
  have he (g : C p) (x : X p N m) :
      u (translate g x) = ((χ side g).val : ℂ) • u x := by
    apply PiLp.ext
    intro i
    exact d.equiv g x.val i
  have hl (x : X p N m) (hx : dim x.val.val < 2*n) : u x ≠ 0 := by
    intro hz'
    have hb := d.bound Finset.univ x.val (fun i _ =>
      congrArg (fun v : E n => v i) hz')
    rw [Finset.card_univ, Fintype.card_fin] at hb
    exact hx.not_ge hb
  obtain ⟨U⟩ := coordinates hN hm hF side
  let j : B p N (2*n) → X p N m := pr side ∘ incl hk.le
  have hj : Continuous j := (continuous_pr side).comp (continuous_incl hk.le)
  have hu' (x : B p N (2*n)) : u (j x) =
      WithLp.toLp 2 (fun i => select a b I x i (id i)) := by
    apply PiLp.ext
    exact fun i => (hi x i).symm
  have hzero (x : B p N (2*n)) : u (j x) = 0 ↔
      (fun i => select a b I x i (id i)) = 0 := by
    rw [hu']
    exact ⟨fun h => congrArg WithLp.ofLp h, fun h => by rw [h]; rfl⟩
  have hg := good U u hn hu he hl
  let r := restrict hk.le (pull side (term U u) (weaken (show 2*n-2 < 2*n by omega) hg))
  have hr₀ : r.val = term U u ∘ j := rfl
  refine ⟨term U u, hg,
    piece_of_horizontal a b hz (A := I) Function.bijective_id (fun _ => Iff.rfl) ?_ ?_⟩
  · intro x
    exact (term_north U u hn hl (j x)).trans (hzero x)
  · intro x hx
    have hv : 2*n ≤ dim (j x).val.val :=
      le_of_not_gt (fun ht => hl (j x) ht ((hzero x).mpr hx))
    have hx' : j x ∉ A (2*n-2) := by
      change ¬ dim (j x).val.val ≤ 2*n-2
      omega
    have hr : 0 < radius (2*n) (j x).val :=
      lt_of_le_of_ne (radius_nonneg _ _) fun h => hv.not_gt ((radius_zero _ _).mp h.symm)
    exact Horizontal.of_paste (f := r) (j := j) (v := u) (U := U.T) (ρ := fun y => radius (2*n) y.val)
      (.of_eq hr₀) hj (closed_A _) hx' U.cont
      ((continuous_radius _).comp continuous_subtype_val) hr (Filter.Eventually.of_forall hu')

/-- Full and empty selections give the two restricted pullbacks. -/
theorem pure (p N n m c : ℕ) [NeZero p] [Fintype (C p)]
    (a : ListData p N n true) (b : ListData p N n false)
    (hn : 0 < n) (hk : 2*n < m) (hN : 1 < N) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (LensJoinBand41.bandAct p N n c) n)
    {z : Primary p N n} (hz : IsProduct a b z) :
    ∃ f g : X p N m → E n × ℝ, ∃ hf : Good (2*n) f, ∃ hg : Good (2*n) g,
      Piece a b z Finset.univ
        (restrict hk.le (pull true f (weaken (show 2*n-2 < 2*n by omega) hf))) ∧
      Piece a b z ∅ (restrict hk.le (pull false g (weaken (show 2*n-2 < 2*n by omega) hg))) := by
  obtain ⟨f,hf,h₁⟩ := pure_at a b hn hk hN hm hF hz true a Finset.univ
    (fun _ i => if_pos (Finset.mem_univ i))
  obtain ⟨g,hg,h₂⟩ := pure_at a b hn hk hN hm hF hz false b ∅
    (fun _ i => if_neg (Finset.notMem_empty i))
  exact ⟨f,g,hf,hg,h₁,h₂⟩

#print axioms pure

end GrossCrossings.Directional.LensPrimary46
