import GrossCrossings.Directional.LensPowerSteps43
import GrossCrossings.Directional.LensBinary44

/-! # Pulling single-factor transfer steps to the product skeleton

Projection to either coordinate preserves the relative south condition.
The terminal copies in a transfer step remain separated after pullback,
and their pointwise fold represents the pullback of the next map.
-/

noncomputable section
namespace GrossCrossings.Directional.LensLiftSteps44

open LensSphere31 LensJoinDim41 LensNormalize39 LensFactorLift42
open LensPowerSteps43 LensProductDomain43 LensBased44 LensBinary44

variable {p N m n s k : ℕ} [Fintype (C p)]

/-- Use the first coordinate for true and the second for false. -/
def pr (side : Bool) (x : B p N m) : X p N m :=
  match side with
  | true => ⟨x.val.1, (Nat.le_add_right _ _).trans x.property⟩
  | false => ⟨x.val.2, (Nat.le_add_left _ _).trans x.property⟩

theorem continuous_pr (side : Bool) :
    Continuous (pr (p := p) (N := N) (m := m) side) := by
  cases side
  · exact continuous_subtype_val.snd.subtype_mk _
  · exact continuous_subtype_val.fst.subtype_mk _

theorem dim_pr_le (side : Bool) (x : B p N m) :
    dim (pr side x).val.val ≤ dim x.val.1.val + dim x.val.2.val := by
  cases side
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

variable {f g : X p N m → E n × ℝ}

theorem weaken (hs : s < k) (hf : Good k f) : Good (s+1) f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun x hx => hf.2.2.2 x (hx.trans_le hs)⟩

def pull (side : Bool) (f : X p N m → E n × ℝ) (hf : Good (s+1) f) :
    Rep p N m n s where
  val x := f (pr side x)
  cont := hf.1.comp (continuous_pr side)
  unit x := hf.2.1 _
  left a x := by
    cases side
    · rfl
    · exact hf.2.2.1 a (pr true x)
  rightInv a x := by
    cases side
    · exact hf.2.2.1 a (pr false x)
    · rfl
  low x hx := hf.2.2.2 _ (Nat.lt_succ_of_le ((dim_pr_le side x).trans hx))

theorem pull_low (side : Bool) (hs : s < k) (hf : Good k f) (x : B p N m)
    (hx : dim (pr side x).val.val < k) :
    (pull side f (weaken hs hf)).val x = (0,-1) :=
  hf.2.2.2 _ hx

private theorem slice_good (H : X p N m × unitInterval → E n × ℝ)
    (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hi : ∀ (a : C p) x t, H (translate a x,t) = H (x,t))
    (hs : ∀ x : X p N m, dim x.val.val ≤ s → ∀ t, H (x,t) = (0,-1))
    (t : unitInterval) : Good (s+1) (fun x => H (x,t)) :=
  ⟨hc.comp (continuous_id.prodMk continuous_const), fun x => hu (x,t),
    fun a x => hi a x t, fun x hx => hs x (Nat.le_of_lt_succ hx) t⟩

theorem pull_path (side : Bool) (hf : Good (s+1) f) (hg : Good (s+1) g)
    (H : X p N m × unitInterval → E n × ℝ) (hc : Continuous H)
    (hu : ∀ z, normSq (H z) = 1)
    (hi : ∀ (a : C p) x t, H (translate a x,t) = H (x,t))
    (h0 : ∀ x, H (x,0) = f x) (h1 : ∀ x, H (x,1) = g x)
    (hs : ∀ x : X p N m, dim x.val.val ≤ s → ∀ t, H (x,t) = (0,-1)) :
    Rel (pull side f hf) (pull side g hg) := by
  refine ⟨fun z => H (pr side z.1,z.2),
    hc.comp (((continuous_pr side).comp continuous_fst).prodMk continuous_snd),
    fun z => hu (pr side z.1,z.2), ?_, ?_, fun x => h0 (pr side x),
    fun x => h1 (pr side x), fun x hx => hs _ ((dim_pr_le side x).trans hx)⟩
  · intro a x t
    cases side
    · rfl
    · exact hi a (pr true x) t
  · intro a x t
    cases side
    · exact hi a (pr false x) t
    · rfl

/-- The same coordinate is used for every copy, the fold and both paths. -/
theorem pull_step (side : Bool) (hf : Good (s+1) f) (h : Step s f g) :
    ∃ hg : Good (s+1) g, ∃ F : C p → Rep p N m n s,
      (∀ i, Rel (pull side f hf) (F i)) ∧
      (∀ i j, i ≠ j → Apart (F i) (F j)) ∧
      ∃ u : Rep p N m n s, (∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) ∧
        Rel u (pull side g hg) := by
  obtain ⟨T, tc, tu, ti, t0, ts, ta, L, lc, lu, li, l0, l1, ls⟩ := h
  have hg : Good (s+1) g := by
    have he := slice_good L lc lu li ls 1
    rwa [show (fun x => L (x,1)) = g from funext l1] at he
  let F (i : C p) := pull side (fun x => T i (x,1))
    (slice_good (T i) (tc i) (tu i) (ti i) (ts i) 1)
  let u := pull side (fun x => L (x,0)) (slice_good L lc lu li ls 0)
  refine ⟨hg, F, ?_, fun i j hij x => ta (pr side x) i j hij, u,
    fun x => l0 (pr side x), ?_⟩
  · intro i
    exact pull_path side hf (slice_good (T i) (tc i) (tu i) (ti i) (ts i) 1)
      (T i) (tc i) (tu i) (ti i) (t0 i) (fun _ => rfl) (ts i)
  · exact pull_path side (slice_good L lc lu li ls 0) hg L lc lu li (fun _ => rfl) l1 ls

#print axioms weaken
#print axioms pull
#print axioms pull_low
#print axioms pull_path
#print axioms pull_step

end GrossCrossings.Directional.LensLiftSteps44
