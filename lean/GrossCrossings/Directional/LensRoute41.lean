import GrossCrossings.Directional.LensAdjacent41

/-!
# Concatenation of paths permuting the outputs of the diagonal

For the product σ * τ we first run the route for τ, then run the route
for σ at the reindexed outputs. Subtracting the initial value of the
second path extends the concatenation continuously to arbitrary weights.
For valid weights this difference cancels at the join.
-/

noncomputable section

namespace GrossCrossings.Directional.LensRoute41

open LensWeightJoin41 LensJoinDim41 LensDiagonal41

variable {t N : ℕ} {G : Type} [Fintype G]

structure Route (N : ℕ) (G : Type) [Fintype G] (σ : Equiv.Perm (Fin t)) where
  F : (Fin N → G → ℝ) → unitInterval → Fin t → Fin N → G → ℝ
  cont : ∀ i, Continuous (fun z : (Fin N → G → ℝ) × unitInterval => F z.1 z.2 i)
  valid : ∀ w, Valid w → ∀ s i, Valid (F w s i)
  budget : ∀ w, Valid w → ∀ s, (∑ i, dim (F w s i)) ≤ dim w + 1
  equiv : ∀ (τ : Equiv.Perm G) w w', (∀ j g, w' j (τ g) = w j g) →
    ∀ s i j g, F w' s i j (τ g) = F w s i j g
  start : ∀ w, Valid w → ∀ i, F w 0 i = diag t w i
  stop : ∀ w, Valid w → ∀ i, F w 1 i = diag t w (σ i)

namespace Route

variable {σ τ : Equiv.Perm (Fin t)}

private def firstTime (s : unitInterval) : unitInterval :=
  ⟨min (2 * s.val) 1, le_min (by linarith [s.2.1]) zero_le_one, min_le_right _ _⟩

private def secondTime (s : unitInterval) : unitInterval :=
  ⟨max 0 (2 * s.val - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩

private theorem continuous_firstTime : Continuous firstTime :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _

private theorem continuous_secondTime : Continuous secondTime :=
  Continuous.subtype_mk (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

variable (A : Route N G σ) (B : Route N G τ)

private def concat (w : Fin N → G → ℝ) (s : unitInterval) (i : Fin t) : Fin N → G → ℝ :=
  B.F w (firstTime s) i - A.F w 0 (τ i) + A.F w (secondTime s) (τ i)

private theorem first_eq (w : Fin N → G → ℝ) (s : unitInterval) (hs : 2 * s.val ≤ 1)
    (i : Fin t) : concat A B w s i = B.F w (firstTime s) i := by
  have h : secondTime s = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr hs))
  rw [concat, h, sub_add_cancel]

private theorem second_eq (w : Fin N → G → ℝ) (hw : Valid w)
    (s : unitInterval) (hs : 1 ≤ 2 * s.val) (i : Fin t) :
    concat A B w s i = A.F w (secondTime s) (τ i) := by
  have h : firstTime s = 1 := Subtype.ext (min_eq_right hs)
  rw [concat, h, B.stop w hw, A.start w hw, sub_self, zero_add]

/-- Run B first, then run A with outputs reindexed by τ. -/
def mul : Route N G (σ * τ) where
  F := concat A B
  cont i := by
    exact (((B.cont i).comp (continuous_fst.prodMk (continuous_firstTime.comp continuous_snd))).sub
      ((A.cont (τ i)).comp (continuous_fst.prodMk (continuous_const (y := (0 : unitInterval)))))).add
        ((A.cont (τ i)).comp (continuous_fst.prodMk (continuous_secondTime.comp continuous_snd)))
  valid w hw s i := by
    rcases le_total (2 * s.val) 1 with hs | hs
    · rw [first_eq A B w s hs]
      exact B.valid w hw _ _
    · rw [second_eq A B w hw s hs]
      exact A.valid w hw _ _
  budget w hw s := by
    rcases le_total (2 * s.val) 1 with hs | hs
    · simp only [first_eq A B w s hs]
      exact B.budget w hw _
    · calc
        _ = ∑ j, dim (A.F w (secondTime s) j) :=
          Fintype.sum_equiv τ _ _ fun i => congrArg dim (second_eq A B w hw s hs i)
        _ ≤ dim w + 1 := A.budget w hw _
  equiv e w w' he s i j g := by
    simp only [concat, Pi.add_apply, Pi.sub_apply, B.equiv e w w' he, A.equiv e w w' he]
  start w hw i := by
    have h : firstTime 0 = 0 := by ext; simp [firstTime]
    rw [first_eq A B w 0 (by simp), h, B.start w hw]
  stop w hw i := by
    have h : secondTime 1 = 1 := by
      ext
      simp [secondTime]
      linarith
    rw [second_eq A B w hw 1 (by simp), h, A.stop w hw]
    rfl

#print axioms mul

end Route
end GrossCrossings.Directional.LensRoute41
