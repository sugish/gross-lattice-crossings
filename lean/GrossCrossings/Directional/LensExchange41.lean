import GrossCrossings.Directional.LensJoinCut41

/-!
# Exchange of two adjacent equal slices

The middle slice moves from left to right. Its complement in the pair
is normalized as a single slice of the same length, including at the
endpoints where one of its two pieces has zero length.
-/

noncomputable section

namespace GrossCrossings.Directional.LensExchange41

open LensIntervals41 LensWeightJoin41 LensJoinCut41

variable {N : ℕ} {G : Type*} [Fintype G]

def mid (a δ : ℝ) (s : unitInterval) : ℝ := a + (s : ℝ) * δ

def middle (w : Fin N → G → ℝ) (a δ : ℝ) (s : unitInterval) : Fin N → G → ℝ :=
  cut w (mid a δ s) (mid a δ s + δ)

def outer (w : Fin N → G → ℝ) (a δ : ℝ) (s : unitInterval) (i : Fin N) (g : G) : ℝ :=
  (piece w a (mid a δ s) i g + piece w (mid a δ s + δ) (a + 2 * δ) i g) / δ

variable {w w' : Fin N → G → ℝ} {a δ : ℝ} {s : unitInterval} {i : Fin N} {g : G}

theorem le_mid (a : ℝ) (hd : 0 < δ) (s : unitInterval) : a ≤ mid a δ s :=
  le_add_of_nonneg_right (mul_nonneg s.2.1 hd.le)

theorem mid_le (a : ℝ) (hd : 0 < δ) (s : unitInterval) : mid a δ s ≤ a + δ :=
  add_le_add le_rfl (mul_le_of_le_one_left hd.le s.2.2)

theorem middle_pos (hd : 0 < δ) (h : 0 < middle w a δ s i g) :
    0 < overlap (mass w) (mid a δ s) (mid a δ s + δ) i := by
  exact (cut_pos (lt_add_of_pos_right _ hd) h).2

theorem outer_pos (hd : 0 < δ) (h : 0 < outer w a δ s i g) :
    0 < overlap (mass w) a (mid a δ s) i ∨
    0 < overlap (mass w) (mid a δ s + δ) (a + 2 * δ) i := by
  rw [outer, div_pos_iff_of_pos_right hd, piece, piece] at h
  by_contra! hn
  exact h.not_ge (add_nonpos ((min_le_right _ _).trans hn.1) ((min_le_right _ _).trans hn.2))

theorem valid_middle (hw : Valid w) (ha : 0 ≤ a) (hd : 0 < δ) (ht : a + 2 * δ ≤ 1)
    (s : unitInterval) : Valid (middle w a δ s) := by
  exact valid_cut hw (ha.trans (le_mid a hd s)) (lt_add_of_pos_right _ hd)
    (by linarith [mid_le a hd s])

private theorem piece_total (hw : Valid w) {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ i, ∑ g, piece w a b i g = b - a := by
  simp only [sum_piece hw]
  exact sum_overlap (mass_nonneg hw) hw.sum_one ha hab hb

private theorem outer_support (hw : Valid w) (h : 0 < outer w a δ s i g) : 0 < w i g := by
  by_contra! hn
  simp only [outer, piece_zero (le_antisymm hn (hw.nonneg i g)), add_zero, zero_div] at h
  exact (lt_irrefl _ h)

theorem valid_outer (hw : Valid w) (ha : 0 ≤ a) (hd : 0 < δ) (ht : a + 2 * δ ≤ 1)
    (s : unitInterval) : Valid (outer w a δ s) where
  nonneg i g := div_nonneg (add_nonneg
    (le_min (hw.nonneg i g) (overlap_nonneg _ _ _ _))
    (le_min (hw.nonneg i g) (overlap_nonneg _ _ _ _))) hd.le
  sum_one := by
    have hl := le_mid a hd s
    have hr := mid_le a hd s
    have h₁ := piece_total hw ha hl (by linarith)
    have h₂ := piece_total hw (b := a + 2 * δ)
      (show 0 ≤ mid a δ s + δ by linarith) (by linarith) ht
    simp only [outer, ← Finset.sum_div, Finset.sum_add_distrib, h₁, h₂]
    rw [div_eq_iff hd.ne']
    linarith
  single i g h hg hh := hw.single i g h (outer_support hw hg) (outer_support hw hh)

section Continuity

variable {X : Type*} [TopologicalSpace X] {u : X → Fin N → G → ℝ} {r : X → unitInterval}

theorem continuous_mid (hr : Continuous r) (a δ : ℝ) :
    Continuous (fun x => mid a δ (r x)) :=
  continuous_const.add ((continuous_subtype_val.comp hr).mul continuous_const)

theorem continuous_middle (hu : Continuous u) (hr : Continuous r) (a δ : ℝ) (hd : 0 < δ) :
    Continuous (fun x => middle (u x) a δ (r x)) :=
  continuous_cut hu (continuous_mid hr a δ) ((continuous_mid hr a δ).add continuous_const)
    (fun _ => lt_add_of_pos_right _ hd)

private theorem continuous_piece_apply (hu : Continuous u) {l b : X → ℝ}
    (hl : Continuous l) (hb : Continuous b) (i : Fin N) (g : G) :
    Continuous (fun x => piece (u x) (l x) (b x) i g) :=
  ((continuous_apply g).comp ((continuous_apply i).comp hu)).min
    (continuous_overlap (continuous_mass hu) hl hb i)

theorem continuous_outer (hu : Continuous u) (hr : Continuous r) (a δ : ℝ) (hd : 0 < δ) :
    Continuous (fun x => outer (u x) a δ (r x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro g
  have hm := continuous_mid hr a δ
  exact ((continuous_piece_apply hu continuous_const hm i g).add
    (continuous_piece_apply hu (hm.add continuous_const) continuous_const i g)).div
      continuous_const (fun _ => hd.ne')

end Continuity

theorem middle_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g)
    (a δ : ℝ) (s : unitInterval) (i : Fin N) (g : G) :
    middle w' a δ s i (τ g) = middle w a δ s i g :=
  cut_equiv τ he _ _ i g

theorem outer_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g)
    (a δ : ℝ) (s : unitInterval) (i : Fin N) (g : G) :
    outer w' a δ s i (τ g) = outer w a δ s i g := by
  simp only [outer, piece, he, mass_equiv τ he]

theorem mid_zero (a δ : ℝ) : mid a δ 0 = a := by simp [mid]

theorem mid_one (a δ : ℝ) : mid a δ 1 = a + δ := by simp [mid]

theorem middle_zero (w : Fin N → G → ℝ) (a δ : ℝ) :
    middle w a δ 0 = cut w a (a + δ) := by
  rw [middle, mid_zero]

theorem middle_one (w : Fin N → G → ℝ) (a δ : ℝ) :
    middle w a δ 1 = cut w (a + δ) (a + 2 * δ) := by
  rw [middle, mid_one, add_assoc, ← two_mul]

private theorem piece_degenerate (hw : Valid w) (a : ℝ) (i : Fin N) (g : G) :
    piece w a a i g = 0 := by
  rw [piece, overlap, max_eq_left (sub_nonpos.mpr
    ((min_le_right _ _).trans (le_max_right _ _))), min_eq_right (hw.nonneg i g)]

theorem outer_zero (hw : Valid w) (a δ : ℝ) :
    outer w a δ 0 = cut w (a + δ) (a + 2 * δ) := by
  funext i g
  rw [outer, mid_zero, piece_degenerate hw, zero_add, cut,
    show a + 2 * δ - (a + δ) = δ by linarith]

theorem outer_one (hw : Valid w) (a δ : ℝ) :
    outer w a δ 1 = cut w a (a + δ) := by
  funext i g
  rw [outer, mid_one, add_assoc, ← two_mul, piece_degenerate hw, add_zero, cut,
    add_sub_cancel_left]

#print axioms valid_outer
#print axioms valid_middle
#print axioms continuous_outer
#print axioms continuous_middle
#print axioms outer_equiv
#print axioms middle_equiv
#print axioms outer_zero
#print axioms outer_one
#print axioms middle_zero
#print axioms middle_one

end GrossCrossings.Directional.LensExchange41
