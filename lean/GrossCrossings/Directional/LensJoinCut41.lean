import GrossCrossings.Directional.LensWeightJoin41
import GrossCrossings.Directional.LensIntervals41
import Mathlib.Topology.UnitInterval

/-! Slice an ordered join by a moving interval of positive length.
A color contains at most one positive label, so a minimum assigns its
entire overlap to that label. This formula remains continuous at zero mass. -/

noncomputable section

namespace GrossCrossings.Directional.LensJoinCut41

open LensWeightJoin41 LensIntervals41

variable {ι G X : Type*} [Fintype G]

def mass (w : ι → G → ℝ) (i : ι) : ℝ := ∑ g, w i g

theorem mass_reindex {H : Type*} [Fintype H] {w : ι → G → ℝ} {v : ι → H → ℝ}
    (τ : ι → G ≃ H) (he : ∀ i g, v i (τ i g) = w i g) : mass v = mass w := by
  funext i
  exact (Fintype.sum_equiv (τ i) _ _ fun g => (he i g).symm).symm

theorem mass_equiv {w w' : ι → G → ℝ} (τ : Equiv.Perm G)
    (he : ∀ i g, w' i (τ g) = w i g) : mass w' = mass w :=
  mass_reindex (fun _ => τ) he

theorem continuous_mass [TopologicalSpace X] {w : X → ι → G → ℝ} (hw : Continuous w) :
    Continuous (fun x => mass (w x)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun g _ => ?_
  exact (continuous_apply g).comp ((continuous_apply i).comp hw)

variable [Fintype ι] {w w' : ι → G → ℝ} {a b : ℝ} {i : ι} {g : G}

theorem mass_nonneg (hw : Valid w) (i : ι) : 0 ≤ mass w i :=
  Finset.sum_nonneg fun g _ => hw.nonneg i g

theorem mass_eq (hw : Valid w) (hg : 0 < w i g) : mass w i = w i g := by
  refine Fintype.sum_eq_single g fun k hk => ?_
  exact le_antisymm (le_of_not_gt fun h => hk (hw.single i k g h hg)) (hw.nonneg i k)

variable [LinearOrder ι]

def piece (w : ι → G → ℝ) (a b : ℝ) (i : ι) (g : G) : ℝ :=
  min (w i g) (overlap (mass w) a b i)

def cut (w : ι → G → ℝ) (a b : ℝ) (i : ι) (g : G) : ℝ :=
  piece w a b i g / (b - a)

theorem piece_zero (h : w i g = 0) (a b : ℝ) : piece w a b i g = 0 := by
  rw [piece, h, min_eq_left (overlap_nonneg _ _ _ _)]

theorem cut_zero (h : w i g = 0) (a b : ℝ) : cut w a b i g = 0 := by
  rw [cut, piece_zero h, zero_div]

theorem piece_eq (hw : Valid w) (hg : 0 < w i g) (a b : ℝ) :
    piece w a b i g = overlap (mass w) a b i := by
  exact min_eq_right ((overlap_le (mass_nonneg hw i) a b).trans_eq (mass_eq hw hg))

theorem sum_piece (hw : Valid w) (a b : ℝ) (i : ι) :
    ∑ g, piece w a b i g = overlap (mass w) a b i := by
  by_cases h : ∃ g, 0 < w i g
  · obtain ⟨g, hg⟩ := h
    rw [Fintype.sum_eq_single g, piece_eq hw hg]
    intro k hk
    exact piece_zero (le_antisymm (le_of_not_gt fun h => hk (hw.single i k g h hg))
      (hw.nonneg i k)) _ _
  · have hz (g : G) : w i g = 0 :=
      le_antisymm (le_of_not_gt fun hg => h ⟨g, hg⟩) (hw.nonneg i g)
    have hm : mass w i = 0 := Finset.sum_eq_zero fun g _ => hz g
    have ho : overlap (mass w) a b i = 0 :=
      le_antisymm ((overlap_le (mass_nonneg hw i) a b).trans_eq hm) (overlap_nonneg _ _ _ _)
    rw [ho]
    exact Finset.sum_eq_zero fun g _ => piece_zero (hz g) _ _

theorem sum_cut (hw : Valid w) (a b : ℝ) (i : ι) :
    ∑ g, cut w a b i g = overlap (mass w) a b i / (b-a) := by
  simp only [cut, ← Finset.sum_div, sum_piece hw]

theorem cut_pos_iff (hab : a < b) :
    0 < cut w a b i g ↔ 0 < w i g ∧ 0 < overlap (mass w) a b i := by
  rw [cut, div_pos_iff_of_pos_right (sub_pos.mpr hab), piece, lt_min_iff]

theorem cut_pos (hab : a < b) (h : 0 < cut w a b i g) :
    0 < w i g ∧ 0 < overlap (mass w) a b i := (cut_pos_iff hab).mp h

theorem valid_cut (hw : Valid w) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Valid (cut w a b) where
  nonneg i g := div_nonneg (le_min (hw.nonneg i g) (overlap_nonneg _ _ _ _))
    (sub_nonneg.mpr hab.le)
  sum_one := by
    simp only [sum_cut hw, ← Finset.sum_div]
    rw [sum_overlap (mass_nonneg hw) hw.sum_one ha hab.le hb, div_self (sub_pos.mpr hab).ne']
  single i g k hg hk := hw.single i g k (cut_pos hab hg).1 (cut_pos hab hk).1

theorem cut_full (hw : Valid w) : cut w 0 1 = w := by
  have hle (i : ι) (g : G) : cut w 0 1 i g ≤ w i g := by
    rw [cut, sub_zero, div_one]
    exact min_le_left _ _
  have hs := (valid_cut hw le_rfl zero_lt_one le_rfl).sum_one.trans hw.sum_one.symm
  have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
    Finset.sum_le_sum (fun g _ => hle i g))).mp hs
  funext i g
  exact (Finset.sum_eq_sum_iff_of_le (fun h _ => hle i h)).mp (hi i (Finset.mem_univ i))
    g (Finset.mem_univ g)

theorem cut_reindex {H : Type*} [Fintype H] {v : ι → H → ℝ} (τ : ι → G ≃ H)
    (he : ∀ i g, v i (τ i g) = w i g) (a b : ℝ) (i : ι) (g : G) :
    cut v a b i (τ i g) = cut w a b i g := by
  rw [cut, cut, piece, piece, mass_reindex τ he, he]

theorem cut_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g)
    (a b : ℝ) (i : ι) (g : G) : cut w' a b i (τ g) = cut w a b i g :=
  cut_reindex (fun _ => τ) he a b i g

theorem continuous_cut [TopologicalSpace X] {w : X → ι → G → ℝ} {a b : X → ℝ}
    (hw : Continuous w) (ha : Continuous a) (hb : Continuous b) (hab : ∀ x, a x < b x) :
    Continuous (fun x => cut (w x) (a x) (b x)) := by
  refine continuous_pi fun i => continuous_pi fun g => ?_
  have h : Continuous (fun x => w x i g) :=
    (continuous_apply g).comp ((continuous_apply i).comp hw)
  exact (h.min (continuous_overlap (continuous_mass hw) ha hb i)).div (hb.sub ha)
    fun x => (sub_pos.mpr (hab x)).ne'

/-- Deform the whole interval to the requested subinterval.
Each intermediate interval contains the final one. -/
def sweep (w : ι → G → ℝ) (a b : ℝ) (s : unitInterval) : ι → G → ℝ :=
  cut w (a * s.val) (1 - (1 - b) * s.val)

theorem sweep_lt (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (s : unitInterval) :
    a * s.val < 1 - (1 - b) * s.val := by
  have h₁ := mul_le_of_le_one_right ha s.property.2
  have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr hb) s.property.2
  have h₃ := sub_le_sub_left h₂ 1
  rw [sub_sub_cancel] at h₃
  exact (h₁.trans_lt hab).trans_le h₃

theorem valid_sweep (hw : Valid w) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (s : unitInterval) : Valid (sweep w a b s) :=
  valid_cut hw (mul_nonneg ha s.property.1) (sweep_lt ha hab hb s)
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hb) s.property.1))

theorem sweep_zero (hw : Valid w) (a b : ℝ) : sweep w a b 0 = w := by
  simp [sweep, cut_full hw]

theorem sweep_one (w : ι → G → ℝ) (a b : ℝ) : sweep w a b 1 = cut w a b := by
  simp [sweep]

theorem sweep_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g)
    (a b : ℝ) (s : unitInterval) (i : ι) (g : G) :
    sweep w' a b s i (τ g) = sweep w a b s i g :=
  cut_equiv τ he _ _ i g

theorem continuous_sweep [TopologicalSpace X] {w : X → ι → G → ℝ}
    {s : X → unitInterval} (hw : Continuous w) (hs : Continuous s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Continuous (fun x => sweep (w x) a b (s x)) :=
  continuous_cut hw (continuous_const.mul (continuous_subtype_val.comp hs))
    (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp hs)))
    (fun x => sweep_lt ha hab hb (s x))

#print axioms valid_cut
#print axioms continuous_cut
#print axioms cut_equiv
#print axioms cut_full
#print axioms valid_sweep
#print axioms continuous_sweep

end GrossCrossings.Directional.LensJoinCut41
