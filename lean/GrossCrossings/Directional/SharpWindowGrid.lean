import GrossCrossings.Directional.SharpWindowInteger
import GrossCrossings.Directional.SharpWindowLimit

/-!
# The actual integer gap and the circle mean

No smooth majorant is used to define the count. A source is (D,j), a
target E contributes its integer multiplicity, and all coprime integer
numerators n in the requested gap are counted.
-/

namespace GrossCrossings.Directional.SharpWindow

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

abbrev Label := ℕ × ℤ

structure Grid where
  R : ℝ
  X : ℝ
  sources : Finset Label
  targets : Finset ℕ
  mult : ℕ → ℕ
  W : Label → ℝ
  R_pos : 0 < R
  X_pos : 0 < X
  D_pos : ∀ i ∈ sources, 0 < i.1
  W_nonneg : ∀ i ∈ sources, 0 ≤ W i

namespace Grid

variable (G : Grid)

def delta : ℝ := G.X / G.R^2

theorem delta_pos : 0 < G.delta := div_pos G.X_pos (pow_pos G.R_pos 2)

def targetSet (D : ℕ) : Finset ℕ := G.targets.filter fun E => E.Coprime D

def total (D : ℕ) : ℝ :=
  ∑ E ∈ G.targetSet D, (G.mult E:ℝ) * E.totient / E

theorem total_nonneg (D : ℕ) : 0 ≤ G.total D := by
  unfold total
  exact sum_nonneg fun _ _ => by positivity

def smoothed (i : Label) (f : ℝ → ℝ) : ℝ :=
  ∑ E ∈ G.targetSet i.1, (G.mult E:ℝ) *
    ∑' n : ℤ, sample ((E:ℝ)*i.2/i.1) G.delta E f n

def rows : Rows Label where
  labels := G.sources
  weight := G.W
  density i := G.delta * G.total i.1
  scale i := G.R^2/i.1
  eval := G.smoothed
  weight_nonneg := G.W_nonneg
  density_nonneg i _ := mul_nonneg G.delta_pos.le (G.total_nonneg i.1)
  eval_mono i _ _ _ hf hg hfg := by
    unfold smoothed
    apply sum_le_sum
    intro E _
    exact mul_le_mul_of_nonneg_left (sample_mono _ G.delta_pos E hf hg hfg) (Nat.cast_nonneg _)

def K (a b : ℝ) (i : Label) : ℕ :=
  ∑ E ∈ G.targetSet i.1, G.mult E * (partners i.1 E i.2 G.X a b).ncard

def L (a b : ℝ) (D : ℕ) : ℝ := (b-a)*G.X/D * G.total D

def denominator (a b : ℝ) : ℝ := ∑ i ∈ G.sources, G.W i * G.L a b i.1

def relativeError (a b : ℝ) : ℝ :=
  (∑ i ∈ G.sources, G.W i * |(G.K a b i:ℝ) - G.L a b i.1|) / G.denominator a b

theorem eval_cut (a b : ℝ) (i : Label) (hi : i ∈ G.sources) :
    G.rows.eval i (cut a b (G.rows.scale i)) = (G.K a b i:ℝ) := by
  change G.smoothed i (cut a b (G.R^2/i.1)) = _
  rw [smoothed, K, Nat.cast_sum]
  apply sum_congr rfl
  intro E _
  rw [Nat.cast_mul, delta, (count_partners G.R_pos G.X_pos (G.D_pos _ hi) E i.2 a b).2]

theorem main_term (a b : ℝ) (i : Label) (hi : i ∈ G.sources) :
    (b-a)*G.rows.scale i*G.rows.density i = G.L a b i.1 := by
  change (b-a)*(G.R^2/i.1)*(G.X/G.R^2*G.total i.1) = _
  have hR := G.R_pos
  have hd : 0 < (i.1:ℝ) := by exact_mod_cast G.D_pos i hi
  unfold L
  field_simp

theorem denominator_eq (a b : ℝ) : G.rows.sharpMass a b = G.denominator a b := by
  unfold Rows.sharpMass denominator
  apply sum_congr rfl
  intro i hi
  rw [G.main_term a b i hi]
  rfl

theorem relativeError_eq (a b : ℝ) :
    G.relativeError a b = G.rows.sharpError a b / G.rows.sharpMass a b := by
  rw [relativeError, G.denominator_eq]
  congr 1
  unfold Rows.sharpError
  apply sum_congr rfl
  intro i hi
  rw [G.main_term a b i hi, G.eval_cut a b i hi]
  rfl

end Grid
end
end GrossCrossings.Directional.SharpWindow
