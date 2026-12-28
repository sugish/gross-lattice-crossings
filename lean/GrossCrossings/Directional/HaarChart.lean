import GrossCrossings.Directional.HaarGroupCone
import GrossCrossings.Directional.HaarUnfold

/-! # Coordinates over a nonzero first entry, with a homogeneous transverse scale. -/
namespace GrossCrossings.Directional.HaarChart
open MeasureTheory WindowBasis HaarGroup
noncomputable section
variable {n : ℕ} [NeZero n]

def scale (a : ℝ) (i : Fin n) : ℝ :=
  |a| ^ (-(n : ℝ)⁻¹) * (if i = 0 then a / |a| else 1)

def fibre (x : E (n+1)) (u : ℝ) (y : E n) : E (n+1) :=
  WithLp.toLp 2 (Fin.cons (x 0 * u) (fun i => x i.succ * u + scale (x 0) i * y i))

def join (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) : Frame (n+1) :=
  Fin.cons x (fun j => fibre x (u j) (B j))

def head (A : Frame (n+1)) := A 0
def row (A : Frame (n+1)) (j : Fin n) := A j.succ 0 / A 0 0
def base (A : Frame (n+1)) (j : Fin n) : E n :=
  WithLp.toLp 2 (fun i => (A j.succ i.succ - A 0 i.succ * row A j) / scale (A 0 0) i)

theorem join_zero (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) :
    join x u B 0 = x := by simp [join]

theorem join_succ (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) (j : Fin n) :
    join x u B j.succ = fibre x (u j) (B j) := by simp [join]

end
end GrossCrossings.Directional.HaarChart
