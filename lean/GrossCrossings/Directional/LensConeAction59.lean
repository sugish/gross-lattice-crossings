import GrossCrossings.Directional.LensConeNorm59

/-!
# The two scalar actions on the radial extension

Each factor rotates its own angular variable and fixes both radii.
The target therefore carries the product character of the two groups.
The equivariance equation also holds over either cone vertex.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

variable {p n K : ℕ} [NeZero p]

def rotate (a b : C p) (z : Dom n) : Dom n :=
  (z.1, z.2.1, a • z.2.2.1, b • z.2.2.2)

theorem rotate_one (p : ℕ) [NeZero p] (z : Dom n) :
    rotate (1 : C p) 1 z = z := by
  simp only [rotate, one_smul]

theorem rotate_mul (a b c d : C p) (z : Dom n) :
    rotate (a * c) (b * d) z = rotate a b (rotate c d z) := by
  simp only [rotate, mul_smul]

/-- Package the two commuting scalar actions without a global product instance. -/
@[instance_reducible] def rotations (p n : ℕ) [NeZero p] : MulAction (C p × C p) (Dom n) where
  smul g z := rotate g.1 g.2 z
  one_smul := rotate_one p
  mul_smul g h := rotate_mul g.1 g.2 h.1 h.2

theorem continuous_rotate (a b : C p) : Continuous (rotate (n := n) a b) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_snd.snd.fst.const_smul a).prodMk (continuous_snd.snd.snd.const_smul b)))

theorem cone_rotate {F : S n × S n → S K}
    (hF : ∀ (a b : C p) x y, F (a • x, b • y) = (a * b) • F (x, y))
    (a b : C p) (z : Dom n) :
    cone F (rotate a b z) = ((a * b).val : ℂ) • cone F z := by
  simp only [cone, rotate, hF, smul_val]
  rw [smul_comm]

theorem norm_cone_rotate (F : S n × S n → S K) (a b : C p) (z : Dom n) :
    ‖cone F (rotate a b z)‖ = ‖cone F z‖ := by
  rw [norm_cone, norm_cone]
  rfl

#print axioms rotations
#print axioms continuous_rotate
#print axioms cone_rotate
#print axioms norm_cone_rotate

end GrossCrossings.Directional.LensCone59
