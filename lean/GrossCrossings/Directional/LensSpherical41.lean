import GrossCrossings.Directional.LensScores41
import GrossCrossings.Directional.LensJoinCount41
import GrossCrossings.Directional.LensZero38

/-! # Equivariant join weights adapted to the coordinate faces of a sphere

Odd order guarantees a positive denominator. Even before normalization the
two colors attached to a zero coordinate vanish, so the join dimension sees
only the tail beginning at the first nonzero coordinate.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSpherical41

open LensSphere31 LensWeightJoin41 LensScores41 LensJoinDim41

variable {q : ℕ} (p : ℕ) [NeZero p] [Fintype (C p)] [DecidableEq (C p)] [Nontrivial (C p)]

def seed (x : S q) : Fin (q*2) → C p → ℝ := LensWeightJoin41.normalize (raw p x)

theorem continuous_seed (ho : Odd p) : Continuous (seed (q := q) p) :=
  continuous_normalize (u := raw (q := q) p)
    (continuous_pi fun i => continuous_pi fun a => continuous_raw p i a)
    (raw_nonneg p) (LensScores41.exists_pos p ho)

theorem valid_seed (ho : Odd p) (x : S q) : Valid (seed p x) :=
  valid_normalize (raw_nonneg p x) (fun i _ _ => raw_unique p x i)
    (LensScores41.exists_pos p ho x)

theorem seed_smul (c : C p) (x : S q) (i : Fin (q*2)) (a : C p) :
    seed p (c • x) i (c*a) = seed p x i a :=
  normalize_equiv (w := raw p x) (w' := raw p (c • x)) (Equiv.mulLeft c)
    (raw_smul p c x) i a

theorem seed_zero (x : S q) (i : Fin (q*2)) (a : C p)
    (h : x.val (finProdFinEquiv.symm i : Fin q × Fin 2).1 = 0) :
    seed p x i a = 0 :=
  normalize_zero (raw_zero p x i a h)

theorem seed_dim (ho : Odd p) (x : S q) :
    dim (seed p x) + 1 ≤ 2*(q-LensResidualVector38.first x) := by
  apply LensJoinCount41.dim_add_one_le (valid_seed p ho x)
  intro i hi a
  exact seed_zero p x i a ((LensResidualVector38.le_first_iff x _).mp le_rfl _ hi)

#print axioms continuous_seed
#print axioms valid_seed
#print axioms seed_smul
#print axioms seed_dim

end GrossCrossings.Directional.LensSpherical41
