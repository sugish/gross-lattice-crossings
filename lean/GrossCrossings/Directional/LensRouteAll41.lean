import GrossCrossings.Directional.LensRoute41
import GrossCrossings.Directional.LensAdjacentDim41
import GrossCrossings.Directional.LensAdjacentGen41

/-!
# Routing an equal-interval diagonal through any permutation

A stationary route costs no additional dimension. A single adjacent exchange
costs at most one additional dimension. Concatenating the routes keeps this
same bound, independently of the number of exchanges.
-/

noncomputable section

namespace GrossCrossings.Directional.LensRouteAll41

open LensRoute41 LensDiagonal41 LensAdjacent41

variable (N : ℕ) (G : Type) [Fintype G] {t : ℕ}

/-- The constant route, valid also for zero outputs. -/
def stationary : Route N G (1 : Equiv.Perm (Fin t)) where
  F w _ := diag t w
  cont i := continuous_diag continuous_fst i
  valid _ hw _ i := valid_diag hw i
  budget _ hw _ := (sum_dim t hw).trans (Nat.le_succ _)
  equiv τ _ _ he _ := diag_equiv τ he
  start _ _ _ := rfl
  stop _ _ _ := rfl

/-- The elementary route for two consecutive outputs. -/
def exchange (j : ℕ) (hj : j + 1 < t) :
    Route N G (Equiv.swap (⟨j, by omega⟩ : Fin t) ⟨j + 1, hj⟩) where
  F w := adjacent t w j
  cont i := continuous_adjacent continuous_fst continuous_snd hj i
  valid _ hw := valid_adjacent hw hj
  budget _ hw s := LensAdjacentDim41.sum_dim hw hj s
  equiv τ _ _ he := adjacent_equiv τ he j
  start _ hw := adjacent_zero hw hj
  stop _ hw := adjacent_one hw hj

/-- Every permutation of the outputs can be realized by a continuous,
label-equivariant route with total dimension at most the input dimension
plus one throughout. -/
theorem exists_route (σ : Equiv.Perm (Fin t)) : Nonempty (Route N G σ) := by
  refine LensAdjacentGen41.induction (fun τ => Nonempty (Route N G τ))
    ⟨stationary N G⟩ ?_ (fun j hj => ⟨exchange N G j hj⟩) σ
  rintro _ _ ⟨A⟩ ⟨B⟩
  exact ⟨A.mul B⟩

#print axioms exists_route

end GrossCrossings.Directional.LensRouteAll41
