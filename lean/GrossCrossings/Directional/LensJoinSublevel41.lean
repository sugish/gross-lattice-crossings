import GrossCrossings.Directional.LensJoinDim41

/-! # Closed sublevel sets for the sum of two face dimensions -/

namespace GrossCrossings.Directional.LensJoinSublevel41

open LensJoinDim41

variable {X : Type*} [TopologicalSpace X]

/-- A sublevel set of the sum is a finite union of intersections of
sublevel sets of the summands. -/
theorem isClosed_add_le {a b : X → ℕ}
    (ha : ∀ r, IsClosed {x | a x ≤ r}) (hb : ∀ r, IsClosed {x | b x ≤ r}) (k : ℕ) :
    IsClosed {x | a x + b x ≤ k} := by
  have h : {x | a x + b x ≤ k} =
      ⋃ i ∈ Finset.range (k + 1), {x | a x ≤ i} ∩ {x | b x ≤ k - i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨a x, by omega, le_rfl, by omega⟩
    · rintro ⟨i, hi, hx, hy⟩
      omega
  rw [h]
  exact isClosed_biUnion_finset fun i _ => (ha i).inter (hb (k - i))

theorem isClosed_add_dim_le {ι G : Type*} [Fintype ι] [Fintype G]
    {f g : X → ι → G → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    IsClosed {x | dim (f x) + dim (g x) ≤ k} :=
  isClosed_add_le (a := fun x => dim (f x)) (b := fun x => dim (g x))
    (isClosed_dim_le hf) (isClosed_dim_le hg) k

#print axioms isClosed_add_le
#print axioms isClosed_add_dim_le

end GrossCrossings.Directional.LensJoinSublevel41
