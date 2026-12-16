import GrossCrossings.Directional.ExplicitSpan
import GrossCrossings.Directional.OrderSymbolRamification

/-!
# The lower limit over maximal orders in a ramified algebra

For each sufficiently large prime we specify a single rational algebra.
The local conditions concern one and the same quaternion symbol. The
maximum includes *all* maximal orders of that algebra, with conjugacy
by its rational units. No classification hypothesis occurs in the limit.
-/

open Filter
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring
noncomputable section

/-- A rational presentation, division precisely at infinity and at p. -/
def RamifiedModel (p : ℕ) (A : Subalgebra ℚ H) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ] A) ∧
    SymbolRamification p a b

/-- Every ordered nonconjugate pair crosses by B. Some such ordered
pair first crosses at B, with no earlier *strict* excess. -/
def ExactMaximum (A : Subalgebra ℚ H) (B : ℕ) : Prop :=
  MaximalCovers A B ∧
    ∃ X Y : Subring H, MaximalIn A X ∧ MaximalIn A Y ∧ ¬ InAlgebraConjugate A X Y ∧
      (∀ n : ℤ, 0 < n → n < B → reps X n ≤ reps Y n) ∧ reps Y B < reps X B

theorem chosen_ramification {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    RamifiedModel p (chosenAlgebra p) ∧
    ExactMaximum (chosenAlgebra p) (maximalMaximum (chosenAlgebra p)) ∧
    p < 6 * maximalMaximum (chosenAlgebra p) := by
  obtain ⟨S,⟨O⟩,he,hlo⟩ := chosen_model hp hs
  refine ⟨?_,⟨maximal_cover_model hp hs O he,chosen_attained hp hs⟩,hlo⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← he]
  exact order_symbol_ramification (by omega) O

/-- The max of the individual first excesses, without any convention
for an empty set of pairs or a pair that never crosses. -/
theorem exact_max_min {A : Subalgebra ℚ H} {B : ℕ} (h : ExactMaximum A B)
    (hpos : 0 < B) :
    IsGreatest {n : ℤ | ∃ X Y : Subring H,
      MaximalIn A X ∧ MaximalIn A Y ∧ ¬ InAlgebraConjugate A X Y ∧
        IsLeast {m : ℤ | 0 < m ∧ reps Y m < reps X m} n} (B : ℤ) := by
  obtain ⟨hcov,X,Y,hX,hY,hne,hprev,hcur⟩ := h
  constructor
  · refine ⟨X,Y,hX,hY,hne,⟨by exact_mod_cast hpos,hcur⟩,?_⟩
    rintro m ⟨hm,ht⟩
    exact le_of_not_gt (fun hlt => not_lt_of_ge (hprev m hm hlt) ht)
  · rintro n ⟨S,T,hS,hT,hne',hl⟩
    obtain ⟨m,hm,hB,ht⟩ := hcov S T hS hT hne'
    exact le_trans (hl.2 (show m ∈ {k : ℤ | 0 < k ∧ reps T k < reps S k} from ⟨hm,ht⟩)) hB

/-- The family may be defined arbitrarily off the prime tail.
The same family witnesses the local, extremal and limiting assertions. -/
theorem maximal_order_liminf :
    ∃ A : ℕ → Subalgebra ℚ H,
      (∀ p : ℕ, p.Prime → 1468408 ≤ p →
        RamifiedModel p (A p) ∧ ExactMaximum (A p) (maximalMaximum (A p)) ∧
          p < 6 * maximalMaximum (A p)) ∧
      liminf (primeRatio (fun q => maximalMaximum (A q))) throughPrimes = 1/6 :=
  ⟨chosenAlgebra,fun _ => chosen_ramification,chosen_liminf⟩

end
end GrossCrossings.Directional.GrossBridge
