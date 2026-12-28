import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Half-open boxes from lower orthants in three coordinates

Each removed orthant includes its cutting face. Its complement inside
the original orthant therefore imposes a strict lower bound while
retaining the upper face.
-/

namespace GrossCrossings.Directional.ThreeOrthantBox

open Set

abbrev E := Fin 3 → ℝ

/-- A single cut keeps the original upper bounds on the other coordinates. -/
theorem mem_cut (a b : E) (hab : ∀ j, a j < b j) (x : E) (j : Fin 3) :
    x ∈ Iic (Function.update b j (a j)) ↔ x ∈ Iic b ∧ x j ≤ a j := by
  change (∀ i, x i ≤ Function.update b j (a j) i) ↔ (∀ i, x i ≤ b i) ∧ x j ≤ a j
  constructor
  · intro h
    have hj : x j ≤ a j := by simpa using h j
    refine ⟨fun i => ?_, hj⟩
    by_cases hi : i = j
    · subst i
      exact hj.trans (hab j).le
    · simpa [Function.update_of_ne hi] using h i
  · rintro ⟨h, hj⟩ i
    by_cases hi : i = j
    · subst i
      simpa using hj
    · simpa [Function.update_of_ne hi] using h i

theorem union_subset (a b : E) (hab : ∀ j, a j < b j) :
    (⋃ j : Fin 3, Iic (Function.update b j (a j))) ⊆ Iic b := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact ((mem_cut a b hab x j).mp hj).1

/-- Subtract the union of cuts. Points on a lower face belong to the union. -/
theorem box_eq (a b : E) (hab : ∀ j, a j < b j) :
    {x : E | ∀ j, a j < x j ∧ x j ≤ b j} =
      Iic b \ ⋃ j : Fin 3, Iic (Function.update b j (a j)) := by
  ext x
  constructor
  · intro h
    refine ⟨fun j => (h j).2, ?_⟩
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (h j).1.not_ge ((mem_cut a b hab x j).mp hj).2
  · rintro ⟨hb, hn⟩ j
    refine ⟨lt_of_not_ge (fun hj => hn ?_), hb j⟩
    exact mem_iUnion.mpr ⟨j, (mem_cut a b hab x j).mpr ⟨hb, hj⟩⟩

theorem measurable_union (a b : E) :
    MeasurableSet (⋃ j : Fin 3, Iic (Function.update b j (a j))) :=
  MeasurableSet.iUnion fun _ => measurableSet_Iic

theorem measurable_box (a b : E) :
    MeasurableSet {x : E | ∀ j, a j < x j ∧ x j ≤ b j} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_Ioc.preimage (measurable_pi_apply j)

end GrossCrossings.Directional.ThreeOrthantBox
