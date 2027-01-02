import GrossCrossings.Directional.LensDual46Basis
import GrossCrossings.Directional.LensTail46

/-! # An integral divisibility test for the original mixed relations -/

namespace GrossCrossings.Directional.LensDual46

open LensTail46 Submodule

variable {p d : ℕ}

/-- In the original mixed presentation, vanishing is equivalent to the
simultaneous divisibility of all of the dual coordinates. -/
theorem mem_span_iff (hp : 1 < p) (f : Vec d) :
    f ∈ span ℤ (Set.range (rel p d (U p))) ↔
    ∀ i : Fin (d+1), (p : ℤ)^(min (i.val/(p*(p-1))) ((d-i.val)/(p-1))+1) ∣ phi p i f := by
  rw [span_eq hp (U p) (diag p) (tri p)]
  let W (i : Fin (d+1)) := (p : ℤ)^(min (i.val/(p*(p-1))) ((d-i.val)/(p-1))+1)
  constructor
  · intro h i
    change W i ∣ phi p i f
    induction h using span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      change W i ∣ phi p i (W j • U p j)
      rw [map_smul, dual hp, smul_eq_mul]
      split
      · subst j
        exact dvd_mul_right _ _
      · simp
    | zero => rw [map_zero]; exact dvd_zero _
    | add _ _ _ _ hx hy => rw [map_add]; exact dvd_add hx hy
    | smul a _ _ hx => rw [map_smul, smul_eq_mul]; exact dvd_mul_of_dvd_right hx a
  · intro h
    rw [← reconstruct hp f]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨a,ha⟩ := h i
    have hi : W i • U p i ∈ span ℤ (Set.range (basisRel p d (U p))) :=
      subset_span ⟨i,rfl⟩
    change phi p i f = W i * a at ha
    rw [ha, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hi

theorem not_mem_span_iff (hp : 1 < p) (f : Vec d) :
    f ∉ span ℤ (Set.range (rel p d (U p))) ↔
    ∃ i : Fin (d+1), ¬ (p : ℤ)^(min (i.val/(p*(p-1))) ((d-i.val)/(p-1))+1) ∣ phi p i f := by
  rw [mem_span_iff hp f, not_forall]

/-- Clearing a denominator prime to p cannot create a new relation. -/
theorem saturated (hp : p.Prime) (f : Vec d) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    a • f ∈ span ℤ (Set.range (rel p d (U p))) ↔
    f ∈ span ℤ (Set.range (rel p d (U p))) := by
  constructor
  · rw [mem_span_iff hp.one_lt, mem_span_iff hp.one_lt]
    intro h i
    have hi := h i
    rw [map_smul, smul_eq_mul] at hi
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ ha hi
  · exact fun h => Submodule.smul_mem _ _ h

#print axioms mem_span_iff
#print axioms not_mem_span_iff
#print axioms saturated

end GrossCrossings.Directional.LensDual46
