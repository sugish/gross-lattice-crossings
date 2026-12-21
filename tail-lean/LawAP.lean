import Mathlib

/-!
# Relative natural density of a union of unit classes

The one-class input concerns natural density among the primes.
It is stronger than infinitude or Dirichlet density.
-/

noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

def apDensity (A : ℕ → Prop) (X : ℕ) : ℝ :=
  (((Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ A p)).card : ℝ) /
    Nat.primeCounting X

def APUniform (m : ℕ) [NeZero m] : Prop :=
  ∀ u : (ZMod m)ˣ, Tendsto (apDensity (fun p => (p : ZMod m) = u.val)) atTop
    (𝓝 (1 / (Fintype.card (ZMod m)ˣ : ℝ)))

def onUnits {m : ℕ} (P : (ZMod m)ˣ → Prop) (p : ℕ) : Prop :=
  ∃ u : (ZMod m)ˣ, (p : ZMod m) = u.val ∧ P u

theorem apDensity_union {m : ℕ} [NeZero m] (P : (ZMod m)ˣ → Prop) (X : ℕ) :
    apDensity (onUnits P) X =
      ∑ u ∈ Finset.univ.filter P, apDensity (fun p => (p : ZMod m) = u.val) X := by
  let s := Finset.univ.filter P
  let A := fun u : (ZMod m)ˣ =>
    (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = u.val)
  have hpair : Set.PairwiseDisjoint (s : Set (ZMod m)ˣ) A := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact huv (Units.ext ((Finset.mem_filter.mp hp).2.2.symm.trans
      (Finset.mem_filter.mp hq).2.2))
  have he : (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ onUnits P p) =
      s.biUnion A := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨hx,hp,u,hu,hpu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr
        ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpu⟩,
          Finset.mem_filter.mpr ⟨hx,hp,hu⟩⟩
    · intro h
      obtain ⟨u,hpu,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hx,hp,hu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hx,hp,u,hu,(Finset.mem_filter.mp hpu).2⟩
  unfold apDensity
  rw [he, Finset.card_biUnion hpair, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 3
  let f := fun p : ℕ => p.Prime ∧ (p : ZMod m) = u.val
  exact congrArg (fun d : DecidablePred f => @Finset.filter ℕ f d (Finset.range (X + 1)))
    (Subsingleton.elim _ _)

theorem apDensity_of_uniform {m : ℕ} [NeZero m] (h : APUniform m)
    (P : (ZMod m)ˣ → Prop) :
    Tendsto (apDensity (onUnits P)) atTop
      (𝓝 (((Finset.univ.filter P).card : ℝ) / Fintype.card (ZMod m)ˣ)) := by
  have hu := tendsto_finsetSum (Finset.univ.filter P) (fun u _ => h u)
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hu
  exact hu.congr' (Eventually.of_forall (fun X => (apDensity_union P X).symm))

end LowerLaw
end

#print axioms LowerLaw.apDensity_union
#print axioms LowerLaw.apDensity_of_uniform
