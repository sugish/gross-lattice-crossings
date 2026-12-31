import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Extending a local smash from the closed region where all factors exist.
The bounds on the dimensions can differ between slots. No individual
input section is required away from the region of definition. -/

noncomputable section

namespace GrossCrossings.Directional.LensPaste40

variable {X Y ι : Type*}

/-- Use only the local map on K and the given value elsewhere. -/
def paste (K : Set X) (s : K → Y) (south : Y) (x : X) : Y := by
  classical
  exact if h : x ∈ K then s ⟨x,h⟩ else south

theorem paste_in (K : Set X) (s : K → Y) (south : Y) (x : X) (hx : x ∈ K) :
    paste K s south x = s ⟨x,hx⟩ := by
  simp [paste,hx]

theorem paste_out (K : Set X) (s : K → Y) (south : Y) (x : X) (hx : x ∉ K) :
    paste K s south x = south := by
  simp [paste,hx]

/-- A closed set and the complement of its interior form a closed cover.
The pasted map is constant on the second member precisely by the boundary condition. -/
theorem continuous_paste [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
    (hK : IsClosed K) (s : K → Y) (south : Y) (hs : Continuous s)
    (hb : ∀ z : K, z.val ∈ frontier K → s z = south) :
    Continuous (paste K s south) := by
  have hi : ContinuousOn (paste K s south) K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : K.domRestrict (paste K s south) = s :=
      funext fun z => paste_in K s south z.val z.property
    rw [he]
    exact hs
  have ho : ContinuousOn (paste K s south) (interior K)ᶜ := by
    refine (continuousOn_const (c := south)).congr ?_
    intro x hx
    by_cases h : x ∈ K
    · exact (paste_in K s south x h).trans (hb ⟨x,h⟩ ⟨subset_closure h,hx⟩)
    · exact paste_out K s south x h
  have hu : K ∪ (interior K)ᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact or_iff_not_imp_right.mpr fun h => interior_subset (not_not.mp h)
  have h := hi.union_of_isClosed ho hK isOpen_interior.isClosed_compl
  rwa [hu,continuousOn_univ] at h

def region (dim : ι → X → ℕ) (m : ℕ) : Set X :=
  {x | ∀ i, dim i x ≤ m}

variable [TopologicalSpace X]

theorem closed_region (dim : ι → X → ℕ) (m : ℕ)
    (hu : ∀ i, IsClosed {x | dim i x ≤ m}) : IsClosed (region dim m) := by
  rw [region, Set.ofPred_forall]
  exact isClosed_iInter hu

theorem closed_low [Finite ι] (dim : ι → X → ℕ) (d : ι → ℕ)
    (hlo : ∀ i, IsClosed {x | dim i x < d i}) :
    IsClosed {x | ∃ i, dim i x < d i} := by
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite hlo

variable [Fintype ι]

/-- The sum of the costs of the other slots leaves room for at most m
in any single slot. The low-dimensional locus is closed, so if it
contains the complement of the region it contains its frontier too. -/
theorem frontier_low_of_sum (dim : ι → X → ℕ) (d : ι → ℕ) (m : ℕ)
    (hlo : ∀ i, IsClosed {x | dim i x < d i})
    (hb : ∀ x j, (∑ i, dim i x) + d j ≤ m + ∑ i, d i)
    {x : X} (hx : x ∈ frontier (region dim m)) : ∃ i, dim i x < d i := by
  classical
  have hc : (region dim m)ᶜ ⊆ {y | ∃ i, dim i y < d i} := by
    intro y hy
    by_contra h
    have hle (i : ι) : d i ≤ dim i y := le_of_not_gt (fun h' => h ⟨i,h'⟩)
    apply hy
    intro j
    have ht := hb y j
    have hj : j ∈ Finset.univ := Finset.mem_univ j
    have hs := Finset.sum_le_sum (s := Finset.univ.erase j)
      (f := d) (g := fun i => dim i y) (fun i _ => hle i)
    rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ d hj] at ht
    omega
  rw [← frontier_compl] at hx
  exact closure_minimal hc (closed_low dim d hlo) (frontier_subset_closure hx)

/-- For a fixed product the extra dimension is available to the diagonal. -/
theorem frontier_low (dim : ι → X → ℕ) (d w : ℕ)
    (hlo : ∀ i, IsClosed {x | dim i x < d})
    (hb : ∀ x, ∑ i, dim i x ≤ Fintype.card ι * d + w + 1)
    {x : X} (hx : x ∈ frontier (region dim (d+w+1))) : ∃ i, dim i x < d := by
  refine frontier_low_of_sum dim (fun _ => d) _ hlo ?_ hx
  intro y j
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  have := hb y
  omega

/-- During a homotopy one slot may start one dimension lower. The
available total dimension is then one less than in the fixed product. -/
theorem frontier_low_one [DecidableEq ι] (dim : ι → X → ℕ) (d w : ℕ) (j : ι)
    (hlo : ∀ i, IsClosed {x | dim i x < if i = j then d-1 else d})
    (hb : ∀ x, ∑ i, dim i x ≤ Fintype.card ι * d + w)
    {x : X} (hx : x ∈ frontier (region dim (d+w+1))) :
    ∃ i, dim i x < if i = j then d-1 else d := by
  let cost := fun i => if i = j then d-1 else d
  have he : Fintype.card ι * d ≤ (∑ i, cost i) + 1 := by
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : ι => d) (g := fun i => cost i + if i = j then 1 else 0)
      (fun i _ => by unfold cost; split <;> omega)
    simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using ht
  refine frontier_low_of_sum dim cost _ hlo ?_ hx
  intro y i
  have hi : cost i ≤ d := by unfold cost; split <;> omega
  have := hb y
  omega

#print axioms continuous_paste
#print axioms frontier_low_of_sum
#print axioms frontier_low
#print axioms frontier_low_one

end GrossCrossings.Directional.LensPaste40
