import GrossCrossings.Directional.LensSphere31

/-!
# Convolution of nonsingular blocks

For two nonzero arrays, the sum of their first nonzero indices selects
a coordinate with exactly one nonzero summand. This argument does not
require that the block map be bilinear.
-/

namespace GrossCrossings.Directional.LensConvolution36

open LensSphere31

noncomputable section

variable {p r : ℕ}

/-- Each coordinate is a sum over an antidiagonal of the square array. -/
def value (B : E p → E p → E p) (x y : Fin r → E p) (k : Fin (2 * r - 1)) : E p :=
  ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => ij.1.val + ij.2.val = k.val),
    B (x ij.1) (y ij.2)

/-- Joint continuity is inherited from the block map. -/
theorem continuous_value (B : E p → E p → E p)
    (hc : Continuous (fun z : E p × E p => B z.1 z.2)) :
    Continuous (fun z : (Fin r → E p) × (Fin r → E p) => value B z.1 z.2) := by
  apply continuous_pi
  intro k
  unfold value
  apply continuous_finsetSum
  intro ij _
  have hpair : Continuous (fun z : (Fin r → E p) × (Fin r → E p) =>
      (z.1 ij.1, z.2 ij.2)) := by fun_prop
  exact hc.comp hpair

private theorem first {x : Fin r → E p} (hx : x ≠ 0) :
    ∃ i : Fin r, x i ≠ 0 ∧ ∀ j, x j ≠ 0 → i.val ≤ j.val := by
  classical
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj
  exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The first possibly nonzero coordinate cannot cancel. -/
theorem value_ne_zero (B : E p → E p → E p)
    (hne : ∀ x y, B x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0)
    {x y : Fin r → E p} (hx : x ≠ 0) (hy : y ≠ 0) : value B x y ≠ 0 := by
  obtain ⟨i, hi, hminx⟩ := first hx
  obtain ⟨j, hj, hminy⟩ := first hy
  let k : Fin (2 * r - 1) := ⟨i.val + j.val, by omega⟩
  have he : value B x y k = B (x i) (y j) := by
    unfold value
    have hij : (i, j) ∈ Finset.univ.filter
        (fun l : Fin r × Fin r => l.1.val + l.2.val = k.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single_of_mem (i, j) hij]
    intro l hl hneij
    by_contra hn
    obtain ⟨hlx, hly⟩ := (hne _ _).mp hn
    have h1 := hminx l.1 hlx
    have h2 := hminy l.2 hly
    have hsum : l.1.val + l.2.val = i.val + j.val := (Finset.mem_filter.mp hl).2
    have hi' : l.1 = i := Fin.ext (by omega)
    have hj' : l.2 = j := Fin.ext (by omega)
    exact hneij (Prod.ext hi' hj')
  intro hz
  exact (hne _ _).mpr ⟨hi, hj⟩ (he.symm.trans (congrFun hz k))

/-- The scalar character of each block passes to the whole convolution. -/
theorem value_smul [NeZero p] (B : E p → E p → E p)
    (he : ∀ (a b : C p) (x y : E p),
      B ((a.val : ℂ) • x) ((b.val : ℂ) • y) = ((a⁻¹ * b).val : ℂ) • B x y)
    (a b : C p) (x y : Fin r → E p) :
    value B ((a.val : ℂ) • x) ((b.val : ℂ) • y) =
      ((a⁻¹ * b).val : ℂ) • value B x y := by
  funext k
  simp only [value, Pi.smul_apply, he, Finset.smul_sum]

end

#print axioms continuous_value
#print axioms value_ne_zero
#print axioms value_smul

end GrossCrossings.Directional.LensConvolution36
