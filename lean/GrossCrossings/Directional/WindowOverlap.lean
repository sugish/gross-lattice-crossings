import GrossCrossings.Directional.WindowBasis
import GrossCrossings.Directional.WindowFour

/-!
# Overlapping supports in the second window

If two short columns have supports meeting at one index and each has
a private index, replacing the common column by the first extra vector
makes the second eligible for three single-column replacements. No
integrality of the coordinates in the original basis is needed.
-/

namespace GrossCrossings.Directional.WindowOverlap

open Module WindowBasis

noncomputable section

variable {n : ℕ} {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : ℝ} {x y : E n} {i j k : Fin n}

theorem replace_independent (B : Basis (Fin n) ℝ (E n)) (hi : B.repr x i ≠ 0) :
    LinearIndependent ℝ (Function.update (⇑B) i x) := by
  apply B.linearIndependent.update
  refine ⟨1, one_mem _, B.repr x, mem_nonZeroDivisors_of_ne_zero hi, ?_⟩
  rw [one_smul, B.linearCombination_repr]

/-- The pivot changes the coefficient of column i, and subtracts
a multiple of that coefficient from each of the others. -/
theorem pivot_coords (B C : Basis (Fin n) ℝ (E n))
    (hc : ⇑C = Function.update (⇑B) i x) (z : E n) :
    B.repr z i = B.repr x i * C.repr z i ∧
    ∀ j, i ≠ j → B.repr z j = C.repr z j + B.repr x j * C.repr z i := by
  constructor
  · have h : B.coord i = B.repr x i • C.coord i := by
      apply C.ext
      intro l
      rw [LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply, C.repr_self_apply, hc]
      by_cases hl : l = i
      · simp [hl]
      · rw [Function.update_of_ne hl, B.repr_self_apply, if_neg hl, smul_zero]
    exact LinearMap.congr_fun h z
  · intro j hij
    have h : B.coord j = C.coord j + B.repr x j • C.coord i := by
      apply C.ext
      intro l
      rw [LinearMap.add_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply,
        Basis.coord_apply, C.repr_self_apply, C.repr_self_apply, hc]
      by_cases hl : l = i
      · simp [hl, hij]
      · rw [Function.update_of_ne hl, B.repr_self_apply, if_neg hl, smul_zero, add_zero]
    exact LinearMap.congr_fun h z

/-- Three nonzero coordinates after a basis change. No hypothesis on any
of the other coordinates, or on the signs of the coefficients. -/
theorem pivot (B : Basis (Fin n) ℝ (E n)) (hij : i ≠ j) (hik : i ≠ k)
    (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0) (hxk : B.repr x k = 0)
    (hyi : B.repr y i ≠ 0) (hyj : B.repr y j = 0) (hyk : B.repr y k ≠ 0) :
    ∃ C : Basis (Fin n) ℝ (E n), ⇑C = Function.update (⇑B) i x ∧
      C.repr y i ≠ 0 ∧ C.repr y j ≠ 0 ∧ C.repr y k ≠ 0 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hli := replace_independent B hxi
  let C := basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace.symm
  have hc : ⇑C = Function.update (⇑B) i x :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  obtain ⟨he, hf⟩ := pivot_coords B C hc y
  have hi : C.repr y i ≠ 0 := by
    intro hz
    rw [he, hz, mul_zero] at hyi
    exact hyi rfl
  refine ⟨C, hc, hi, ?_, ?_⟩
  · intro hz
    rw [hf j hij, hz, zero_add] at hyj
    exact mul_ne_zero hxj hi hyj
  · rw [hf k hik, hxk, zero_mul, add_zero] at hyk
    exact hyk

/-- Lift the three-replacement determinant bound to arbitrary real
bases whose columns are in a lattice of covolume one. -/
theorem three (hvol : ZLattice.covolume L = 1)
    (B : Basis (Fin n) ℝ (E n)) (hB : ∀ l, B l ∈ L) (hs : ∀ l, ‖B l‖ ≤ b)
    (hx : x ∈ L) (hb : ‖x‖ ≤ b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : B.repr x i ≠ 0) (hj : B.repr x j ≠ 0) (hk : B.repr x k ≠ 0) :
    27 / 16 ≤ (b ^ 2) ^ n := by
  have : Nonempty (Fin n) := ⟨i⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hw : ∀ l, (∑ a, (e.toBasis.toMatrix B a l) ^ 2) ≤ b ^ 2 := by
    intro l
    simp_rw [Basis.toMatrix_apply]
    rw [coords_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs l) _
  have hx' : (∑ a, (e.toBasis.repr x a) ^ 2) ≤ b ^ 2 := by
    rw [coords_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have hd : 1 ≤ |(e.toBasis.toMatrix B).det| :=
    unit_le e hvol B hB (e.toBasis.isUnit_det B).ne_zero
  have hr (l : Fin n) (hl : B.repr x l ≠ 0) :
      1 ≤ |((e.toBasis.toMatrix B).updateCol l (e.toBasis.repr x)).det| := by
    rw [← Basis.toMatrix_update, ← Basis.det_apply]
    apply unit_le e hvol
    · intro a
      by_cases ha : a = l
      · simpa [ha] using hx
      · simpa [ha] using hB a
    · have hli := replace_independent B hl
      let C := basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace.symm
      have hc : ⇑C = Function.update (⇑B) l x :=
        coe_basisOfLinearIndependentOfCardEqFinrank hli _
      rw [← hc]
      exact (e.toBasis.isUnit_det C).ne_zero
  simpa only [Fintype.card_fin] using
    WindowFour.three_replacements _ _ i j k hij hik hjk hw hx' hd (hr i hi) (hr j hj) (hr k hk)

/-- A common supported column and two private columns force the second
threshold, by pivoting on the common index. -/
theorem overlap (hvol : ZLattice.covolume L = 1)
    (B : Basis (Fin n) ℝ (E n)) (hB : ∀ l, B l ∈ L) (hs : ∀ l, ‖B l‖ ≤ b)
    (hx : x ∈ L) (hbx : ‖x‖ ≤ b) (hy : y ∈ L) (hby : ‖y‖ ≤ b)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0) (hxk : B.repr x k = 0)
    (hyi : B.repr y i ≠ 0) (hyj : B.repr y j = 0) (hyk : B.repr y k ≠ 0) :
    27 / 16 ≤ (b ^ 2) ^ n := by
  obtain ⟨C, hc, hi, hj, hk⟩ := pivot B hij hik hxi hxj hxk hyi hyj hyk
  refine three hvol C ?_ ?_ hy hby hij hik hjk hi hj hk
  · intro l
    rw [hc]
    by_cases hl : l = i
    · simpa [hl] using hx
    · simpa [hl] using hB l
  · intro l
    rw [hc]
    by_cases hl : l = i
    · simpa [hl] using hbx
    · simpa [hl] using hs l

/-- Below the threshold, meeting a supported pair forces containment
in that pair. Thus two distinct two-element supports must be disjoint. -/
theorem shared (hvol : ZLattice.covolume L = 1) (ht : (b ^ 2) ^ n < 27 / 16)
    (B : Basis (Fin n) ℝ (E n)) (hB : ∀ l, B l ∈ L) (hs : ∀ l, ‖B l‖ ≤ b)
    (hx : x ∈ L) (hbx : ‖x‖ ≤ b) (hy : y ∈ L) (hby : ‖y‖ ≤ b)
    (hij : i ≠ j) (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0)
    (hyi : B.repr y i ≠ 0) (hik : i ≠ k) (hjk : j ≠ k) :
    B.repr y k = 0 := by
  by_contra hyk
  have hxk : B.repr x k = 0 := by
    by_contra h
    exact ht.not_ge (three hvol B hB hs hx hbx hij hik hjk hxi hxj h)
  have hyj : B.repr y j = 0 := by
    by_contra h
    exact ht.not_ge (three hvol B hB hs hy hby hij hik hjk hyi h hyk)
  exact ht.not_ge (overlap hvol B hB hs hx hbx hy hby hij hik hjk hxi hxj hxk hyi hyj hyk)

end

end GrossCrossings.Directional.WindowOverlap
