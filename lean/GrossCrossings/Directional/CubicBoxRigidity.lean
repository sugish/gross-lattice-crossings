import GrossCrossings.Directional.CubicBox
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

/-! # Integer changes of frame near the cubic shape

If both Gram matrices lie in a sufficiently small box, every integral
change of frame between them is a signed permutation. No separate
unimodularity hypothesis is needed.
-/

namespace GrossCrossings.Directional.CubicBox

noncomputable section

abbrev ZMat := Matrix (Fin 3) (Fin 3) ℤ

def change (A : Mat) (U : ZMat) : Mat :=
  (U.map (Int.cast : ℤ → ℝ)).transpose * A * (U.map (Int.cast : ℤ → ℝ))

variable {A : Mat} {h : ℝ} {U : ZMat}

private theorem small_sqrt (h1 : 64*h ≤ 1) : Real.sqrt h ≤ 1/8 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

private theorem large_diag (h1 : 64*h ≤ 1) (hA : Box h A) (i : Fin 3) :
    (63:ℝ)/64 ≤ A i i := by
  linarith only [(abs_le.mp (hA.1 i)).1, h1]

private theorem diag_lower (h1 : 64*h ≤ 1) (hA : Box h A) (i : Fin 3) (x : ℝ) :
    63*x^2 ≤ 64*(x * A i i * x) := by
  linarith only [mul_le_mul_of_nonneg_right (large_diag h1 hA i) (sq_nonneg x)]

private theorem off_lower (h1 : 64*h ≤ 1) (hA : Box h A)
    (i j : Fin 3) (hij : i ≠ j) (x y : ℝ) :
    -4 * (x^2+y^2) ≤ 64*(x * A i j * y) := by
  have hab : |x * A i j * y| ≤ |x| * (1/8) * |y| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hA.2 i j hij).trans (small_sqrt h1)) (abs_nonneg _)) (abs_nonneg _)
  have hs : 2 * |x| * |y| ≤ x^2+y^2 := by
    linarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  linarith only [hs, hab, neg_le_abs (x * A i j * y)]

theorem column_sq_lt_two (h1 : 64*h ≤ 1) (hA : Box h A) (hB : Box h (change A U))
    (i : Fin 3) : ∑ j, (U j i)^2 < 2 := by
  let v := fun j => (U j i : ℝ)
  have hu : (change A U) i i ≤ (65:ℝ)/64 := by
    linarith only [(abs_le.mp (hB.1 i)).2, h1]
  have hl : 47 * (∑ j, (v j)^2) ≤ 64 * (change A U) i i := by
    simp only [change, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, v]
    linarith only [diag_lower h1 hA 0 (v 0), diag_lower h1 hA 1 (v 1),
      diag_lower h1 hA 2 (v 2),
      off_lower h1 hA 0 1 (by decide) (v 0) (v 1),
      off_lower h1 hA 0 2 (by decide) (v 0) (v 2),
      off_lower h1 hA 1 0 (by decide) (v 1) (v 0),
      off_lower h1 hA 1 2 (by decide) (v 1) (v 2),
      off_lower h1 hA 2 0 (by decide) (v 2) (v 0),
      off_lower h1 hA 2 1 (by decide) (v 2) (v 1)]
  have hv : ∑ j, (v j)^2 < 2 := by linarith only [hl, hu]
  unfold v at hv
  exact_mod_cast hv

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem standard_column (h1 : 64*h ≤ 1) (hA : Box h A) (hB : Box h (change A U))
    (i : Fin 3) :
    ∃ k : Fin 3, ∃ b : Bool, ∀ j, U j i = if j = k then sign b else 0 := by
  have hsq := column_sq_lt_two h1 hA hB i
  obtain ⟨k, hk⟩ : ∃ k, U k i ≠ 0 := by
    by_contra! hzero
    have he : change A U i i = 0 := by
      simp [change, Matrix.mul_apply, hzero]
    linarith only [he, large_diag h1 hB i]
  have hkpos : 0 < (U k i)^2 := sq_pos_of_ne_zero hk
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hsq
  have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase k, (U j i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨b, hb⟩ : ∃ b : Bool, U k i = sign b := by
    rcases sq_eq_one_iff.mp (show (U k i)^2 = 1 by omega) with hp | hn
    · exact ⟨true, hp⟩
    · exact ⟨false, hn⟩
  refine ⟨k, b, fun j => ?_⟩
  split
  · subst j
    exact hb
  · rename_i hj
    have hj' : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hle : (U j i)^2 ≤ ∑ r ∈ Finset.univ.erase k, (U r i)^2 :=
      Finset.single_le_sum (fun r _ => sq_nonneg (U r i)) hj'
    by_contra hbad
    have := sq_pos_of_ne_zero hbad
    omega

abbrev Label := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

def signedPerm (L : Label) : ZMat :=
  Matrix.of fun j i => if j = L.1 i then sign (L.2 i) else 0

theorem signed_permutation (h1 : 64*h ≤ 1) (hA : Box h A) (hB : Box h (change A U)) :
    ∃ L : Label, U = signedPerm L := by
  choose k b hk using standard_column h1 hA hB
  have hentry (i j : Fin 3) : change A U i j =
      (sign (b i) : ℝ) * A (k i) (k j) * (sign (b j) : ℝ) := by
    simp [change, Matrix.mul_apply, hk, ite_mul, mul_ite]
  have hkinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    have hu := (hB.2 i j hne).trans (small_sqrt h1)
    have hs (x : Bool) : |(sign x : ℝ)| = 1 := by cases x <;> norm_num [sign]
    rw [hentry, hij, abs_mul, abs_mul, hs, hs, mul_one, one_mul] at hu
    linarith only [large_diag h1 hA (k j), (abs_le.mp hu).2]
  refine ⟨(Equiv.ofBijective k (Finite.injective_iff_bijective.mp hkinj), b), ?_⟩
  exact Matrix.ext fun j i => hk i j

theorem card_label : Fintype.card Label = 48 := by
  simp [Label, Fintype.card_perm, Nat.factorial]

theorem at_most_forty_eight (h1 : 64*h ≤ 1) (hA : Box h A)
    (S : Set Mat) (hS : ∀ B ∈ S, Box h B ∧ ∃ U, B = change A U) :
    S.Finite ∧ S.ncard ≤ 48 := by
  let f := fun L : Label => change A (signedPerm L)
  have hsub : S ⊆ f '' Set.univ := by
    intro B hb
    obtain ⟨hB, U, rfl⟩ := hS B hb
    obtain ⟨L, rfl⟩ := signed_permutation h1 hA hB
    exact ⟨L, Set.mem_univ _, rfl⟩
  have hfin := (Set.finite_univ (α := Label)).image f
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  refine (Set.ncard_image_le (f := f) (s := Set.univ)).trans ?_
  simp [Fintype.card_perm, Nat.factorial]

end

end GrossCrossings.Directional.CubicBox
