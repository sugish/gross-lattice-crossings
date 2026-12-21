import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option

/-!
# Minors of a matrix supported on few directions modulo a scalar

When every column is a combination of the same `k` vectors modulo
`P`, each `j`-minor is divisible by `P^(j-k)`. For the marked-point
application `k = 1`. Primality and inverses modulo `P` are unnecessary.
The expansion works for arbitrary alternating forms over a commutative
semiring. Repeated choices of a direction produce zero by alternation.
-/

namespace GrossCrossings.Directional.MarkedDeterminant

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the chosen directions are distinct, at least `j-k` places must
use the remainder term (recorded as `none`). -/
private theorem count_remainders (f : ι → Option κ)
    (hf : ∀ i j k, f i = some k → f j = some k → i = j) :
    Fintype.card ι - Fintype.card κ ≤ (univ.filter fun i => f i = none).card := by
  classical
  have hi : (univ.filter fun i => f i ≠ none).card ≤ (univ.image (@some κ)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
      exact mem_image.mpr ⟨k, mem_univ _, hk.symm⟩
    · intro i hi j _ he
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
      exact hf i j k hk (he.symm.trans hk)
  have hb := hi.trans card_image_le
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => f i = none)
  rw [card_univ] at hb hc
  change (univ.filter fun i => ¬f i = none).card ≤ Fintype.card κ at hb
  omega

/-- An alternating form of arity `j` must pick up at least `j-k` factors
of `p` when its inputs have the displayed decomposition into `k` shared
directions and `p` times a remainder. -/
theorem alternating_dvd {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (D : M [⋀^ι]→ₗ[R] R) (p : R) (v : ι → M) (u : κ → M) (c : ι → κ → R) :
    p ^ (Fintype.card ι - Fintype.card κ) ∣
      D (fun i => p • v i + ∑ k, c i k • u k) := by
  classical
  let b : ι → Option κ → R := fun i x => x.elim p (c i)
  let w : ι → Option κ → M := fun i x => x.elim (v i) u
  let g : ι → Option κ → M := fun i x => b i x • w i x
  have he (i : ι) : p • v i + ∑ k, c i k • u k = ∑ x, g i x := by
    rw [Fintype.sum_option]
    rfl
  rw [show (fun i => p • v i + ∑ k, c i k • u k) = (fun i => ∑ x, g i x) from funext he]
  change _ ∣ D.toMultilinearMap (fun i => ∑ x, g i x)
  rw [D.toMultilinearMap.map_sum (α := fun _ => Option κ) g]
  apply dvd_sum
  intro f _
  change _ ∣ D (fun i => b i (f i) • w i (f i))
  rw [D.map_smul_univ (fun i => b i (f i)) (fun i => w i (f i)), smul_eq_mul]
  by_cases hf : ∀ i j k, f i = some k → f j = some k → i = j
  · let S := univ.filter fun i => f i = none
    have hp : (∏ i ∈ S, b i (f i)) = p ^ S.card := by
      rw [← prod_const]
      refine prod_congr rfl (fun i hi => ?_)
      rw [(mem_filter.mp hi).2]
      rfl
    apply dvd_mul_of_dvd_left
    refine (pow_dvd_pow p (count_remainders f hf)).trans ?_
    rw [← hp]
    exact prod_dvd_prod_of_subset S univ _ (subset_univ _)
  · push Not at hf
    obtain ⟨i, j, k, hi, hj, hij⟩ := hf
    have h : w i (f i) = w j (f j) := by rw [hi, hj]; rfl
    rw [D.map_eq_zero_of_eq _ h hij, mul_zero]
    exact dvd_zero _

variable {r s : Type*} {j : ℕ}

/-- Choose any rows and columns. The same `k` directions work in every
projection. This includes minors with repeated indices and `j = 0`. -/
theorem minor_dvd {R : Type*} [CommRing R] (A : Matrix r s R) (p : R)
    (u : κ → r → R) (c : s → κ → R)
    (h : ∀ i j, ∃ z, A i j = p * z + ∑ k, c j k * u k i)
    (rows : Fin j → r) (cols : Fin j → s) :
    p ^ (j - Fintype.card κ) ∣ (A.submatrix rows cols).det := by
  choose v hv using h
  let D := (detRowAlternating : (Fin j → R) [⋀^Fin j]→ₗ[R] R)
  let B : Fin j → Fin j → R := fun i l => v (rows l) (cols i)
  let U : κ → Fin j → R := fun k l => u k (rows l)
  have hA : (A.submatrix rows cols)ᵀ =
      (fun i => p • B i + ∑ k, c (cols i) k • U k) := by
    ext i l
    simp only [transpose_apply, submatrix_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    exact hv _ _
  rw [← det_transpose]
  change _ ∣ D (A.submatrix rows cols)ᵀ
  rw [hA]
  have hd := alternating_dvd D p B U (c ∘ cols)
  rw [Fintype.card_fin] at hd
  exact hd

/-- Marked integer columns with common direction modulo `P` satisfy
this divisibility for *every* minor, including projections away from
the first row. -/
theorem minor_dvd_of_modEq (A : Matrix r s ℤ) {P : ℤ} (a : r → ℤ) (c : s → ℤ)
    (h : ∀ i l, A i l ≡ a i * c l [ZMOD P]) (rows : Fin j → r) (cols : Fin j → s) :
    P ^ (j - 1) ∣ (A.submatrix rows cols).det := by
  have h' : ∀ i l, ∃ z : ℤ, A i l = P * z + ∑ _k : Unit, c l * a i := by
    intro i l
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (h i l).symm
    refine ⟨z, ?_⟩
    rw [Fintype.sum_unique, mul_comm (c l), ← hz, sub_add_cancel]
  simpa using minor_dvd A P (fun _k : Unit => a) (fun l _ => c l) h' rows cols

/-- The residue-class formulation does not require a choice of integer lifts. -/
theorem minor_dvd_of_zmod (A : Matrix r s ℤ) {P : ℕ} (a : r → ZMod P) (c : s → ZMod P)
    (h : ∀ i l, (A i l : ZMod P) = a i * c l) (rows : Fin j → r) (cols : Fin j → s) :
    (P : ℤ) ^ (j - 1) ∣ (A.submatrix rows cols).det := by
  refine minor_dvd_of_modEq A (fun i => (a i).cast) (fun l => (c l).cast) ?_ rows cols
  intro i l
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, ZMod.intCast_zmod_cast,
    ZMod.intCast_zmod_cast, h]

/-- Extract a nonzero minor from a fixed independent column tuple. -/
theorem rows_nonzero [Finite r] {K : Type*} [Field K] (B : Matrix r (Fin j) K)
    (hi : LinearIndependent K B.col) :
    ∃ rows : Fin j ↪ r, (B.submatrix rows id).det ≠ 0 := by
  let : Fintype r := Fintype.ofFinite r
  obtain ⟨ι', a, ha, hs, hb⟩ := exists_linearIndependent' K B.row
  let : Fintype ι' := Fintype.ofInjective a ha
  have hc : Fintype.card ι' = j := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hb, Set.finrank, hs,
      ← B.rank_eq_finrank_span_row, B.rank_eq_finrank_span_cols,
      ← show Fintype.card (Fin j) =
        Module.finrank K (Submodule.span K (Set.range B.col)) from
          linearIndependent_iff_card_eq_finrank_span.mp hi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  rw [← nonsingular_iff_det_ne_zero, ← linearIndependent_row_iff]
  exact hb.comp e e.injective

/-- The Leibniz bound allows a different height for every column. -/
theorem det_height (B : Matrix (Fin j) (Fin j) ℤ) (H : Fin j → ℕ)
    (hB : ∀ i l, (B i l).natAbs ≤ H l) : B.det.natAbs ≤ j.factorial * ∏ l, H l := by
  let N : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin j), ∏ l, H l := by
      refine sum_le_sum (fun σ _ => ?_)
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
      change N (∏ l, B (σ l) l) ≤ _
      rw [map_prod]
      exact prod_le_prod' (fun l _ => hB _ l)
    _ = j.factorial * ∏ l, H l := by simp [Fintype.card_perm]

/-- The height obstruction for any fixed tuple of rationally independent
integer columns with a common marked direction modulo `P`. -/
theorem independent_height [Finite r] (A : Matrix r (Fin j) ℤ) {P : ℕ}
    (a : r → ZMod P) (c : Fin j → ZMod P)
    (h : ∀ i l, (A i l : ZMod P) = a i * c l)
    (hi : LinearIndependent ℚ (A.map (fun z => (z : ℚ))).col)
    (H : Fin j → ℕ) (hA : ∀ i l, (A i l).natAbs ≤ H l) :
    P ^ (j - 1) ≤ j.factorial * ∏ l, H l := by
  obtain ⟨rows, hne⟩ := rows_nonzero _ hi
  have hdet : (A.submatrix rows id).det ≠ 0 := by
    intro hzero
    apply hne
    change ((A.submatrix rows id).map (fun z => (z : ℚ))).det = 0
    rw [← Int.cast_det, hzero, Int.cast_zero]
  have hd := Int.natAbs_dvd_natAbs.mpr (minor_dvd_of_zmod A a c h rows id)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) hd).trans
    (det_height _ H (fun i l => hA (rows i) l))

end GrossCrossings.Directional.MarkedDeterminant
