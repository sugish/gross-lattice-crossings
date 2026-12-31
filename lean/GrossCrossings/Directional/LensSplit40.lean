import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Splitting a vanishing coordinatewise product

If each coordinate has a zero factor and the two zero counts fit into
the number of coordinates, each coordinate has exactly one zero factor.
The selected vector then vanishes and all complementary factors are nonzero.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSplit40

open scoped Classical

variable {I : Type*} {S : Finset I} {a b : I → ℂ}

def piece (S : Finset I) (a b : I → ℂ) (i : I) : ℂ :=
  if i ∈ S then a i else b i

def cofactor (S : Finset I) (a b : I → ℂ) (i : I) : ℂ :=
  if i ∈ S then b i else a i

theorem piece_mul_cofactor (S : Finset I) (a b : I → ℂ) :
    piece S a b * cofactor S a b = a * b := by
  funext i
  by_cases h : i ∈ S <;> simp [piece, cofactor, h, mul_comm]

/-- The identity also holds for families, before evaluation at any point. -/
theorem family_mul {X : Type*} (S : Finset I) (a b : X → I → ℂ) :
    (fun x => piece S (a x) (b x)) * (fun x => cofactor S (a x) (b x)) = a * b :=
  funext fun x => piece_mul_cofactor S (a x) (b x)

theorem piece_eq_zero_iff :
    piece S a b = 0 ↔ (∀ i ∈ S, a i = 0) ∧ (∀ i ∉ S, b i = 0) := by
  constructor
  · intro h
    constructor <;> intro i hi <;> simpa [piece, hi] using congrFun h i
  · rintro ⟨ha, hb⟩
    funext i
    by_cases hi : i ∈ S
    · simpa [piece, hi] using ha i hi
    · simpa [piece, hi] using hb i hi

theorem mul_eq_zero_of_piece (h : piece S a b = 0) : a * b = 0 := by
  rw [← piece_mul_cofactor S, h, zero_mul]

theorem cofactor_ne (h : piece S a b = 0) (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) (i : I) :
    cofactor S a b i ≠ 0 := by
  obtain ⟨ha, hb⟩ := piece_eq_zero_iff.mp h
  by_cases hi : i ∈ S
  · rw [cofactor, if_pos hi]
    exact (hn i).resolve_left (not_not.mpr (ha i hi))
  · rw [cofactor, if_neg hi]
    exact (hn i).resolve_right (not_not.mpr (hb i hi))

variable [Fintype I]

def zeros (a : I → ℂ) : Finset I := Finset.univ.filter (fun i => a i = 0)

@[simp] theorem mem_zeros {i : I} : i ∈ zeros a ↔ a i = 0 := by simp [zeros]

theorem union_univ (h : ∀ i, a i * b i = 0) :
    zeros a ∪ zeros b = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_zeros, Finset.mem_univ, iff_true]
  exact mul_eq_zero.mp (h i)

theorem piece_zeros (h : ∀ i, a i * b i = 0) : piece (zeros a) a b = 0 := by
  apply piece_eq_zero_iff.mpr
  exact ⟨fun _ hi => mem_zeros.mp hi,
    fun i hi => (mul_eq_zero.mp (h i)).resolve_left (mt mem_zeros.mpr hi)⟩

theorem piece_eq_zero_iff_eq (h : ∀ i, a i * b i = 0)
    (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    piece S a b = 0 ↔ S = zeros a := by
  constructor
  · intro hp
    obtain ⟨ha, hb⟩ := piece_eq_zero_iff.mp hp
    ext i
    rw [mem_zeros]
    refine ⟨ha i, fun hi => ?_⟩
    by_contra hi'
    exact (hn i).elim (fun h₁ => h₁ hi) (fun h₂ => h₂ (hb i hi'))
  · rintro rfl
    exact piece_zeros h

theorem unique_piece (h : ∀ i, a i * b i = 0) (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃! S : Finset I, piece S a b = 0 :=
  ⟨zeros a, piece_zeros h, fun _ hp => (piece_eq_zero_iff_eq h hn).mp hp⟩

theorem prod_cofactor_ne (h : piece S a b = 0) (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∏ i, cofactor S a b i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => cofactor_ne h hn i

/-- A bound on the sum of the zero counts alone excludes double zeros. -/
theorem count (h : ∀ i, a i * b i = 0)
    (hc : (zeros a).card + (zeros b).card ≤ Fintype.card I) :
    Disjoint (zeros a) (zeros b) ∧
    (zeros a).card + (zeros b).card = Fintype.card I ∧
    ∀ i, a i ≠ 0 ∨ b i ≠ 0 := by
  have ht := Finset.card_union_add_card_inter (zeros a) (zeros b)
  rw [union_univ h, Finset.card_univ] at ht
  have he : (zeros a).card + (zeros b).card = Fintype.card I := by omega
  have hd : Disjoint (zeros a) (zeros b) := by
    rw [← Finset.card_union_eq_card_add_card, union_univ h, Finset.card_univ, he]
  refine ⟨hd, he, fun i => ?_⟩
  by_cases hi : a i = 0
  · exact Or.inr (fun hb => Finset.disjoint_left.mp hd (mem_zeros.mpr hi) (mem_zeros.mpr hb))
  · exact Or.inl hi

/-- Every dimension bound is attained. The partition is unique even
before imposing any condition on its complementary factors. -/
theorem sharp {d₁ d₂ : ℕ} (h : ∀ i, a i * b i = 0)
    (h₁ : 2 * (zeros a).card ≤ d₁) (h₂ : 2 * (zeros b).card ≤ d₂)
    (hd : d₁ + d₂ ≤ 2 * Fintype.card I) :
    Disjoint (zeros a) (zeros b) ∧
    d₁ = 2 * (zeros a).card ∧ d₂ = 2 * (zeros b).card ∧
    d₁ + d₂ = 2 * Fintype.card I ∧
    (∃! S : Finset I, (∀ i ∈ S, a i = 0) ∧ (∀ i ∉ S, b i = 0)) ∧
    ∀ S : Finset I, piece S a b = 0 → ∀ i, cofactor S a b i ≠ 0 := by
  obtain ⟨hj, he, hn⟩ := count h (by omega)
  refine ⟨hj, by omega, by omega, by omega, ?_, fun _ hp => cofactor_ne hp hn⟩
  exact ⟨zeros a, piece_eq_zero_iff.mp (piece_zeros h),
    fun _ hp => (piece_eq_zero_iff_eq h hn).mp (piece_eq_zero_iff.mpr hp)⟩

#print axioms piece_mul_cofactor
#print axioms family_mul
#print axioms mul_eq_zero_of_piece
#print axioms unique_piece
#print axioms prod_cofactor_ne
#print axioms count
#print axioms sharp

end GrossCrossings.Directional.LensSplit40
