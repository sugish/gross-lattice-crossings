import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Translation and negation of the integral lines cut out by a fixed
vector in a ternary quadratic lattice.  The shell counts here count vectors
with both signs. -/

namespace GrossCrossings.Lines

abbrev Vec := Fin 3 → ℤ

/-- Integer Gram form, distinguished vector, and finite representation shells. -/
structure Datum where
  form : LinearMap.BilinForm ℤ Vec
  symm : ∀ x y, form x y = form y x
  v : Vec
  finiteShell : ∀ n : ℤ, Finite {x : Vec // form x x = n}

/-- A symmetric integral Gram form with a coordinate bound
for each norm shell gives the finite sets in the line argument. -/
def Datum.ofBounds (G : LinearMap.BilinForm ℤ Vec) (hG : ∀ x y, G x y = G y x) (v : Vec)
    (bounded : ∀ n : ℤ, ∃ C : ℤ, ∀ x : Vec, G x x = n →
      ∀ i, x i ∈ Set.Icc (-C) C) : Datum where
  form := G
  symm := hG
  v := v
  finiteShell n := by
    obtain ⟨C, hC⟩ := bounded n
    let embed (x : {x : Vec // G x x = n}) :
        Fin 3 → Set.Icc (-C) C := fun i => ⟨x.1 i, hC _ x.2 i⟩
    apply Finite.of_injective embed
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)

/-- Cauchy's inequality over the integers, obtained by expanding the norm
of an integral vector rather than passing to a real vector space. -/
theorem gram_cauchy (G : LinearMap.BilinForm ℤ Vec) (hs : ∀ x y, G x y = G y x)
    (hp : ∀ x : Vec, x ≠ 0 → 0 < G x x) (x y : Vec) :
    (G x y)^2 ≤ G x x * G y y := by
  by_cases hx : x = 0
  · simp [hx]
  have nonneg (z : Vec) : 0 ≤ G z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp z hz).le
  have h := nonneg (G x x • y + (-(G x y)) • x)
  have hexpand : G (G x x • y + (-(G x y)) • x) (G x x • y + (-(G x y)) • x)
      = G x x * (G x x * G y y - (G x y)^2) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs y x]
    ring
  rw [hexpand] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (hp x hx))

/-- In particular any positive definite symmetric ternary integral Gram
form has finite shells.  The three integral pairings with a basis are
bounded on each shell, and separate its points by positive definiteness. -/
noncomputable def Datum.ofPositive (G : LinearMap.BilinForm ℤ Vec)
    (hs : ∀ x y, G x y = G y x) (hp : ∀ x : Vec, x ≠ 0 → 0 < G x x)
    (v : Vec) : Datum where
  form := G
  symm := hs
  v := v
  finiteShell n := by
    let b := Pi.basisFun ℤ (Fin 3)
    let C (i : Fin 3) := G (b i) (b i) * n + 1
    let embed (x : {x : Vec // G x x = n}) (i : Fin 3) : Set.Icc (-C i) (C i) :=
      ⟨G x.1 (b i), by
        have h := gram_cauchy G hs hp (b i) x.1
        rw [hs (b i) x.1, x.2] at h
        constructor
        · dsimp [C]; nlinarith [sq_nonneg (2 * G x.1 (b i) + 1)]
        · dsimp [C]; nlinarith [sq_nonneg (2 * G x.1 (b i) - 1)]⟩
    apply Finite.of_injective embed
    intro x y h
    have hmap : G x.1 = G y.1 := b.ext fun i =>
      congrArg (fun z : Set.Icc (-C i) (C i) => (z : ℤ)) (congrFun h i)
    apply Subtype.ext
    by_contra hne
    have hzero : G (x.1 - y.1) (x.1 - y.1) = 0 := by
      have hz : G (x.1 - y.1) = 0 := by rw [map_sub, hmap, sub_self]
      rw [hz]; rfl
    exact (ne_of_gt (hp _ (sub_ne_zero.mpr hne))) hzero

def Datum.Q (D : Datum) (x : Vec) : ℤ := D.form x x
def Datum.A (D : Datum) (x : Vec) : ℤ := D.form D.v x
def Datum.d (D : Datum) : ℤ := D.Q D.v

abbrev Shell (D : Datum) (n : ℤ) := {x : Vec // D.Q x = n}
abbrev Slice (D : Datum) (n a : ℤ) := {x : Vec // D.Q x = n ∧ D.A x = a}

instance (D : Datum) (n : ℤ) : Finite (Shell D n) := D.finiteShell n
instance (D : Datum) (n a : ℤ) : Finite (Slice D n a) :=
  Finite.of_injective (fun x : Slice D n a => (⟨x.1, x.2.1⟩ : Shell D n))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Shell D n => z.1) h))

noncomputable def shellCount (D : Datum) (n : ℤ) : ℕ := Nat.card (Shell D n)
noncomputable def sliceCount (D : Datum) (n a : ℤ) : ℕ := Nat.card (Slice D n a)

theorem shellCount_pos_iff (D : Datum) (n : ℤ) :
    0 < shellCount D n ↔ ∃ x : Vec, D.Q x = n := by
  classical
  let _ := Fintype.ofFinite (Shell D n)
  simp [shellCount, Nat.card_eq_fintype_card, Fintype.card_pos_iff, Shell]

@[simp] theorem Q_neg (D : Datum) (x : Vec) : D.Q (-x) = D.Q x := by
  simp [Datum.Q]

@[simp] theorem A_neg (D : Datum) (x : Vec) : D.A (-x) = -D.A x := by
  simp [Datum.A]

theorem A_shift (D : Datum) (x : Vec) (k : ℤ) :
    D.A (x + k • D.v) = D.A x + k * D.d := by
  simp only [Datum.A, Datum.d, Datum.Q, map_add, map_smul, smul_eq_mul]

theorem Q_shift (D : Datum) (x : Vec) (k : ℤ) :
    D.Q (x + k • D.v) = D.Q x + 2*k*D.A x + k^2*D.d := by
  simp only [Datum.Q, Datum.A, Datum.d, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, D.symm x D.v]
  ring

/-- In the individual coset x + ℤv, an integer t is the axial coordinate
of exactly one vector precisely when t is congruent to A(x) modulo d. -/
theorem unique_coset_representative (D : Datum) (hd : D.d ≠ 0) (x : Vec) (t : ℤ) :
    (∃! w : Vec, (∃ k : ℤ, w = x + k • D.v) ∧ D.A w = t) ↔ D.d ∣ t - D.A x := by
  constructor
  · rintro ⟨w, ⟨⟨k,rfl⟩,hA⟩, _⟩
    rw [A_shift] at hA
    exact ⟨k, by linarith only [hA, mul_comm k D.d]⟩
  · rintro ⟨k,hk⟩
    refine ⟨x + k • D.v, ⟨⟨k,rfl⟩, ?_⟩, ?_⟩
    · rw [A_shift]; linarith only [hk, mul_comm k D.d]
    · rintro w ⟨⟨j,rfl⟩,hj⟩
      rw [A_shift] at hj
      have hmul : j * D.d = k * D.d := by linarith only [hk, hj, mul_comm k D.d]
      rw [mul_right_cancel₀ hd hmul]

/-- A slice is a set of representatives of the lines with a given tag.
Moving from the inner product a to a+k*d selects a different representative
on each of exactly the same lines. -/
def shiftEquiv (D : Datum) (n a k : ℤ) :
    Slice D n a ≃ Slice D (n + 2*k*a + k^2*D.d) (a + k*D.d) where
  toFun x := ⟨x.1 + k • D.v, by rw [Q_shift, x.2.1, x.2.2], by rw [A_shift, x.2.2]⟩
  invFun x := ⟨x.1 + (-k) • D.v, by rw [Q_shift, x.2.1, x.2.2]; ring,
    by rw [A_shift, x.2.2]; ring⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- Negation exchanges a residue and its negative. -/
def negEquiv (D : Datum) (n a : ℤ) : Slice D n a ≃ Slice D n (-a) where
  toFun x := ⟨-x.1, by rw [Q_neg, x.2.1], by rw [A_neg, x.2.2]⟩
  invFun x := ⟨-x.1, by rw [Q_neg, x.2.1], by rw [A_neg, x.2.2, neg_neg]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- The common inner-product magnitude on a shell is supplied by the
congruence modulo the ramified prime. -/
def UniqueAbs (D : Datum) (n a : ℤ) : Prop :=
  ∀ x : Vec, D.Q x = n → D.A x = a ∨ D.A x = -a

private def zeroSliceEquiv (D : Datum) (n : ℤ) (h : UniqueAbs D n 0) :
    Shell D n ≃ Slice D n 0 where
  toFun x := ⟨x.1, x.2, by simpa using h x.1 x.2⟩
  invFun x := ⟨x.1, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def splitShell (D : Datum) (n a : ℤ) (ha : a ≠ 0) (h : UniqueAbs D n a) :
    Shell D n ≃ Slice D n a ⊕ Slice D n (-a) where
  toFun x := if hx : D.A x.1 = a then Sum.inl ⟨x.1, x.2, hx⟩ else
    Sum.inr ⟨x.1, x.2, (h x.1 x.2).resolve_left hx⟩
  invFun := Sum.elim (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, x.2.1⟩)
  left_inv x := by by_cases hx : D.A x.1 = a <;> simp [hx]
  right_inv x := by
    rcases x with x | x
    · simp [x.2.2]
    · have hx : D.A x.1 ≠ a := by rw [x.2.2]; omega
      simp [hx]

theorem shellCount_eq (D : Datum) (n a : ℤ) (h : UniqueAbs D n a) :
    shellCount D n = (if a = 0 then 1 else 2) * sliceCount D n a := by
  by_cases ha : a = 0
  · subst a
    simpa [shellCount, sliceCount] using Nat.card_congr (zeroSliceEquiv D n h)
  · have he := Nat.card_congr (splitShell D n a ha h)
    have hn := Nat.card_congr (negEquiv D n a)
    simpa [shellCount, sliceCount, ha, Nat.card_sum, ← hn, two_mul] using he

/-- A discrepancy at one shell propagates along every translated slice
whose inner products are unique up to sign in the two lattices. -/
theorem propagate_strict (D E : Datum) (n₀ n a₀ a k : ℤ)
    (hd : E.d = D.d) (ha : 0 < a)
    (hs : a = a₀ + k*D.d) (hn : n = n₀ + 2*k*a₀ + k^2*D.d)
    (hD₀ : UniqueAbs D n₀ a₀) (hE₀ : UniqueAbs E n₀ a₀)
    (hD : UniqueAbs D n a) (hE : UniqueAbs E n a)
    (hcount : shellCount E n₀ < shellCount D n₀) :
    shellCount E n < shellCount D n := by
  have hsD : sliceCount D n₀ a₀ = sliceCount D n a := by
    rw [hn, hs]; exact Nat.card_congr (shiftEquiv D n₀ a₀ k)
  have hsE : sliceCount E n₀ a₀ = sliceCount E n a := by
    rw [hn, hs, ← hd]; exact Nat.card_congr (shiftEquiv E n₀ a₀ k)
  rw [shellCount_eq D n₀ a₀ hD₀, shellCount_eq E n₀ a₀ hE₀, hsD, hsE] at hcount
  rw [shellCount_eq D n a hD, shellCount_eq E n a hE, if_neg (ne_of_gt ha)]
  split at hcount <;> omega

end GrossCrossings.Lines
