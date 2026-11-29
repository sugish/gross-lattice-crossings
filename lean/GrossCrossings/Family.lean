import GrossCrossings.FamilyCounts
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Signed first crossings of the two pairs of integral Gross norm forms.
The counts range over all signed integer triples. -/

namespace GrossCrossings.Family

/-- With the flag on, count vectors whose three coordinates have gcd one. -/
def accepted (primitiveOnly : Bool) (x y z : ℤ) : Prop :=
  primitiveOnly = true → (x.natAbs.gcd y.natAbs).gcd z.natAbs = 1

/-- Number of all signed integral vectors of the prescribed norm and content type. -/
noncomputable def repCount (f : Family) (k : ℤ) (primitiveOnly : Bool) (n : ℤ) : ℕ :=
  {v : ℤ × ℤ × ℤ | f.norm k v.1 v.2.1 v.2.2 = n ∧
    accepted primitiveOnly v.1 v.2.1 v.2.2}.ncard

private theorem unit_accepted (flag : Bool) {y z : ℤ} (hy : y = -1 ∨ y = 1) :
    accepted flag 0 y z := by
  rcases hy with rfl | rfl <;> simp [accepted]

private def withZero {α : Type*} : α ↪ ℤ × α :=
  ⟨fun t => (0, t), fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_withZero {α : Type*} {s : Finset α} {x : ℤ} {t : α} :
    (x, t) ∈ s.map withZero ↔ x = 0 ∧ t ∈ s := by
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := Finset.mem_map.mp h
    have hut : u = t := congrArg Prod.snd e
    exact ⟨(congrArg Prod.fst e).symm, hut ▸ hu⟩
  · rintro ⟨rfl, ht⟩
    exact Finset.mem_map.mpr ⟨t, ht, rfl⟩

private noncomputable def axisShell (flag : Bool) (n : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(n+1)) (n+1)).filter
    (fun z => 15*z^2 = n ∧ accepted flag 0 0 z)).map withZero

private theorem mem_axisShell {flag : Bool} {n y z : ℤ} :
    (y,z) ∈ axisShell flag n ↔ y = 0 ∧ 15*z^2 = n ∧ accepted flag 0 0 z := by
  classical
  rw [axisShell, mem_withZero, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hy, _, hz⟩
    exact ⟨hy, hz⟩
  · rintro ⟨hy, hnorm, hflag⟩
    refine ⟨hy, ⟨?_, ?_⟩, hnorm, hflag⟩
    · nlinarith [sq_nonneg (z+1), sq_nonneg z]
    · nlinarith [sq_nonneg (z-1), sq_nonneg z]

/-- Below the first two crossings the shell is a disjoint union of the
common axial shell and the (primitive) nonaxial shell. -/
private theorem count_low (f : Family) (k : ℤ) (flag : Bool) (n : ℤ)
    (hp : 0 < f.p k) (hn : n < f.p k) (hlow : 15*n ≤ 4*f.p k+49) :
    f.repCount k flag n = (axisShell flag n).card +
      (if 15*n = 4*f.p k + f.shellOffset then 2 else 0) := by
  classical
  let a := axisShell flag n
  let b := f.offAxisShell k n
  have hab : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    rintro ⟨y,z⟩ ha hb
    obtain ⟨hy, _⟩ := mem_axisShell.mp ha
    obtain ⟨hu, _⟩ := (f.mem_offAxisShell_iff k n y z hlow).mp hb
    omega
  have heq : {v : ℤ × ℤ × ℤ | f.norm k v.1 v.2.1 v.2.2 = n ∧
      accepted flag v.1 v.2.1 v.2.2} = (↑((a ∪ b).map withZero) : Set _) := by
    ext ⟨x,y,z⟩
    change (f.norm k x y z = n ∧ accepted flag x y z) ↔ (x,y,z) ∈ (a ∪ b).map withZero
    rw [mem_withZero, Finset.mem_union]
    constructor
    · rintro ⟨hv, hf⟩
      have ht := hv.trans_lt hn
      have hx := low_x_eq_zero hp ht
      subst x
      refine ⟨rfl, ?_⟩
      have hy := low_y_cases hp ht
      by_cases h : y = 0
      · subst y
        exact Or.inl (mem_axisShell.mpr ⟨rfl, (f.axis k z).symm.trans hv, hf⟩)
      · exact Or.inr ((f.mem_offAxisShell_iff k n y z hlow).mpr ⟨by tauto, hv⟩)
    · rintro ⟨rfl, ha | hb⟩
      · obtain ⟨rfl, hv, hf⟩ := mem_axisShell.mp ha
        exact ⟨(f.axis k z).trans hv, hf⟩
      · obtain ⟨hy, hv⟩ := (f.mem_offAxisShell_iff k n y z hlow).mp hb
        exact ⟨hv, unit_accepted flag hy⟩
  rw [repCount, heq, Set.ncard_coe_finset, Finset.card_map, Finset.card_union_of_disjoint hab]
  exact congrArg ((a.card + ·)) (f.offAxisShell_card k n hlow)

/-- The norm of a nonzero point is at least 15; an axial point attains it. -/
theorem minimum_fifteen (f : Family) (k : ℤ) (hp : 59 ≤ f.p k) :
    f.norm k 0 0 1 = 15 ∧ ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 15 ≤ f.norm k x y z := by
  constructor
  · simp [f.axis]
  · intro x y z hvec
    by_contra! hnorm
    have hsmall : f.norm k x y z < f.p k := by omega
    have hpos : 0 < f.p k := by omega
    have hx := low_x_eq_zero hpos hsmall
    subst x
    have hy := low_y_cases hpos hsmall
    have hq := f.binary_identity k y z
    rcases hy with rfl | rfl | rfl
    · norm_num at hq
      nlinarith [sq_nonneg (15*z + f.s*(-1))]
    · rw [f.axis] at hnorm
      have hz : z ≠ 0 := by simpa using hvec
      have hz2 := (sq_pos_of_ne_zero hz)
      omega
    · norm_num at hq
      nlinarith [sq_nonneg (15*z + f.s)]

/-- Signed count of A minus B. The integer subtraction keeps both signs. -/
noncomputable def difference (a b : Family) (k : ℤ) (flag : Bool) (n : ℤ) : ℤ :=
  (a.repCount k flag n : ℤ) - (b.repCount k flag n : ℤ)

/-- The first positive and negative signed counts, their actual values,
and the absence of either sign before its first index. -/
def ExactFirstCrossings (d : ℤ → ℤ) (pos neg : ℤ) : Prop :=
  d pos = 2 ∧ d neg = -2 ∧ (∀ n < pos, d n ≤ 0) ∧ (∀ n < neg, 0 ≤ d n)

private theorem exact_of_profile {d : ℤ → ℤ} {pos neg : ℤ} (hlt : pos < neg)
    (h : ∀ n ≤ neg, d n = (if n = pos then 2 else 0) - (if n = neg then 2 else 0)) :
    ExactFirstCrossings d pos neg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hlt.ne] using h pos hlt.le
  · simpa [hlt.ne'] using h neg le_rfl
  · intro n hn
    rw [h n (by omega), if_neg (by omega), if_neg (by omega)]
    decide
  · intro n hn
    rw [h n hn.le, if_neg (show n ≠ neg by omega)]
    split <;> decide

private theorem difference_low (a b : Family) (k : ℤ) (flag : Bool) (n : ℤ)
    (hp : 0 < a.p k) (hn : n < a.p k) (hlow : 15*n ≤ 4*a.p k+49)
    (heq : b.p k = a.p k) :
    difference a b k flag n = (if 15*n = 4*a.p k+a.shellOffset then 2 else 0) -
      (if 15*n = 4*a.p k+b.shellOffset then 2 else 0) := by
  unfold difference
  rw [count_low a k flag n hp hn hlow,
    count_low b k flag n (heq ▸ hp) (heq ▸ hn) (heq ▸ hlow), heq]
  split <;> split <;> push_cast <;> omega

/-- First positive and negative for p = 15k − 1, both unrestricted and primitive.
The indices 4k and 4k + 3 are (4p + 4)/15 and (4p + 49)/15. -/
theorem first_crossings_mod14 (k : ℤ) (hp : 59 ≤ 15*k-1) (primitiveOnly : Bool) :
    ExactFirstCrossings (difference .a14 .b14 k primitiveOnly) (4*k) (4*k+3) := by
  apply exact_of_profile (by omega)
  intro n hn
  rw [difference_low .a14 .b14 k primitiveOnly n (by change 0 < 15*k-1; omega)
    (by change n < 15*k-1; omega) (by change 15*n ≤ 4*(15*k-1)+49; omega) rfl]
  simp only [p, shellOffset]
  simp only [show (15*n = 4*(15*k-1)+4) ↔ n = 4*k by omega,
    show (15*n = 4*(15*k-1)+49) ↔ n = 4*k+3 by omega]

/-- First positive and negative for p = 15k − 4, both unrestricted and primitive.
The indices 4k − 1 and 4k are (4p + 1)/15 and (4p + 16)/15. -/
theorem first_crossings_mod11 (k : ℤ) (hp : 59 ≤ 15*k-4) (primitiveOnly : Bool) :
    ExactFirstCrossings (difference .a11 .b11 k primitiveOnly) (4*k-1) (4*k) := by
  apply exact_of_profile (by omega)
  intro n hn
  rw [difference_low .a11 .b11 k primitiveOnly n (by change 0 < 15*k-4; omega)
    (by change n < 15*k-4; omega) (by change 15*n ≤ 4*(15*k-4)+49; omega) rfl]
  simp only [p, shellOffset]
  simp only [show (15*n = 4*(15*k-4)+1) ↔ n = 4*k-1 by omega,
    show (15*n = 4*(15*k-4)+16) ↔ n = 4*k by omega]

/-- Discriminant form of the first row of Proposition 6.1. -/
theorem first_crossings_at_residue14 (p : ℤ) (hp : 59 ≤ p) (hr : p % 15 = 14)
    (primitiveOnly : Bool) :
    ExactFirstCrossings (difference .a14 .b14 ((p+1)/15) primitiveOnly)
      ((4*p+4)/15) ((4*p+49)/15) := by
  have h := first_crossings_mod14 ((p+1)/15) (by omega) primitiveOnly
  rwa [show (4*p+4)/15 = 4*((p+1)/15) by omega,
    show (4*p+49)/15 = 4*((p+1)/15)+3 by omega]

/-- Discriminant form of the second row of Proposition 6.1. -/
theorem first_crossings_at_residue11 (p : ℤ) (hp : 59 ≤ p) (hr : p % 15 = 11)
    (primitiveOnly : Bool) :
    ExactFirstCrossings (difference .a11 .b11 ((p+4)/15) primitiveOnly)
      ((4*p+1)/15) ((4*p+16)/15) := by
  have h := first_crossings_mod11 ((p+4)/15) (by omega) primitiveOnly
  rwa [show (4*p+1)/15 = 4*((p+4)/15)-1 by omega,
    show (4*p+16)/15 = 4*((p+4)/15) by omega]

end GrossCrossings.Family
