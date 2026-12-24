import GrossCrossings.Directional.WindowWeisner

/-!
# Induction on intervals of the reverse span poset

The geometric hypotheses involve only ranks and existence of covers.
No sign or numerical bound on a subinterval is assumed.
-/

namespace GrossCrossings.Directional.WindowInduction

open Finset IncidenceAlgebra

variable {P : Type*} [SemilatticeInf P] [OrderBot P]
    [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

def score (r : P → ℕ) (j : ℕ) (a b : P) : ℤ :=
  ∑ y ∈ univ.filter (fun y => y ≤ b ∧ j ≤ r y), mu ℤ a y

def other (a b e : P) := (univ.filter fun x => x ≤ b ∧ x ⊓ e = a).erase a

def Step (r : P → ℕ) (a b e : P) : Prop :=
  a ≤ e ∧ e ≤ b ∧ r e = r b + 1 ∧ (other a b e).Nonempty ∧
    ∀ x ∈ other a b e, r x + 1 = r a

private theorem point (a b e y : P) (hy : y ≤ b) :
    ∑ x ∈ univ.filter (fun x => x ≤ b ∧ x ⊓ e = a), mu ℤ x y =
      if y ≤ e then mu ℤ a y else 0 := by
  let f := fun z : P => if z ≤ e then mu ℤ a z else 0
  let g := fun z : P => if a = z ⊓ e then (1 : ℤ) else 0
  have hg : ∀ z, g z = ∑ x ∈ Iic z, f x := by
    intro z
    unfold g f
    rw [← sum_filter, ← sum_Icc_mu_right (𝕜 := ℤ) a (z ⊓ e)]
    refine sum_subset ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Icc.mp hx
      exact mem_filter.mpr ⟨mem_Iic.mpr (le_inf_iff.mp h).1, (le_inf_iff.mp h).2⟩
    · intro x hx h
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact apply_eq_zero_of_not_le
        (fun h3 => h (mem_Icc.mpr ⟨h3, le_inf (mem_Iic.mp h1) h2⟩)) _
  have hm := moebius_inversion_bot f g hg y
  change _ = f y
  rw [hm, sum_filter]
  unfold g
  rw [show (Iic y) = univ.filter (fun x => x ≤ y) by ext; simp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ≤ y
  · simp [h, h.trans hy, eq_comm]
  · simp [h, apply_eq_zero_of_not_le h]

theorem recurrence (r : P → ℕ) (j : ℕ) {a b e : P} (ha : a ≤ e) (he : e ≤ b) :
    score r j a b = score r j a e - ∑ x ∈ other a b e, score r j x b := by
  have h : a ∈ univ.filter (fun x => x ≤ b ∧ x ⊓ e = a) :=
    mem_filter.mpr ⟨mem_univ _, ha.trans he, inf_eq_left.mpr ha⟩
  rw [eq_sub_iff_add_eq, other, add_sum_erase _ (fun x => score r j x b) h]
  unfold score
  rw [sum_comm]
  have hu : univ.filter (fun y => y ≤ e ∧ j ≤ r y) =
      (univ.filter fun y => y ≤ b ∧ j ≤ r y).filter (fun y => y ≤ e) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun p => ⟨⟨p.1.trans he, p.2⟩, p.1⟩, fun p => ⟨p.2, p.1.2⟩⟩
  rw [hu, sum_filter (p := fun y => y ≤ e)]
  exact sum_congr rfl fun y hy => point a b e y (mem_filter.mp hy).2.1

variable {r : P → ℕ}

omit [OrderBot P] in
theorem high (hr : StrictAnti r) {a b : P} (hab : a ≤ b) :
    score r (r a) a b = 1 := by
  unfold score
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _, hab, le_rfl⟩)]
  · exact mu_self ..
  · intro y hy hya
    exact apply_eq_zero_of_not_le (fun ha =>
      (hr (lt_of_le_of_ne ha hya.symm)).not_ge (mem_filter.mp hy).2.2) _

omit [OrderBot P] in
theorem low (hr : StrictAnti r) {a b : P} (hab : a < b) :
    score r (r b) a b = 0 := by
  unfold score
  have hm := sum_Icc_mu_right (𝕜 := ℤ) a b
  rw [if_neg hab.ne] at hm
  rw [← hm]
  symm
  refine sum_subset ?_ ?_
  · intro y hy
    have h := (mem_Icc.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, h, hr.antitone h⟩
  · intro y hy hn
    exact apply_eq_zero_of_not_le
      (fun h => hn (mem_Icc.mpr ⟨h, (mem_filter.mp hy).2.1⟩)) _

def Bound (r : P → ℕ) (a b : P) (j : ℕ) : Prop :=
  ((r a - r b - 1).choose (j - r b - 1) : ℤ) ≤ (-1 : ℤ)^(r a - j) * score r j a b

theorem gain (hr : StrictAnti r) {a b e : P} {j : ℕ} (hs : Step r a b e)
    (hj : r b < j) (hj' : j < r a)
    (hq : r e < j → Bound r a e j)
    (hx : ∀ x ∈ other a b e, Bound r x b j) :
    ((r a - r b - 1).choose (j - r b - 1) : ℤ) +
      ((other a b e).card - 1 : ℤ) * ((r a - r b - 2).choose (j - r b - 1) : ℤ) ≤
      (-1 : ℤ)^(r a - j) * score r j a b := by
  obtain ⟨ha, he, her, _, hp⟩ := hs
  let A := ((r a - r b - 2).choose (j - r b - 1) : ℤ)
  let B := ((r a - r b - 1).choose (j - r b - 1) : ℤ)
  have hquot : B - A ≤ (-1 : ℤ)^(r a-j) * score r j a e := by
    by_cases hh : r e < j
    · specialize hq hh
      unfold Bound at hq
      unfold A B
      rw [show r a - r b - 1 = r a - r b - 2 + 1 by omega,
        show j - r b - 1 = j - r e - 1 + 1 by omega, Nat.choose_succ_succ, Nat.cast_add,
        add_sub_cancel_right, show r a - r b - 2 = r a - r e - 1 by omega]
      exact hq
    · have hlt : a < e := lt_of_le_of_ne ha (by intro h; rw [h] at hj'; omega)
      rw [show j = r e by omega, low hr hlt]
      simp [A, B, show j - r b - 1 = 0 by omega]
  have hsum : ((other a b e).card : ℤ) * A ≤
      -((-1 : ℤ)^(r a-j) * ∑ x ∈ other a b e, score r j x b) := by
    rw [mul_sum, ← sum_neg_distrib,
      show ((other a b e).card : ℤ) * A = ∑ _x ∈ other a b e, A by simp]
    refine sum_le_sum fun x hm => ?_
    have hrx := hp x hm
    rw [show r a-j = r x-j+1 by omega, pow_succ, mul_neg_one, neg_mul, neg_neg]
    unfold A
    rw [show r a - r b - 2 = r x - r b - 1 by omega]
    exact hx x hm
  rw [recurrence r j ha he, mul_sub, sub_eq_add_neg]
  refine le_trans ?_ (add_le_add hquot hsum)
  unfold A B
  exact le_of_eq (by ring)

theorem universal (hr : StrictAnti r)
    (step : ∀ a b, a < b → ∃ e, Step r a b e)
    {a b : P} (hab : a ≤ b) {j : ℕ} (hj : r b < j) (hj' : j ≤ r a) : Bound r a b j := by
  suffices ∀ d : ℕ, ∀ u v : P, u ≤ v → r v < j → j ≤ r u →
      r u - r v ≤ d → Bound r u v j from
    this _ a b hab hj hj' le_rfl
  intro d
  induction d with
  | zero =>
    intro u v _ h1 h2 h3
    omega
  | succ d ih =>
    intro u v huv h1 h2 h3
    by_cases h : j = r u
    · unfold Bound
      rw [h, high hr huv]
      simp
    have hlt : u < v := lt_of_le_of_ne huv (by intro he; rw [he] at h2; omega)
    obtain ⟨e, he⟩ := step u v hlt
    have hq : r e < j → Bound r u e j := by
      intro he'
      have := he.2.2.1
      exact ih u e he.1 he' h2 (by omega)
    have hx : ∀ x ∈ other u v e, Bound r x v j := by
      intro x hx
      have hxe := he.2.2.2.2 x hx
      have hxv := (mem_filter.mp (mem_erase.mp hx).2).2.1
      exact ih x v hxv h1 (by omega) (by omega)
    refine le_trans ?_ (gain hr he h1 (lt_of_le_of_ne h2 h) hq hx)
    exact le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast Finset.card_pos.mpr he.2.2.2.1))
      (by positivity))

theorem strengthened (hr : StrictAnti r)
    (step : ∀ a b, a < b → ∃ e, Step r a b e)
    {a b e : P} {j : ℕ} (hs : Step r a b e) (hj : r b < j) (hj' : j < r a) :
    ((r a - r b - 1).choose (j - r b - 1) : ℤ) +
      ((other a b e).card - 1 : ℤ) * ((r a - r b - 2).choose (j - r b - 1) : ℤ) ≤
      (-1 : ℤ)^(r a - j) * score r j a b := by
  refine gain hr hs hj hj' (fun h => universal hr step hs.1 h hj'.le) ?_
  intro x hx
  have h := hs.2.2.2.2 x hx
  exact universal hr step (mem_filter.mp (mem_erase.mp hx).2).2.1 hj (by omega)

end GrossCrossings.Directional.WindowInduction
