import Mathlib

/-!
# Uniform quadratic signs on finite products of unit groups

Multiplication by any fixed unit may be included before checking a
square.  Multiplication by a nonsquare interchanges the two fibers.
The product result counts each sign vector, including the empty one.
-/

namespace LowerLaw

noncomputable def sign {q : ℕ} (c u : (ZMod q)ˣ) : Bool := by
  classical
  exact decide (IsSquare (c * u))

theorem sign_true_units {q : ℕ} (c u : (ZMod q)ˣ) :
    sign c u = true ↔ IsSquare (c * u) := by
  classical
  rw [sign, decide_eq_true_eq]

theorem sign_true_iff {q : ℕ} [Fact q.Prime] (c u : (ZMod q)ˣ) :
    sign c u = true ↔ IsSquare ((c : ZMod q) * (u : ZMod q)) := by
  classical
  rw [sign_true_units, ← Units.val_mul]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y : ZMod q), by rw [hy, Units.val_mul]⟩
  · rintro ⟨y, hy⟩
    have hy' : y ≠ 0 := by
      intro h
      exact (c*u).ne_zero (hy.trans (by rw [h, zero_mul]))
    exact ⟨Units.mk0 y hy', Units.ext hy⟩

private theorem sign_switch {q : ℕ} [Fact q.Prime] (c u v : (ZMod q)ˣ)
    (hv : quadraticChar (ZMod q) v = -1) (b : Bool) :
    sign c u = b ↔ ¬ sign c (u * v) = b := by
  have h : sign c u = true ↔ ¬ sign c (u * v) = true := by
    rw [sign_true_iff, sign_true_iff, ← quadraticChar_one_iff_isSquare
      (mul_ne_zero c.ne_zero u.ne_zero), ← quadraticChar_neg_one_iff_not_isSquare,
      Units.val_mul, ← mul_assoc, map_mul _ ((c : ZMod q) * u) (v : ZMod q), hv]
    simp
  cases b
  · simpa only [Bool.eq_false_iff] using not_congr h
  · exact h

theorem sign_card {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (c : (ZMod q)ˣ) (b : Bool) :
    2 * (Finset.univ.filter (fun u : (ZMod q)ˣ => sign c u = b)).card =
      Fintype.card (ZMod q)ˣ := by
  classical
  obtain ⟨v, hv⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  let P := fun u : (ZMod q)ˣ => sign c u = b
  have he : {u // P u} ≃ {u // ¬ P u} :=
    Equiv.subtypeEquiv (Equiv.mulRight v) (fun u => sign_switch c u v hv b)
  have hc := Fintype.card_congr he
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [← hc, Finset.card_univ, ← two_mul] at hs
  exact hs

theorem signs_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, Fact (q i).Prime] (hq : ∀ i, 5 ≤ q i)
    (c : ∀ i, (ZMod (q i))ˣ) (b : ι → Bool) :
    2 ^ Fintype.card ι *
      Fintype.card {u : (∀ i, (ZMod (q i))ˣ) // ∀ i, sign (c i) (u i) = b i} =
      Fintype.card (∀ i, (ZMod (q i))ˣ) := by
  classical
  let P := fun i (u : (ZMod (q i))ˣ) => sign (c i) u = b i
  have he := Fintype.card_congr (Equiv.subtypePiEquivPi (p := P))
  rw [he, Fintype.card_pi, Fintype.card_pi]
  have ht : (2 : ℕ) ^ Fintype.card ι = ∏ _i : ι, (2 : ℕ) := by simp
  rw [ht, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Fintype.card_subtype]
  exact sign_card (hq i) (c i) (b i)

open scoped Classical

/-- If all point preimages have the same relative size, so do the
preimages of arbitrary events. -/
theorem prob_of_fibers {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (f : A → B) (P : B → Prop)
    (hf : ∀ b : B, (Finset.univ.filter (fun a : A => f a = b)).card *
      Fintype.card B = Fintype.card A) :
    ((Finset.univ.filter (fun a : A => P (f a))).card : ℝ) / Fintype.card A =
      ((Finset.univ.filter P).card : ℝ) / Fintype.card B := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.filter P) f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff ha hb).mpr
  norm_cast
  rw [← h, Finset.sum_mul]
  simp only [hf, Finset.sum_const, smul_eq_mul]

/-- Retaining the unit class modulo 24, push the product of uniform
unit classes to the product of uniform signs. -/
theorem signs_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, Fact (q i).Prime] (hq : ∀ i, 5 ≤ q i)
    (c : ∀ i, (ZMod (q i))ˣ) (P : (ZMod 24)ˣ → (ι → Bool) → Prop) :
    ((Finset.univ.filter (fun z : (ZMod 24)ˣ × (∀ i, (ZMod (q i))ˣ) =>
        P z.1 (fun i => sign (c i) (z.2 i)))).card : ℝ) /
      Fintype.card ((ZMod 24)ˣ × (∀ i, (ZMod (q i))ˣ)) =
    ((Finset.univ.filter (fun z : (ZMod 24)ˣ × (ι → Bool) => P z.1 z.2)).card : ℝ) /
      Fintype.card ((ZMod 24)ˣ × (ι → Bool)) := by
  let f := fun z : (ZMod 24)ˣ × (∀ i, (ZMod (q i))ˣ) =>
    (z.1, fun i => sign (c i) (z.2 i))
  refine prob_of_fibers f (fun z => P z.1 z.2) ?_
  rintro ⟨a, b⟩
  let E : {z // f z = (a,b)} ≃
      {u : (∀ i, (ZMod (q i))ˣ) // ∀ i, sign (c i) (u i) = b i} :=
    { toFun := fun z => ⟨z.1.2, fun i => congrFun (congrArg Prod.snd z.2) i⟩
      invFun := fun u => ⟨(a, u.1), Prod.ext rfl (funext u.2)⟩
      left_inv := fun z => Subtype.ext (Prod.ext (congrArg Prod.fst z.2).symm rfl)
      right_inv := fun u => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      ← signs_card q hq c b]
  ring

end LowerLaw

#print axioms LowerLaw.sign_true_iff
#print axioms LowerLaw.sign_card
#print axioms LowerLaw.signs_card
#print axioms LowerLaw.prob_of_fibers
#print axioms LowerLaw.signs_prob
